(() => {
    'use strict';

    const DB_NAME = 'fieldnote_hse_app_db';
    const DB_VERSION = 2;
    const SURVEY_STORE = 'surveys';
    const META_STORE = 'meta';
    const MATERIAL_STORE = 'referenceMaterials';
    const LEGACY_STORAGE_KEY = 'fieldnote_hse_surveys_v1';
    const MIGRATION_KEY = 'legacy-surveys-migrated-v1';
    const EASTER_EGG_MESSAGES = [
        "Tranquillo, è solo un lieve sforamento statistico.",
        "Il cliente: 'È così da vent'anni e non è mai successo niente'.",
        "Se non c'è nel DVR, non esiste.",
        "L'antenna GNSS ha deciso che oggi sei in Guinea-Bissau.",
        "Sei sicuro che il fonometro abbia registrato davvero?"
    ];
    const CRC32_TABLE = new Uint32Array(256);
    for (let index = 0; index < CRC32_TABLE.length; index += 1) {
        let value = index;
        for (let bit = 0; bit < 8; bit += 1) {
            value = value & 1 ? 0xedb88320 ^ (value >>> 1) : value >>> 1;
        }
        CRC32_TABLE[index] = value >>> 0;
    }
    const $ = (id) => document.getElementById(id);

    let db;
    let surveys = [];
    let currentSurveyId = null;
    let activeFilter = 'all';
    let currentSurveySection = 'active';
    let easterEggDeck = [];
    let lastEasterEggMessage = null;
    let versionTapCount = 0;
    let lastVersionTapAt = 0;
    let confirmationResolver = null;
    let reportFormatResolver = null;
    const saveTimers = new Map();
    const photoUrls = new Map();
    const referenceUrls = new Map();

    function escapeHtml(value) {
        return String(value ?? '').replace(/[&<>"']/g, (character) => ({
            '&': '&amp;',
            '<': '&lt;',
            '>': '&gt;',
            '"': '&quot;',
            "'": '&#39;'
        })[character]);
    }

    function newId(prefix = 'id') {
        const id = self.crypto?.randomUUID?.()
            || `${Date.now()}-${Math.random().toString(36).slice(2)}`;
        return `${prefix}-${id}`;
    }

    function localDateTime(date = new Date()) {
        const local = new Date(date.getTime() - date.getTimezoneOffset() * 60000);
        return local.toISOString().slice(0, 16);
    }

    function localDate(date = new Date()) {
        return localDateTime(date).slice(0, 10);
    }

    function wgs84ToUtm(latitudeValue, longitudeValue) {
        if (String(latitudeValue ?? '').trim() === '' || String(longitudeValue ?? '').trim() === '') {
            return null;
        }

        const latitude = Number(latitudeValue);
        const longitude = Number(longitudeValue);
        if (!Number.isFinite(latitude) || !Number.isFinite(longitude)
            || latitude < -80 || latitude > 84 || longitude < -180 || longitude > 180) {
            return null;
        }

        const semiMajorAxis = 6378137;
        const flattening = 1 / 298.257223563;
        const scaleFactor = 0.9996;
        const eccentricitySquared = flattening * (2 - flattening);
        const secondEccentricitySquared = eccentricitySquared / (1 - eccentricitySquared);
        const zone = longitude < 12 ? 32 : 33;
        const latitudeRadians = latitude * Math.PI / 180;
        const longitudeRadians = longitude * Math.PI / 180;
        const centralMeridian = ((zone - 1) * 6 - 180 + 3) * Math.PI / 180;
        const sinLatitude = Math.sin(latitudeRadians);
        const cosLatitude = Math.cos(latitudeRadians);
        const tanLatitude = Math.tan(latitudeRadians);
        const radius = semiMajorAxis / Math.sqrt(1 - eccentricitySquared * sinLatitude ** 2);
        const tangentSquared = tanLatitude ** 2;
        const c = secondEccentricitySquared * cosLatitude ** 2;
        const a = cosLatitude * (longitudeRadians - centralMeridian);
        const e2 = eccentricitySquared ** 2;
        const e3 = eccentricitySquared ** 3;
        const meridionalArc = semiMajorAxis * (
            (1 - eccentricitySquared / 4 - 3 * e2 / 64 - 5 * e3 / 256) * latitudeRadians
            - (3 * eccentricitySquared / 8 + 3 * e2 / 32 + 45 * e3 / 1024) * Math.sin(2 * latitudeRadians)
            + (15 * e2 / 256 + 45 * e3 / 1024) * Math.sin(4 * latitudeRadians)
            - (35 * e3 / 3072) * Math.sin(6 * latitudeRadians)
        );

        const easting = scaleFactor * radius * (
            a
            + (1 - tangentSquared + c) * a ** 3 / 6
            + (5 - 18 * tangentSquared + tangentSquared ** 2 + 72 * c - 58 * secondEccentricitySquared) * a ** 5 / 120
        ) + 500000;
        let northing = scaleFactor * (
            meridionalArc
            + radius * tanLatitude * (
                a ** 2 / 2
                + (5 - tangentSquared + 9 * c + 4 * c ** 2) * a ** 4 / 24
                + (61 - 58 * tangentSquared + tangentSquared ** 2 + 600 * c - 330 * secondEccentricitySquared) * a ** 6 / 720
            )
        );
        const northernHemisphere = latitude >= 0;
        if (!northernHemisphere) northing += 10000000;

        return {
            epsg: (northernHemisphere ? 32600 : 32700) + zone,
            easting,
            northing
        };
    }

    function utmReadoutText(point) {
        const code = String(point.epsg || '').replace(/^EPSG:/i, '');
        const easting = Number(point.utmEasting);
        const northing = Number(point.utmNorthing);
        if (!['32632', '32633'].includes(code) || String(point.utmEasting ?? '').trim() === ''
            || String(point.utmNorthing ?? '').trim() === ''
            || !Number.isFinite(easting) || !Number.isFinite(northing)) {
            return 'Acquisisci il GPS per calcolare automaticamente il sistema UTM.';
        }
        const zone = code.slice(-2);
        return `UTM ${zone}N · E ${Math.round(easting)} m · N ${Math.round(northing)} m`;
    }

    function toLocalDateTime(value) {
        if (!value) return localDateTime();
        const date = new Date(value);
        return Number.isNaN(date.getTime()) ? localDateTime() : localDateTime(date);
    }

    function sanitizeSegment(value) {
        return String(value || '')
            .normalize('NFKD')
            .replace(/[\u0300-\u036f]/g, '')
            .replace(/[^a-zA-Z0-9_-]+/g, '_')
            .replace(/^_+|_+$/g, '')
            .slice(0, 48) || 'Elemento';
    }

    function sanitizePhotoFilename(value) {
        const filename = String(value || '').split(/[\\/]/).pop();
        const basename = filename.replace(/\.(?:jpe?g|png|webp|gif|heic|heif)$/i, '');
        return `${sanitizeSegment(basename)}.jpg`;
    }

    function photoFilename(point, date, sequence) {
        const validDate = date instanceof Date && !Number.isNaN(date.getTime()) ? date : new Date();
        const time = localDateTime(validDate).slice(11, 16).replace(':', '');
        return `Sopralluogo_${sanitizeSegment(point.code)}_${time}_${sequence}.jpg`;
    }

    function nextPhotoSequence(point) {
        const highest = (point.photos || []).reduce((max, photo) => {
            const match = /_(\d+)\.jpg$/i.exec(photo.name || '');
            return Math.max(max, Number(photo.sequence) || (match ? Number(match[1]) : 0));
        }, 0);
        return highest + 1;
    }

    function nextPointCode(points) {
        const highest = (points || []).reduce((max, point) => {
            const match = /^P(\d+)$/i.exec(point.code || '');
            return Math.max(max, Number(point.sequence) || (match ? Number(match[1]) : 0));
        }, 0);
        return `P${highest + 1}`;
    }

    function showToast(message, duration = 2800) {
        const toast = $('toast');
        toast.textContent = message;
        toast.classList.remove('easter-egg-toast');
        toast.classList.remove('hidden');
        clearTimeout(toast._timer);
        toast._timer = setTimeout(() => {
            toast.classList.add('hidden');
            toast.classList.remove('easter-egg-toast');
        }, duration);
    }

    function confirmAction(message, title = 'Conferma operazione') {
        if (confirmationResolver) confirmationResolver(false);
        $('confirmActionTitle').textContent = title;
        $('confirmActionMessage').textContent = message;
        $('confirmActionModal').classList.remove('hidden');
        $('btnConfirmAction').focus();
        return new Promise((resolve) => {
            confirmationResolver = resolve;
        });
    }

    function resolveActionConfirmation(confirmed) {
        if (!confirmationResolver) return;
        const resolve = confirmationResolver;
        confirmationResolver = null;
        $('confirmActionModal').classList.add('hidden');
        resolve(confirmed);
    }

    function chooseReportFormat() {
        if (reportFormatResolver) reportFormatResolver(null);
        $('reportFormatModal').classList.remove('hidden');
        $('btnReportPrint').focus();
        return new Promise((resolve) => {
            reportFormatResolver = resolve;
        });
    }

    function resolveReportFormat(format) {
        if (!reportFormatResolver) return;
        const resolve = reportFormatResolver;
        reportFormatResolver = null;
        $('reportFormatModal').classList.add('hidden');
        resolve(format);
    }

    function nextEasterEggMessage() {
        if (easterEggDeck.length === 0) {
            easterEggDeck = [...EASTER_EGG_MESSAGES];
            for (let index = easterEggDeck.length - 1; index > 0; index -= 1) {
                const swapIndex = Math.floor(Math.random() * (index + 1));
                [easterEggDeck[index], easterEggDeck[swapIndex]] =
                    [easterEggDeck[swapIndex], easterEggDeck[index]];
            }
            if (easterEggDeck.length > 1
                && easterEggDeck[easterEggDeck.length - 1] === lastEasterEggMessage) {
                const swapIndex = Math.floor(Math.random() * (easterEggDeck.length - 1));
                [easterEggDeck[easterEggDeck.length - 1], easterEggDeck[swapIndex]] =
                    [easterEggDeck[swapIndex], easterEggDeck[easterEggDeck.length - 1]];
            }
        }
        lastEasterEggMessage = easterEggDeck.pop();
        return lastEasterEggMessage;
    }

    function handleVersionTap() {
        const now = performance.now();
        if (now - lastVersionTapAt > 1500) versionTapCount = 0;
        versionTapCount += 1;
        lastVersionTapAt = now;

        if (versionTapCount === 5) {
            versionTapCount = 0;
            lastVersionTapAt = 0;
            showToast(nextEasterEggMessage(), 4000);
            $('toast').classList.add('easter-egg-toast');
        }
    }

    function reportError(message, error) {
        console.error(message, error);
        showToast(`${message}${error?.message ? `: ${error.message}` : ''}`, 5000);
    }

    function openDatabase() {
        if (!('indexedDB' in window)) {
            return Promise.reject(new Error('IndexedDB non è supportato da questo browser'));
        }

        return new Promise((resolve, reject) => {
            const request = indexedDB.open(DB_NAME, DB_VERSION);
            request.onupgradeneeded = () => {
                const database = request.result;
                if (!database.objectStoreNames.contains(SURVEY_STORE)) {
                    database.createObjectStore(SURVEY_STORE, { keyPath: 'id' });
                }
                if (!database.objectStoreNames.contains(META_STORE)) {
                    database.createObjectStore(META_STORE, { keyPath: 'id' });
                }
                if (!database.objectStoreNames.contains(MATERIAL_STORE)) {
                    const materialStore = database.createObjectStore(MATERIAL_STORE, { keyPath: 'id' });
                    materialStore.createIndex('surveyId', 'surveyId', { unique: false });
                }
            };
            request.onsuccess = () => {
                request.result.onversionchange = () => request.result.close();
                resolve(request.result);
            };
            request.onerror = () => reject(request.error || new Error('Apertura archivio non riuscita'));
            request.onblocked = () => reject(new Error('Archivio locale bloccato da un’altra scheda'));
        });
    }

    function readStore(storeName, key) {
        return new Promise((resolve, reject) => {
            const transaction = db.transaction(storeName, 'readonly');
            const request = transaction.objectStore(storeName).get(key);
            request.onsuccess = () => resolve(request.result);
            request.onerror = () => reject(request.error);
            transaction.onabort = () => reject(transaction.error || new Error('Lettura archivio interrotta'));
        });
    }

    function getAllSurveys() {
        return new Promise((resolve, reject) => {
            const transaction = db.transaction(SURVEY_STORE, 'readonly');
            const request = transaction.objectStore(SURVEY_STORE).getAll();
            request.onsuccess = () => resolve(request.result);
            request.onerror = () => reject(request.error);
            transaction.onabort = () => reject(transaction.error || new Error('Lettura sopralluoghi interrotta'));
        });
    }

    function writeSurvey(survey) {
        return new Promise((resolve, reject) => {
            const transaction = db.transaction(SURVEY_STORE, 'readwrite');
            transaction.objectStore(SURVEY_STORE).put(survey);
            transaction.oncomplete = () => resolve();
            transaction.onerror = () => reject(transaction.error || new Error('Salvataggio non riuscito'));
            transaction.onabort = () => reject(transaction.error || new Error('Salvataggio interrotto'));
        });
    }

    function writeSurveys(items) {
        return new Promise((resolve, reject) => {
            const transaction = db.transaction(SURVEY_STORE, 'readwrite');
            const store = transaction.objectStore(SURVEY_STORE);
            items.forEach((survey) => store.put(survey));
            transaction.oncomplete = () => resolve();
            transaction.onerror = () => reject(transaction.error || new Error('Importazione non riuscita'));
            transaction.onabort = () => reject(transaction.error || new Error('Importazione interrotta'));
        });
    }

    function deleteSurveyRecord(id) {
        return new Promise((resolve, reject) => {
            const transaction = db.transaction([SURVEY_STORE, MATERIAL_STORE], 'readwrite');
            transaction.objectStore(SURVEY_STORE).delete(id);
            const materials = transaction.objectStore(MATERIAL_STORE);
            const request = materials.index('surveyId').openCursor(IDBKeyRange.only(id));
            request.onsuccess = () => {
                const cursor = request.result;
                if (!cursor) return;
                cursor.delete();
                cursor.continue();
            };
            transaction.oncomplete = () => resolve();
            transaction.onerror = () => reject(transaction.error || new Error('Eliminazione non riuscita'));
            transaction.onabort = () => reject(transaction.error || new Error('Eliminazione interrotta'));
        });
    }

    function getReferenceMaterials(surveyId) {
        return new Promise((resolve, reject) => {
            const transaction = db.transaction(MATERIAL_STORE, 'readonly');
            const request = transaction.objectStore(MATERIAL_STORE).index('surveyId').getAll(IDBKeyRange.only(surveyId));
            request.onsuccess = () => resolve(request.result);
            request.onerror = () => reject(request.error || new Error('Lettura materiale di riferimento non riuscita'));
            transaction.onabort = () => reject(transaction.error || new Error('Lettura materiale di riferimento interrotta'));
        });
    }

    function writeReferenceMaterial(material) {
        return new Promise((resolve, reject) => {
            const transaction = db.transaction(MATERIAL_STORE, 'readwrite');
            transaction.objectStore(MATERIAL_STORE).put(material);
            transaction.oncomplete = () => resolve();
            transaction.onerror = () => reject(transaction.error || new Error('Salvataggio materiale non riuscito'));
            transaction.onabort = () => reject(transaction.error || new Error('Salvataggio materiale interrotto'));
        });
    }

    function deleteReferenceMaterial(id) {
        return new Promise((resolve, reject) => {
            const transaction = db.transaction(MATERIAL_STORE, 'readwrite');
            transaction.objectStore(MATERIAL_STORE).delete(id);
            transaction.oncomplete = () => resolve();
            transaction.onerror = () => reject(transaction.error || new Error('Eliminazione materiale non riuscita'));
            transaction.onabort = () => reject(transaction.error || new Error('Eliminazione materiale interrotta'));
        });
    }

    function blobFromDataUrl(dataUrl) {
        const match = /^data:([^;,]+)?;base64,([\s\S]+)$/.exec(dataUrl || '');
        if (!match) throw new Error('Una foto del vecchio archivio non è leggibile');
        const binary = atob(match[2]);
        const bytes = new Uint8Array(binary.length);
        for (let index = 0; index < binary.length; index += 1) {
            bytes[index] = binary.charCodeAt(index);
        }
        return new Blob([bytes], { type: match[1] || 'image/jpeg' });
    }

    function makeCounter(name = 'Contatore', value = 0) {
        return { id: newId('counter'), name, value };
    }

    function makePoint(code, startedAt = localDateTime(), customFieldTemplate = []) {
        const sequenceMatch = /^P(\d+)$/i.exec(code);
        return {
            id: newId('point'),
            code,
            sequence: sequenceMatch ? Number(sequenceMatch[1]) : null,
            startedAt,
            endedAt: '',
            epsg: '',
            utmEasting: '',
            utmNorthing: '',
            note: '',
            photos: [],
            customFields: customFieldTemplate.map((label) => ({
                id: newId('custom-field'),
                label,
                value: ''
            })),
            extrasEnabled: false,
            counters: [],
            exposureTime: '',
            safetyType: 'mezzo',
            equipmentRef: '',
            operatorRole: '',
            workCondition: '',
            noiseEnabled: false,
            noiseStartedAt: '',
            noiseEndedAt: '',
            noiseDuration: '',
            noiseReference: '',
            vibrationEnabled: false,
            vibrationType: 'hav',
            vibrationStartedAt: '',
            vibrationEndedAt: '',
            vibrationDuration: '',
            vibrationReference: ''
        };
    }

    function isNoiseVibrationSurvey(survey) {
        return survey?.category === 'sicurezza' && survey.safetyProfile === 'noise-vibration';
    }

    function migrateLegacySurvey(legacy, index) {
        const survey = {
            id: `legacy-${String(legacy.id || index).replace(/[^a-zA-Z0-9_-]/g, '_')}`,
            name: legacy.sito || legacy.name || 'Sopralluogo precedente',
            category: legacy.category === 'sicurezza' ? 'sicurezza' : 'ambiente',
            date: /^\d{4}-\d{2}-\d{2}/.test(legacy.dataOra || '')
                ? legacy.dataOra.slice(0, 10)
                : localDate(),
            notes: legacy.notes || '',
            points: [],
            createdAt: legacy.createdAt || Date.now(),
            updatedAt: legacy.updatedAt || Date.now()
        };

        const waypoints = Array.isArray(legacy.waypoints) ? legacy.waypoints : [];
        if (waypoints.length) {
            survey.points = waypoints.map((waypoint, pointIndex) => {
                const point = makePoint(`P${pointIndex + 1}`, toLocalDateTime(legacy.dataOra));
                point.lat = waypoint.lat || '';
                point.lon = waypoint.lon || '';
                point.note = [waypoint.name, waypoint.note].filter(Boolean).join(' — ');
                return point;
            });
        } else {
            const hasLegacyPointData = (legacy.photos || []).length
                || legacy.gps?.lat
                || legacy.gps?.lon
                || (legacy.trafficLog || []).length
                || (legacy.risks || []).some((risk) => risk.status !== 'N/A' || risk.note);
            if (hasLegacyPointData) {
                survey.points.push(makePoint('P1', toLocalDateTime(legacy.dataOra)));
            }
        }

        if (survey.points.length) {
            const firstPoint = survey.points[0];
            firstPoint.lat = firstPoint.lat || legacy.gps?.lat || '';
            firstPoint.lon = firstPoint.lon || legacy.gps?.lon || '';

            const trafficCount = (legacy.trafficLog || []).length;
            if (trafficCount) {
                firstPoint.extrasEnabled = true;
                firstPoint.counters = [makeCounter('Passaggi', trafficCount)];
            }

            const oldRisks = (legacy.risks || [])
                .filter((risk) => risk.status !== 'N/A' || risk.note)
                .map((risk) => `${risk.name}: ${risk.status}${risk.note ? ` — ${risk.note}` : ''}`);
            if (oldRisks.length) {
                firstPoint.note = [firstPoint.note, ...oldRisks].filter(Boolean).join('\n');
            }

            firstPoint.photos = (legacy.photos || []).filter((photo) => photo.dataUrl).map((photo, photoIndex) => ({
                id: newId('photo'),
                name: photoFilename(firstPoint, photo.createdAt ? new Date(photo.createdAt) : new Date(), photoIndex + 1),
                sequence: photoIndex + 1,
                blob: blobFromDataUrl(photo.dataUrl),
                caption: photo.caption || '',
                createdAt: photo.createdAt || new Date().toISOString()
            }));
        }

        if (legacy.committente) {
            survey.notes = [survey.notes, `Committente: ${legacy.committente}`].filter(Boolean).join('\n');
        }
        if (legacy.reparto) {
            survey.notes = [survey.notes, `Reparto / area: ${legacy.reparto}`].filter(Boolean).join('\n');
        }
        return survey;
    }

    function normalizeSurveySchema(survey) {
        let changed = false;
        const safetyProfile = survey.category === 'sicurezza' && survey.safetyProfile === 'noise-vibration'
            ? 'noise-vibration'
            : 'generic';
        if (survey.safetyProfile !== safetyProfile) {
            survey.safetyProfile = safetyProfile;
            changed = true;
        }
        const hadCustomFieldTemplate = Array.isArray(survey.customFieldTemplate);
        const customFieldTemplate = hadCustomFieldTemplate
            ? Array.from(new Set(survey.customFieldTemplate
                .filter((label) => typeof label === 'string')
                .map((label) => label.trim())
                .filter(Boolean)))
            : [];
        if (!hadCustomFieldTemplate
            || JSON.stringify(survey.customFieldTemplate) !== JSON.stringify(customFieldTemplate)) {
            survey.customFieldTemplate = customFieldTemplate;
            changed = true;
        }
        (survey.points || []).forEach((point) => {
            const epsg = String(point.epsg || '').replace(/^EPSG:/i, '');
            const hasStoredUtm = ['32632', '32633'].includes(epsg)
                && String(point.utmEasting ?? '').trim() !== ''
                && String(point.utmNorthing ?? '').trim() !== ''
                && Number.isFinite(Number(point.utmEasting))
                && Number.isFinite(Number(point.utmNorthing));
            if (!hasStoredUtm && (point.lat || point.lon)) {
                const converted = wgs84ToUtm(point.lat, point.lon);
                if (converted && [32632, 32633].includes(converted.epsg)) {
                    point.epsg = String(converted.epsg);
                    point.utmEasting = converted.easting;
                    point.utmNorthing = converted.northing;
                }
                changed = true;
            } else if (hasStoredUtm) {
                if (point.epsg !== epsg || typeof point.utmEasting !== 'number'
                    || typeof point.utmNorthing !== 'number') changed = true;
                point.epsg = epsg;
                point.utmEasting = Number(point.utmEasting);
                point.utmNorthing = Number(point.utmNorthing);
            } else {
                if (point.epsg !== '' || point.utmEasting !== '' || point.utmNorthing !== '') changed = true;
                point.epsg = '';
                point.utmEasting = '';
                point.utmNorthing = '';
            }
            if (Object.prototype.hasOwnProperty.call(point, 'lat')) {
                delete point.lat;
                changed = true;
            }
            if (Object.prototype.hasOwnProperty.call(point, 'lon')) {
                delete point.lon;
                changed = true;
            }
            if (!Array.isArray(point.photos)) {
                point.photos = [];
                changed = true;
            }
            if (!Array.isArray(point.customFields)) {
                point.customFields = [];
                changed = true;
            }
            point.customFields = point.customFields.map((field) => {
                const source = field && typeof field === 'object' ? field : {};
                const normalized = {
                    id: String(source.id || newId('custom-field')),
                    label: String(source.label ?? source.key ?? ''),
                    value: String(source.value ?? '')
                };
                if (source.id !== normalized.id || source.label !== normalized.label
                    || source.value !== normalized.value || source.key !== undefined) changed = true;
                return normalized;
            });
            point.photos.forEach((photo) => {
                if (!photo || typeof photo !== 'object') {
                    throw new Error('Una foto nell’archivio locale non è valida');
                }
                if (!photo.id) {
                    photo.id = newId('photo');
                    changed = true;
                }
                const filename = sanitizePhotoFilename(photo.name);
                if (photo.name !== filename) {
                    photo.name = filename;
                    changed = true;
                }
            });
            if (!Array.isArray(point.counters)) {
                const legacyCounter = point.counter;
                point.counters = legacyCounter
                    ? [makeCounter(legacyCounter.label || 'Contatore', Number(legacyCounter.count) || 0)]
                    : [];
                delete point.counter;
                changed = true;
            }
            point.counters = point.counters.map((counter) => {
                const source = counter && typeof counter === 'object' ? counter : {};
                const normalized = {
                    id: source.id || newId('counter'),
                    name: String(source.name || source.label || 'Contatore'),
                    value: Number(source.value ?? source.count) || 0
                };
                if (source.id !== normalized.id || source.name !== normalized.name
                    || source.value !== normalized.value || source.label !== undefined || source.count !== undefined) {
                    changed = true;
                }
                return normalized;
            });
            if (typeof point.exposureTime !== 'string') {
                point.exposureTime = '';
                changed = true;
            }
            const stringFields = [
                'equipmentRef', 'operatorRole', 'workCondition',
                'noiseStartedAt', 'noiseEndedAt', 'noiseDuration', 'noiseReference',
                'vibrationStartedAt', 'vibrationEndedAt', 'vibrationDuration', 'vibrationReference'
            ];
            stringFields.forEach((field) => {
                if (typeof point[field] !== 'string') {
                    point[field] = String(point[field] ?? '');
                    changed = true;
                }
            });
            if (!['mezzo', 'utensile'].includes(point.safetyType)) {
                point.safetyType = 'mezzo';
                changed = true;
            }
            if (typeof point.noiseEnabled !== 'boolean') {
                point.noiseEnabled = ['noiseStartedAt', 'noiseEndedAt', 'noiseDuration', 'noiseReference']
                    .some((field) => Boolean(point[field]));
                changed = true;
            }
            if (typeof point.vibrationEnabled !== 'boolean') {
                point.vibrationEnabled = ['vibrationStartedAt', 'vibrationEndedAt', 'vibrationDuration', 'vibrationReference']
                    .some((field) => Boolean(point[field]));
                changed = true;
            }
            if (point.vibrationType !== 'hav' && point.vibrationType !== 'wbv') {
                point.vibrationType = 'hav';
                changed = true;
            }
        });
        return changed;
    }

    async function migrateLegacySurveys() {
        const marker = await readStore(META_STORE, MIGRATION_KEY);
        if (marker) return;

        const raw = localStorage.getItem(LEGACY_STORAGE_KEY);
        const legacySurveys = raw ? JSON.parse(raw) : [];
        if (!Array.isArray(legacySurveys)) {
            throw new Error('Il vecchio archivio dei sopralluoghi non ha un formato valido');
        }

        const migrated = legacySurveys.map(migrateLegacySurvey);
        await new Promise((resolve, reject) => {
            const transaction = db.transaction([SURVEY_STORE, META_STORE], 'readwrite');
            const surveyStore = transaction.objectStore(SURVEY_STORE);
            migrated.forEach((survey) => surveyStore.put(survey));
            transaction.objectStore(META_STORE).put({ id: MIGRATION_KEY, completedAt: Date.now() });
            transaction.oncomplete = () => resolve();
            transaction.onerror = () => reject(transaction.error || new Error('Migrazione dei dati precedenti non riuscita'));
            transaction.onabort = () => reject(transaction.error || new Error('Migrazione dei dati precedenti interrotta'));
        });
    }

    function showSavedIndicator() {
        const indicator = $('saveIndicator');
        indicator.classList.remove('hidden');
        clearTimeout(indicator._timer);
        indicator._timer = setTimeout(() => indicator.classList.add('hidden'), 1300);
    }

    async function saveSurvey(survey) {
        survey.updatedAt = Date.now();
        await writeSurvey(survey);
        showSavedIndicator();
    }

    function scheduleSave(survey) {
        clearTimeout(saveTimers.get(survey.id));
        saveTimers.set(survey.id, setTimeout(() => {
            saveTimers.delete(survey.id);
            saveSurvey(survey).catch((error) => reportError('Salvataggio locale non riuscito', error));
        }, 350));
    }

    async function flushPendingSaves() {
        const pendingIds = Array.from(saveTimers.keys());
        for (const id of pendingIds) {
            clearTimeout(saveTimers.get(id));
            saveTimers.delete(id);
            const survey = surveys.find((item) => item.id === id);
            if (survey) await saveSurvey(survey);
        }
    }

    function getCurrentSurvey() {
        return surveys.find((survey) => survey.id === currentSurveyId) || null;
    }

    function setView(showSurvey) {
        $('homeView').classList.toggle('hidden', showSurvey);
        $('surveyView').classList.toggle('hidden', !showSurvey);
        $('btnBack').classList.toggle('hidden', !showSurvey);
        $('btnExportData').classList.toggle('hidden', !showSurvey);
        $('btnDeleteSurvey').classList.toggle('hidden', !showSurvey);
    }

    function renderSurveyList() {
        const list = $('surveyList');
        const filtered = surveys
            .filter((survey) => currentSurveySection === 'archive'
                ? Boolean(survey.archivedAt)
                : !survey.archivedAt)
            .filter((survey) => activeFilter === 'all' || survey.category === activeFilter)
            .sort((first, second) => second.updatedAt - first.updatedAt);
        $('emptyState').classList.toggle('hidden', filtered.length > 0);
        $('emptyState').querySelector('strong').textContent = currentSurveySection === 'archive'
            ? 'Archivio vuoto'
            : 'Nessun sopralluogo salvato';
        $('emptyState').querySelector('p').textContent = currentSurveySection === 'archive'
            ? 'I sopralluoghi archiviati compariranno qui.'
            : 'Creane uno per iniziare a registrare elementi di rilievo.';
        $('surveyCategoryFilters').classList.toggle('hidden', currentSurveySection === 'archive');
        list.innerHTML = filtered.map((survey) => `
            <article class="survey-card survey-card-${survey.category === 'sicurezza' ? 'safety' : 'environment'}">
                <button type="button" class="survey-open" data-action="open-survey" data-survey-id="${escapeHtml(survey.id)}">
                    <span class="category-pill ${survey.category === 'sicurezza' ? 'category-safety' : 'category-environment'}">${survey.category === 'sicurezza' ? 'Sicurezza' : 'Ambiente'}</span>
                    <span class="survey-card-title">${escapeHtml(survey.name || 'Sopralluogo senza nome')}</span>
                    <span class="survey-card-meta">${escapeHtml(survey.date || '')} · ${(survey.points || []).length} ${(survey.points || []).length === 1 ? 'elemento' : 'elementi'}</span>
                    ${survey.lastExportedAt ? `<span class="export-badge">Esportato · ${escapeHtml(new Date(survey.lastExportedAt).toLocaleDateString())}</span>` : ''}
                    ${survey.notes ? `<span class="survey-card-notes">${escapeHtml(survey.notes)}</span>` : ''}
                </button>
                <button type="button" class="icon-button danger" data-action="delete-survey" data-survey-id="${escapeHtml(survey.id)}" aria-label="Elimina sopralluogo">Elimina</button>
            </article>
        `).join('');

        document.querySelectorAll('[data-filter]').forEach((button) => {
            button.classList.toggle('filter-active', button.dataset.filter === activeFilter);
        });
        document.querySelectorAll('[data-survey-view]').forEach((button) => {
            button.classList.toggle('filter-active', button.dataset.surveyView === currentSurveySection);
        });
    }

    function openSurvey(id) {
        const survey = surveys.find((item) => item.id === id);
        if (!survey) {
            showToast('Sopralluogo non trovato');
            return;
        }
        currentSurveyId = id;
        $('surveyName').value = survey.name || '';
        $('surveyCategory').value = survey.category;
        $('surveyDate').value = survey.date || localDate();
        $('surveyNotes').value = survey.notes || '';
        $('headerSubtitle').textContent = survey.category === 'sicurezza' ? 'Sopralluogo · Sicurezza' : 'Sopralluogo · Ambiente';
        $('editorTitle').textContent = survey.name || 'Sopralluogo senza nome';
        $('surveyProfileSummary').textContent = isNoiseVibrationSurvey(survey)
            ? 'Rumore + Vibrazioni · Mezzi / Utensili'
            : 'Scheda generica personalizzabile per ogni attività sul campo.';
        updateSurveyCategoryStyle(survey.category);
        updateExportBadge(survey);
        $('btnArchiveSurvey').textContent = survey.archivedAt ? 'Ripristina' : 'Sposta in Archivio';
        setView(true);
        renderPoints();
        renderReferenceMaterials(survey.id)
            .catch((error) => reportError('Caricamento materiale di riferimento non riuscito', error));
        window.scrollTo({ top: 0, behavior: 'instant' });
    }

    function updateSurveyCategoryStyle(category) {
        const isSafety = category === 'sicurezza';
        $('surveyView').classList.toggle('survey-view-safety', isSafety);
        $('surveyView').classList.toggle('survey-view-environment', !isSafety);
        const badge = $('surveyCategoryBadge');
        if (badge) {
            badge.className = `category-pill ${isSafety ? 'category-safety' : 'category-environment'}`;
            badge.textContent = isSafety ? 'Sicurezza' : 'Ambiente';
        }
    }

    function updateExportBadge(survey) {
        const badge = $('exportBadge');
        if (!survey.lastExportedAt) {
            badge.classList.add('hidden');
            badge.textContent = '';
            return;
        }
        badge.textContent = `Esportato · ${new Date(survey.lastExportedAt).toLocaleString()}`;
        badge.classList.remove('hidden');
    }

    function renderHome() {
        currentSurveyId = null;
        clearReferenceUrls();
        $('headerSubtitle').textContent = 'Sopralluoghi sul campo · Offline';
        setView(false);
        renderSurveyList();
        window.scrollTo({ top: 0, behavior: 'instant' });
    }

    function photoObjectUrl(photo) {
        if (!photoUrls.has(photo.id)) photoUrls.set(photo.id, URL.createObjectURL(photo.blob));
        return photoUrls.get(photo.id);
    }

    function clearReferenceUrls() {
        for (const url of referenceUrls.values()) URL.revokeObjectURL(url);
        referenceUrls.clear();
    }

    async function renderReferenceMaterials(surveyId) {
        const materials = await getReferenceMaterials(surveyId);
        if (currentSurveyId !== surveyId) return;
        clearReferenceUrls();
        const container = $('referenceMaterialList');
        container.innerHTML = materials.map((material) => {
            const url = URL.createObjectURL(material.blob);
            referenceUrls.set(material.id, url);
            return `
                <div class="reference-item">
                    <a href="${escapeHtml(url)}" target="_blank" rel="noopener">${escapeHtml(material.label || material.name)}</a>
                    <button type="button" class="button-danger" data-action="reference-delete" data-reference-id="${escapeHtml(material.id)}">Elimina</button>
                </div>
            `;
        }).join('') || '<p class="custom-field-empty">Nessun file di riferimento caricato.</p>';
    }

    async function addReferenceMaterials(files) {
        const survey = getCurrentSurvey();
        if (!survey || !files.length) return;
        const largeFiles = files.filter((file) => file.size > 15 * 1024 * 1024);
        $('referenceMaterialWarning').classList.toggle('hidden', largeFiles.length === 0);
        if (largeFiles.length && !await confirmAction(
            `${largeFiles.map((file) => file.name).join(', ')} supera 15 MB. I file occupano memoria locale nel browser; vuoi continuare?`,
            'File di riferimento molto pesante'
        )) return;

        const label = $('referenceMaterialLabel').value.trim();
        const validFiles = files.filter((file) => {
            const extension = /\.([^.]+)$/.exec(file.name)?.[1]?.toLowerCase();
            return file.type === 'application/pdf' || file.type === 'image/png' || file.type === 'image/jpeg'
                || ['pdf', 'png', 'jpg', 'jpeg'].includes(extension);
        });
        if (validFiles.length !== files.length) showToast('Sono accettati solo file PNG, JPG e PDF');
        for (const file of validFiles) {
            const extension = /\.([^.]+)$/.exec(file.name)?.[1]?.toLowerCase();
            const type = ['application/pdf', 'image/png', 'image/jpeg'].includes(file.type)
                ? file.type
                : extension === 'pdf' ? 'application/pdf'
                    : extension === 'png' ? 'image/png' : 'image/jpeg';
            const blob = file.type === type ? file : new Blob([file], { type });
            await writeReferenceMaterial({
                id: newId('reference'),
                surveyId: survey.id,
                label: label || file.name,
                name: file.name,
                type,
                blob,
                createdAt: Date.now()
            });
        }
        await renderReferenceMaterials(survey.id);
        if (validFiles.length) showToast(`${validFiles.length} ${validFiles.length === 1 ? 'file aggiunto' : 'file aggiunti'} al materiale di riferimento`);
    }

    function cleanPhotoUrls() {
        const active = new Set(surveys.flatMap((survey) =>
            (survey.points || []).flatMap((point) => (point.photos || []).map((photo) => photo.id))
        ));
        for (const [id, url] of photoUrls) {
            if (!active.has(id)) {
                URL.revokeObjectURL(url);
                photoUrls.delete(id);
            }
        }
    }

    function renderPoints() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        const container = $('pointsList');
        const points = survey.points || [];
        container.innerHTML = points.map((point) => renderPoint(survey, point)).join('');
        $('emptyPoints').classList.toggle('hidden', points.length > 0);
        cleanPhotoUrls();
    }

    function renderSafetySampleSection(pointId, point, section) {
        const isNoise = section === 'noise';
        const prefix = isNoise ? 'noise' : 'vibration';
        const enabled = Boolean(point[`${prefix}Enabled`]);
        const title = isNoise ? 'Rumore rilevato' : 'Vibrazioni rilevate';
        const startField = `${prefix}StartedAt`;
        const endField = `${prefix}EndedAt`;
        const durationField = `${prefix}Duration`;
        const referenceField = `${prefix}Reference`;
        const typeField = `${prefix}Type`;
        const typePicker = isNoise ? '' : `
            <label class="field-label">Tipo vibrazione
                <select class="form-control" data-point-id="${pointId}" data-point-field="${typeField}">
                    <option value="hav" ${point.vibrationType === 'hav' ? 'selected' : ''}>HAV (Mano-Braccio)</option>
                    <option value="wbv" ${point.vibrationType === 'wbv' ? 'selected' : ''}>WBV (Corpo Intero)</option>
                </select>
            </label>
        `;
        return `
            <section class="safety-sample safety-sample-${prefix}">
                <label class="safety-sample-toggle">
                    <input type="checkbox" data-point-id="${pointId}" data-point-field="${prefix}Enabled" ${enabled ? 'checked' : ''}>
                    <strong>${title}</strong>
                </label>
                <div class="field-grid safety-sample-fields ${enabled ? '' : 'hidden'}" data-${prefix}-panel="${pointId}">
                    ${typePicker}
                    <label class="field-label">Inizio ${isNoise ? 'Rumore' : 'Vibrazioni'}
                        <input class="form-control" type="datetime-local" value="${escapeHtml(point[startField])}" data-point-id="${pointId}" data-point-field="${startField}">
                    </label>
                    <label class="field-label">Fine ${isNoise ? 'Rumore' : 'Vibrazioni'}
                        <span class="field-inline">
                            <input class="form-control" type="datetime-local" value="${escapeHtml(point[endField])}" data-point-id="${pointId}" data-point-field="${endField}">
                            <button type="button" class="button-secondary" data-action="mark-safety-end" data-point-id="${pointId}" data-time-field="${endField}">Segna fine</button>
                        </span>
                    </label>
                    <label class="field-label">Durata ${isNoise ? 'Rumore' : 'Vibrazioni'}
                        <input class="form-control" type="text" value="${escapeHtml(point[durationField])}" data-point-id="${pointId}" data-point-field="${durationField}" placeholder="Es. 15 min">
                    </label>
                    <label class="field-label">Rif. file / misura ${isNoise ? 'fonometro' : 'accelerometro'}
                        <input class="form-control" type="text" value="${escapeHtml(point[referenceField])}" data-point-id="${pointId}" data-point-field="${referenceField}" placeholder="Es. file o ID campione">
                    </label>
                </div>
            </section>
        `;
    }

    function renderPoint(survey, point) {
        const pointId = escapeHtml(point.id);
        const isSpecialSafety = isNoiseVibrationSurvey(survey);
        const safetyFields = survey.category === 'sicurezza'
            ? `<label class="field-label exposure-field">Tempo di esposizione / utilizzo
                    <input class="form-control" type="text" value="${escapeHtml(point.exposureTime || '')}" data-point-id="${pointId}" data-point-field="exposureTime" placeholder="Es. 2h 30m oppure 45 min">
                    <span class="field-hint">Durata complessiva dell’esposizione, distinta dai campioni strumentali.</span>
                </label>`
            : '';
        const safetyIdentity = isSpecialSafety ? `
            <section class="safety-identity">
                <div class="field-grid">
                    <label class="field-label">Tipo
                        <select class="form-control" data-point-id="${pointId}" data-point-field="safetyType">
                            <option value="mezzo" ${point.safetyType === 'mezzo' ? 'selected' : ''}>Mezzo</option>
                            <option value="utensile" ${point.safetyType === 'utensile' ? 'selected' : ''}>Utensile</option>
                        </select>
                    </label>
                    <label class="field-label">Modello / Targa / Matricola
                        <input class="form-control" type="text" value="${escapeHtml(point.equipmentRef)}" data-point-id="${pointId}" data-point-field="equipmentRef" placeholder="Es. modello, targa o matricola">
                    </label>
                    <label class="field-label">Operatore / Mansione
                        <input class="form-control" type="text" value="${escapeHtml(point.operatorRole)}" data-point-id="${pointId}" data-point-field="operatorRole" placeholder="Es. operatore escavatore">
                    </label>
                    ${safetyFields}
                    <label class="field-label field-wide">Condizione / Fase di lavoro
                        <input class="form-control" type="text" value="${escapeHtml(point.workCondition)}" data-point-id="${pointId}" data-point-field="workCondition" placeholder="Es. guida su sterrato, taglio, minimo, carico">
                    </label>
                </div>
            </section>
        ` : '';
        const commonTimes = isSpecialSafety ? '' : `
            <label class="field-label">Data/ora inizio
                <input class="form-control" type="datetime-local" value="${escapeHtml(point.startedAt)}" data-point-id="${pointId}" data-point-field="startedAt">
            </label>
            <label class="field-label">Ora fine
                <span class="field-inline">
                    <input class="form-control" type="datetime-local" value="${escapeHtml(point.endedAt)}" data-point-id="${pointId}" data-point-field="endedAt">
                    <button type="button" class="button-secondary" data-action="mark-end" data-point-id="${pointId}">Segna fine</button>
                </span>
            </label>
        `;
        const counters = (point.counters || []).map((counter) => `
            <div class="counter-card">
                <label class="field-label">Nome contatore
                    <input class="form-control" type="text" value="${escapeHtml(counter.name)}" data-point-id="${pointId}" data-counter-id="${escapeHtml(counter.id)}" data-counter-field="name" placeholder="Es. Veicoli leggeri">
                </label>
                <div class="counter-controls">
                    <button type="button" class="button-secondary" data-action="counter-down" data-point-id="${pointId}" data-counter-id="${escapeHtml(counter.id)}" aria-label="Diminuisci contatore">−1</button>
                    <output class="counter-value" data-counter-value="${escapeHtml(counter.id)}">${Number(counter.value) || 0}</output>
                    <button type="button" class="button-primary" data-action="counter-up" data-point-id="${pointId}" data-counter-id="${escapeHtml(counter.id)}">+1</button>
                    <button type="button" class="button-secondary" data-action="counter-reset" data-point-id="${pointId}" data-counter-id="${escapeHtml(counter.id)}">Reset</button>
                    <button type="button" class="button-danger counter-delete" data-action="counter-delete" data-point-id="${pointId}" data-counter-id="${escapeHtml(counter.id)}" aria-label="Elimina contatore">×</button>
                </div>
            </div>
        `).join('');
        const customFields = (point.customFields || []).map((field) => `
            <div class="custom-field-row">
                <label class="field-label">Etichetta (Chiave)
                    <input class="form-control" type="text" value="${escapeHtml(field.label)}" data-point-id="${pointId}" data-custom-field-id="${escapeHtml(field.id)}" data-custom-field="label" placeholder="Es. Quota p.c.">
                </label>
                <label class="field-label">Valore
                    <input class="form-control" type="text" value="${escapeHtml(field.value)}" data-point-id="${pointId}" data-custom-field-id="${escapeHtml(field.id)}" data-custom-field="value" placeholder="Es. 245.30 m">
                </label>
                <button type="button" class="button-danger" data-action="custom-field-delete" data-point-id="${pointId}" data-custom-field-id="${escapeHtml(field.id)}" aria-label="Rimuovi campo personalizzato">×</button>
            </div>
        `).join('');
        const photos = (point.photos || []).map((photo) => `
            <article class="photo-card">
                <img class="photo-preview" src="${photoObjectUrl(photo)}" alt="${escapeHtml(photo.name)}">
                <label class="field-label" for="photo-name-${escapeHtml(photo.id)}">Nome file (.jpg)</label>
                <input id="photo-name-${escapeHtml(photo.id)}" class="form-control photo-name" type="text" value="${escapeHtml(photo.name)}" data-photo-name="${escapeHtml(photo.id)}" autocomplete="off">
                <div class="photo-actions">
                    <button type="button" class="button-secondary" data-action="download-photo" data-point-id="${pointId}" data-photo-id="${escapeHtml(photo.id)}">Scarica foto</button>
                    <button type="button" class="button-danger" data-action="delete-photo" data-point-id="${pointId}" data-photo-id="${escapeHtml(photo.id)}">Rimuovi</button>
                </div>
            </article>
        `).join('');

        return `
            <article class="point-card" data-point-card="${pointId}">
                <div class="point-heading">
                    <div>
                        <label class="field-label" for="point-code-${pointId}">Codice elemento</label>
                        <input id="point-code-${pointId}" class="form-control point-code" type="text" value="${escapeHtml(point.code)}" data-point-id="${pointId}" data-point-field="code" maxlength="40">
                    </div>
                    <button type="button" class="button-danger" data-action="delete-point" data-point-id="${pointId}">Elimina elemento</button>
                </div>

                <div class="field-grid">
                    ${commonTimes}
                    ${safetyFields && !isSpecialSafety ? safetyFields : ''}
                    <div class="utm-readout" data-utm-for="${pointId}" role="status">${escapeHtml(utmReadoutText(point))}</div>
                </div>
                <button type="button" class="button-secondary gps-button" data-action="get-gps" data-point-id="${pointId}">Acquisisci coordinate GPS</button>
                ${safetyIdentity}
                ${isSpecialSafety ? `
                    <div class="safety-samples">
                        ${renderSafetySampleSection(pointId, point, 'noise')}
                        ${renderSafetySampleSection(pointId, point, 'vibration')}
                    </div>
                ` : ''}

                <label class="field-label">Note libere
                    <textarea class="form-control" rows="3" data-point-id="${pointId}" data-point-field="note" placeholder="Osservazioni dell’elemento...">${escapeHtml(point.note)}</textarea>
                </label>

                <section class="custom-fields">
                    <div class="section-heading">
                        <div>
                            <h3 class="extra-title">Campi personalizzati</h3>
                            <p class="muted-text">Etichette modello: ${(survey.customFieldTemplate || []).length}</p>
                        </div>
                    </div>
                    <div class="custom-field-list">${customFields || '<p class="custom-field-empty">Nessun campo personalizzato aggiunto.</p>'}</div>
                    <div class="custom-fields-actions">
                        <button type="button" class="button-secondary" data-action="custom-field-add" data-point-id="${pointId}">+ Aggiungi campo</button>
                        <button type="button" class="button-secondary" data-action="save-custom-field-template" data-point-id="${pointId}">Salva etichette come modello del sopralluogo</button>
                    </div>
                </section>

                <section class="point-photos">
                    <div class="section-heading">
                        <h3>Foto</h3>
                        <label class="button-primary photo-picker">
                            Aggiungi o scatta foto
                            <input class="hidden" type="file" accept="image/*" capture="environment" multiple data-photo-input="${pointId}">
                        </label>
                    </div>
                    <p class="muted-text">Le immagini vengono compresse in JPEG sul dispositivo, senza watermark.</p>
                    <div class="photo-grid">${photos || '<p class="empty-photos">Nessuna foto allegata a questo elemento.</p>'}</div>
                </section>

                <label class="extra-toggle">
                    <input type="checkbox" data-point-id="${pointId}" data-point-field="extrasEnabled" ${point.extrasEnabled ? 'checked' : ''}>
                    <span><strong>Strumenti extra (opzionali)</strong><small>Attivali solo quando servono per questo elemento.</small></span>
                </label>
                <section class="extra-tools ${point.extrasEnabled ? '' : 'hidden'}" data-extra-panel="${pointId}">
                    <div class="extra-tool">
                        <h3 class="extra-title">Contatori rapidi</h3>
                        <div class="counter-list">${counters || '<p class="empty-counters">Nessun contatore aggiunto.</p>'}</div>
                        <div>
                            <button type="button" class="button-secondary" data-action="counter-add" data-point-id="${pointId}">+ Aggiungi contatore</button>
                        </div>
                    </div>
                </section>
            </article>
        `;
    }

    function findPoint(survey, pointId) {
        return (survey?.points || []).find((point) => point.id === pointId);
    }

    function updatePointField(point, field, value) {
        if (field === 'extrasEnabled') {
            point.extrasEnabled = Boolean(value);
            const panel = document.querySelector(`[data-extra-panel="${CSS.escape(point.id)}"]`);
            if (panel) panel.classList.toggle('hidden', !point.extrasEnabled);
        } else if (field === 'noiseEnabled' || field === 'vibrationEnabled') {
            point[field] = Boolean(value);
            const prefix = field === 'noiseEnabled' ? 'noise' : 'vibration';
            const startedAtField = `${prefix}StartedAt`;
            if (point[field] && !point[startedAtField]) {
                point[startedAtField] = localDateTime();
                const startInput = pointDate(point, startedAtField);
                if (startInput) startInput.value = point[startedAtField];
            }
            const panel = document.querySelector(`[data-${prefix}-panel="${CSS.escape(point.id)}"]`);
            if (panel) panel.classList.toggle('hidden', !point[field]);
        } else {
            point[field] = value;
        }
    }

    async function createSurvey(event) {
        event.preventDefault();
        const name = $('newSurveyName').value.trim();
        if (!name) {
            $('newSurveyName').focus();
            showToast('Inserisci il nome del sopralluogo');
            return;
        }

        const category = $('newSurveyCategory').value;
        const survey = {
            id: newId('survey'),
            name,
            category,
            safetyProfile: category === 'sicurezza' && $('newSurveySafetyProfile').value === 'noise-vibration'
                ? 'noise-vibration'
                : 'generic',
            date: localDate(),
            notes: '',
            points: [],
            createdAt: Date.now(),
            updatedAt: Date.now()
        };
        await writeSurvey(survey);
        surveys.unshift(survey);
        $('newSurveyModal').classList.add('hidden');
        $('newSurveyForm').reset();
        updateNewSurveySafetyProfileVisibility();
        openSurvey(survey.id);
        showToast('Sopralluogo creato');
    }

    function addPoint() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        survey.points = survey.points || [];
        const point = makePoint(nextPointCode(survey.points), localDateTime(), survey.customFieldTemplate || []);
        if (isNoiseVibrationSurvey(survey)) point.startedAt = '';
        survey.points.push(point);
        renderPoints();
        scheduleSave(survey);
    }

    function updateNewSurveySafetyProfileVisibility() {
        const isSafety = $('newSurveyCategory').value === 'sicurezza';
        $('newSurveySafetyProfileWrap').classList.toggle('hidden', !isSafety);
        if (!isSafety) $('newSurveySafetyProfile').value = 'generic';
    }

    function pointDate(point, key) {
        const input = document.querySelector(`[data-point-id="${CSS.escape(point.id)}"][data-point-field="${key}"]`);
        return input;
    }

    function markEnd(pointId) {
        const survey = getCurrentSurvey();
        const point = findPoint(survey, pointId);
        if (!point) return;
        point.endedAt = localDateTime();
        const input = pointDate(point, 'endedAt');
        if (input) input.value = point.endedAt;
        scheduleSave(survey);
        showToast('Ora di fine registrata');
    }

    function markSafetyEnd(pointId, field) {
        const endFields = {
            noiseEndedAt: 'Fine Rumore',
            vibrationEndedAt: 'Fine Vibrazioni'
        };
        const label = endFields[field];
        const survey = getCurrentSurvey();
        const point = findPoint(survey, pointId);
        if (!point || !label) return;
        point[field] = localDateTime();
        const input = pointDate(point, field);
        if (input) input.value = point[field];
        scheduleSave(survey);
        showToast(`${label} registrata`);
    }

    function requestCoordinates(pointId) {
        const survey = getCurrentSurvey();
        const point = findPoint(survey, pointId);
        if (!point) return Promise.reject(new Error('Elemento non trovato'));
        if (!navigator.geolocation) return Promise.reject(new Error('GPS non disponibile in questo browser'));

        showToast('Acquisizione GPS in corso...');
        return new Promise((resolve, reject) => {
            navigator.geolocation.getCurrentPosition((position) => {
                const utm = wgs84ToUtm(position.coords.latitude, position.coords.longitude);
                if (!utm || ![32632, 32633].includes(utm.epsg)) {
                    reject(new Error('Posizione fuori dalle zone UTM italiane supportate'));
                    return;
                }
                point.epsg = String(utm.epsg);
                point.utmEasting = utm.easting;
                point.utmNorthing = utm.northing;
                const readout = document.querySelector(`[data-utm-for="${CSS.escape(point.id)}"]`);
                if (readout) readout.textContent = utmReadoutText(point);
                scheduleSave(survey);
                showToast('Coordinate GPS acquisite');
                resolve();
            }, (error) => {
                const messages = {
                    1: 'Permesso GPS negato',
                    2: 'Posizione GPS non disponibile',
                    3: 'Tempo scaduto durante l’acquisizione GPS'
                };
                reject(new Error(messages[error.code] || 'Acquisizione GPS non riuscita'));
            }, { enableHighAccuracy: true, timeout: 20000, maximumAge: 0 });
        });
    }

    function imageElementFromFile(file) {
        return new Promise((resolve, reject) => {
            const url = URL.createObjectURL(file);
            const image = new Image();
            image.onload = () => {
                URL.revokeObjectURL(url);
                resolve(image);
            };
            image.onerror = () => {
                URL.revokeObjectURL(url);
                reject(new Error('Il file selezionato non è un’immagine leggibile'));
            };
            image.src = url;
        });
    }

    async function compressImage(file) {
        let bitmap;
        let image;
        if ('createImageBitmap' in window) {
            try {
                bitmap = await createImageBitmap(file);
            } catch (error) {
                image = await imageElementFromFile(file);
            }
        } else {
            image = await imageElementFromFile(file);
        }

        const source = bitmap || image;
        const maxSide = 1600;
        const scale = Math.min(1, maxSide / Math.max(source.width, source.height));
        const canvas = document.createElement('canvas');
        canvas.width = Math.max(1, Math.round(source.width * scale));
        canvas.height = Math.max(1, Math.round(source.height * scale));
        const context = canvas.getContext('2d');
        if (!context) throw new Error('Impossibile preparare la compressione della foto');
        context.drawImage(source, 0, 0, canvas.width, canvas.height);
        if (bitmap) bitmap.close();

        return new Promise((resolve, reject) => {
            canvas.toBlob((blob) => {
                if (!blob) {
                    reject(new Error('Compressione JPEG non riuscita'));
                    return;
                }
                resolve(blob);
            }, 'image/jpeg', 0.78);
        });
    }

    async function addPhotos(pointId, files) {
        const survey = getCurrentSurvey();
        const point = findPoint(survey, pointId);
        if (!survey || !point || !files.length) return;

        let added = 0;
        for (const file of files) {
            if (!file.type.startsWith('image/')) {
                showToast(`File non immagine ignorato: ${file.name}`);
                continue;
            }
            try {
                const blob = await compressImage(file);
                const sequence = nextPhotoSequence(point);
                point.photos.push({
                    id: newId('photo'),
                    name: photoFilename(point, new Date(), sequence),
                    sequence,
                    blob,
                    caption: '',
                    createdAt: new Date().toISOString()
                });
                added += 1;
            } catch (error) {
                reportError(`Foto non aggiunta (${file.name})`, error);
            }
        }

        if (added) {
            await saveSurvey(survey);
            renderPoints();
            showToast(`${added} ${added === 1 ? 'foto aggiunta' : 'foto aggiunte'} all’elemento`);
        }
    }

    function downloadBlob(blob, filename) {
        const url = URL.createObjectURL(blob);
        const link = document.createElement('a');
        link.href = url;
        link.download = filename;
        document.body.appendChild(link);
        link.click();
        link.remove();
        setTimeout(() => URL.revokeObjectURL(url), 30000);
    }

    function csvCell(value) {
        return `"${String(value ?? '').replace(/"/g, '""')}"`;
    }

    function buildSurveyCsv(survey) {
        const headers = [
            'Elemento', 'Data', 'Ora_Inizio', 'Ora_Fine',
            'EPSG', 'UTM_Est_m', 'UTM_Nord_m', 'Tipo_Scheda', 'Tipo',
            'Modello_Targa_Matricola', 'Operatore_Mansione', 'Tempo_Esposizione_Utilizzo',
            'Condizione_Fase_Lavoro', 'Rumore_Rilevato', 'Inizio_Rumore', 'Fine_Rumore',
            'Durata_Rumore', 'Rif_File_Misura_Fonometro', 'Vibrazioni_Rilevate', 'Tipo_Vibrazione',
            'Inizio_Vibrazioni', 'Fine_Vibrazioni', 'Durata_Vibrazioni', 'Rif_File_Misura_Accelerometro',
            'Note', 'Contatori', 'Campi_personalizzati', 'File_Foto'
        ];
        const rows = (survey.points || []).map((point) => {
            const start = (point.startedAt || '').split('T');
            const end = (point.endedAt || '').split('T');
            const specialProfile = isNoiseVibrationSurvey(survey);
            const counters = (point.counters || [])
                .map((counter) => `${counter.name || 'Contatore'}: ${Number(counter.value) || 0}`)
                .join('; ');
            const hasEasting = String(point.utmEasting ?? '').trim() !== '';
            const hasNorthing = String(point.utmNorthing ?? '').trim() !== '';
            const easting = Number(point.utmEasting);
            const northing = Number(point.utmNorthing);
            return [
                point.code,
                start[0] || survey.date || '',
                start[1] || '',
                end[1] || '',
                point.epsg ? String(point.epsg).replace(/^EPSG:/i, '') : '',
                hasEasting && Number.isFinite(easting) ? easting.toFixed(2) : '',
                hasNorthing && Number.isFinite(northing) ? northing.toFixed(2) : '',
                survey.category === 'sicurezza'
                    ? (specialProfile ? 'Rumore + Vibrazioni (Mezzi / Utensili)' : 'Generico')
                    : '',
                specialProfile ? (point.safetyType === 'utensile' ? 'Utensile' : 'Mezzo') : '',
                specialProfile ? point.equipmentRef : '',
                specialProfile ? point.operatorRole : '',
                survey.category === 'sicurezza' ? (point.exposureTime || '') : '',
                specialProfile ? point.workCondition : '',
                specialProfile ? (point.noiseEnabled ? 'Sì' : 'No') : '',
                specialProfile ? point.noiseStartedAt : '',
                specialProfile ? point.noiseEndedAt : '',
                specialProfile ? point.noiseDuration : '',
                specialProfile ? point.noiseReference : '',
                specialProfile ? (point.vibrationEnabled ? 'Sì' : 'No') : '',
                specialProfile && point.vibrationEnabled
                    ? (point.vibrationType === 'wbv' ? 'WBV (Corpo Intero)' : 'HAV (Mano-Braccio)')
                    : '',
                specialProfile ? point.vibrationStartedAt : '',
                specialProfile ? point.vibrationEndedAt : '',
                specialProfile ? point.vibrationDuration : '',
                specialProfile ? point.vibrationReference : '',
                point.note,
                counters,
                (point.customFields || [])
                    .filter((field) => field.label.trim())
                    .map((field) => `${field.label.trim()}: ${field.value}`)
                    .join(' | '),
                (point.photos || []).map((photo) => photo.name).join(' | ')
            ].map(csvCell).join(';');
        });
        return `\uFEFF${headers.map(csvCell).join(';')}\r\n${rows.join('\r\n')}`;
    }

    function exportSurveyCsv() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        const blob = new Blob([buildSurveyCsv(survey)], { type: 'text/csv;charset=utf-8' });
        return markSurveysExported([survey]).then(() => {
            downloadBlob(blob, `${sanitizeSegment(survey.name)}.csv`);
            showToast('Tabella CSV scaricata');
        });
    }

    async function exportSurveyData() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        if ((survey.points || []).some((point) => (point.photos || []).length > 0)) {
            await exportSurveyZip();
        } else {
            await exportSurveyCsv();
        }
    }

    function crc32(bytes) {
        let crc = 0xffffffff;
        for (const byte of bytes) {
            crc = CRC32_TABLE[(crc ^ byte) & 0xff] ^ (crc >>> 8);
        }
        return (crc ^ 0xffffffff) >>> 0;
    }

    function createStoredZip(entries) {
        if (entries.length > 0xffff) throw new Error('Il pacchetto supera il limite di file ZIP supportato');
        const encoder = new TextEncoder();
        const usedNames = new Set();
        let localOffset = 0;
        const localParts = [];
        const centralParts = [];

        for (const entry of entries) {
            const nameBytes = encoder.encode(entry.name);
            if (!nameBytes.length || entry.name.startsWith('/') || entry.name.includes('..')) {
                throw new Error('Nome file non valido nel pacchetto ZIP');
            }
            if (usedNames.has(entry.name)) {
                throw new Error(`Nome foto duplicato nel pacchetto: ${entry.name}`);
            }
            usedNames.add(entry.name);
            const data = entry.data;
            const size = data.byteLength;
            if (size > 0xffffffff || localOffset > 0xffffffff) {
                throw new Error('Il pacchetto supera il limite ZIP classico di 4 GB');
            }
            const checksum = crc32(data);
            const candidateDate = entry.date instanceof Date ? entry.date : new Date(entry.date || Date.now());
            const date = Number.isNaN(candidateDate.getTime()) ? new Date() : candidateDate;
            const dosTime = (date.getHours() << 11) | (date.getMinutes() << 5) | Math.floor(date.getSeconds() / 2);
            const dosDate = ((Math.min(2107, Math.max(1980, date.getFullYear())) - 1980) << 9)
                | ((date.getMonth() + 1) << 5) | date.getDate();
            const localHeader = new Uint8Array(30 + nameBytes.length);
            const localView = new DataView(localHeader.buffer);
            localView.setUint32(0, 0x04034b50, true);
            localView.setUint16(4, 20, true);
            localView.setUint16(6, 0x0800, true);
            localView.setUint16(8, 0, true);
            localView.setUint16(10, dosTime, true);
            localView.setUint16(12, dosDate, true);
            localView.setUint32(14, checksum, true);
            localView.setUint32(18, size, true);
            localView.setUint32(22, size, true);
            localView.setUint16(26, nameBytes.length, true);
            localView.setUint16(28, 0, true);
            localHeader.set(nameBytes, 30);
            localParts.push(localHeader, data);

            const centralHeader = new Uint8Array(46 + nameBytes.length);
            const centralView = new DataView(centralHeader.buffer);
            centralView.setUint32(0, 0x02014b50, true);
            centralView.setUint16(4, 20, true);
            centralView.setUint16(6, 20, true);
            centralView.setUint16(8, 0x0800, true);
            centralView.setUint16(10, 0, true);
            centralView.setUint16(12, dosTime, true);
            centralView.setUint16(14, dosDate, true);
            centralView.setUint32(16, checksum, true);
            centralView.setUint32(20, size, true);
            centralView.setUint32(24, size, true);
            centralView.setUint16(28, nameBytes.length, true);
            centralView.setUint16(30, 0, true);
            centralView.setUint16(32, 0, true);
            centralView.setUint16(34, 0, true);
            centralView.setUint16(36, 0, true);
            centralView.setUint32(38, entry.name.endsWith('/') ? 0x10 : 0, true);
            centralView.setUint32(42, localOffset, true);
            centralHeader.set(nameBytes, 46);
            centralParts.push(centralHeader);
            localOffset += localHeader.length + size;
        }

        const centralSize = centralParts.reduce((total, part) => total + part.length, 0);
        if (centralSize > 0xffffffff || localOffset > 0xffffffff) {
            throw new Error('Il pacchetto supera il limite ZIP classico di 4 GB');
        }
        const end = new Uint8Array(22);
        const endView = new DataView(end.buffer);
        endView.setUint32(0, 0x06054b50, true);
        endView.setUint16(4, 0, true);
        endView.setUint16(6, 0, true);
        endView.setUint16(8, entries.length, true);
        endView.setUint16(10, entries.length, true);
        endView.setUint32(12, centralSize, true);
        endView.setUint32(16, localOffset, true);
        endView.setUint16(20, 0, true);
        return new Blob([...localParts, ...centralParts, end], { type: 'application/zip' });
    }

    async function buildSurveyZip(survey) {
        const entries = [
            {
                name: `${sanitizeSegment(survey.name)}.csv`,
                data: new TextEncoder().encode(buildSurveyCsv(survey)),
                date: new Date()
            },
            { name: 'foto/', data: new Uint8Array(0), date: new Date() }
        ];
        const filenames = new Set();
        for (const point of survey.points || []) {
            for (const photo of point.photos || []) {
                const filename = String(photo.name || '');
                if (filename !== sanitizePhotoFilename(filename)) {
                    throw new Error('Rinomina la foto mantenendo un nome JPEG semplice prima di esportare');
                }
                if (filenames.has(filename)) {
                    throw new Error(`Rinomina la foto con un nome univoco prima di esportare: ${filename}`);
                }
                filenames.add(filename);
                entries.push({
                    name: `foto/${filename}`,
                    data: new Uint8Array(await photo.blob.arrayBuffer()),
                    date: new Date(photo.createdAt || Date.now())
                });
            }
        }
        return createStoredZip(entries);
    }

    async function exportSurveyZip() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        const blob = await buildSurveyZip(survey);
        await markSurveysExported([survey]);
        downloadBlob(blob, `${sanitizeSegment(survey.name)}.zip`);
        showToast('Pacchetto ZIP del sopralluogo scaricato');
    }

    async function markSurveysExported(items, exportedAt = Date.now()) {
        const previous = items.map((survey) => ({
            lastExportedAt: survey.lastExportedAt,
            updatedAt: survey.updatedAt
        }));
        items.forEach((survey) => {
            survey.lastExportedAt = exportedAt;
            survey.updatedAt = exportedAt;
        });
        try {
            await writeSurveys(items);
        } catch (error) {
            items.forEach((survey, index) => {
                if (previous[index].lastExportedAt === undefined) delete survey.lastExportedAt;
                else survey.lastExportedAt = previous[index].lastExportedAt;
                survey.updatedAt = previous[index].updatedAt;
            });
            throw error;
        }
        const current = getCurrentSurvey();
        if (current && items.some((survey) => survey.id === current.id)) updateExportBadge(current);
        renderSurveyList();
    }

    async function blobToBase64(blob) {
        const bytes = new Uint8Array(await blob.arrayBuffer());
        let binary = '';
        const chunkSize = 0x8000;
        for (let offset = 0; offset < bytes.length; offset += chunkSize) {
            binary += String.fromCharCode(...bytes.subarray(offset, offset + chunkSize));
        }
        return btoa(binary);
    }

    async function surveyForJsonExport(survey) {
        return {
            ...survey,
            points: await Promise.all((survey.points || []).map(async (point) => ({
                ...point,
                photos: await Promise.all((point.photos || []).map(async (photo) => ({
                    ...photo,
                    blob: {
                        type: photo.blob.type || 'image/jpeg',
                        base64: await blobToBase64(photo.blob)
                    }
                })))
            })))
        };
    }

    async function exportSurveyJson() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        const exportedAt = Date.now();
        const payload = {
            format: 'fieldnote-hse-survey',
            version: 1,
            survey: await surveyForJsonExport({ ...survey, lastExportedAt: exportedAt, updatedAt: exportedAt })
        };
        const blob = new Blob([JSON.stringify(payload, null, 2)], { type: 'application/json;charset=utf-8' });
        await markSurveysExported([survey], exportedAt);
        downloadBlob(blob, `${sanitizeSegment(survey.name)}.json`);
        showToast('JSON del sopralluogo scaricato');
    }

    async function exportAllSurveysJson() {
        await flushPendingSaves();
        const exportedAt = Date.now();
        const payload = {
            format: 'fieldnote-hse-backup',
            version: 1,
            surveys: await Promise.all(surveys.map((survey) =>
                surveyForJsonExport({ ...survey, lastExportedAt: exportedAt, updatedAt: exportedAt })
            ))
        };
        const blob = new Blob([JSON.stringify(payload, null, 2)], { type: 'application/json;charset=utf-8' });
        await markSurveysExported(surveys, exportedAt);
        downloadBlob(blob, `FieldNote_HSE_Backup_${localDate()}.json`);
        showToast('Backup JSON scaricato');
    }

    function decodeBase64Blob(value, type) {
        if (typeof value !== 'string' || value.length % 4 === 1 || !/^[A-Za-z0-9+/]*={0,2}$/.test(value)) {
            throw new Error('Una foto nel JSON non contiene base64 valido');
        }
        const binary = atob(value);
        const bytes = new Uint8Array(binary.length);
        for (let index = 0; index < binary.length; index += 1) bytes[index] = binary.charCodeAt(index);
        return new Blob([bytes], { type: type || 'image/jpeg' });
    }

    function surveysFromJson(payload) {
        if (Array.isArray(payload)) return payload;
        if (!payload || typeof payload !== 'object') throw new Error('Il JSON non contiene un sopralluogo valido');
        if (Array.isArray(payload.surveys)) return payload.surveys;
        if (payload.survey && typeof payload.survey === 'object') return [payload.survey];
        if (Array.isArray(payload.points)) return [payload];
        throw new Error('Il JSON non contiene un sopralluogo o un backup riconosciuto');
    }

    function normalizeImportedSurvey(source) {
        if (!source || typeof source !== 'object' || typeof source.id !== 'string' || !source.id.trim()
            || !Array.isArray(source.points)) {
            throw new Error('Ogni sopralluogo importato deve avere un ID e una lista di elementi');
        }
        const survey = {
            ...source,
            id: source.id,
            name: String(source.name || 'Sopralluogo senza nome'),
            category: source.category === 'sicurezza' ? 'sicurezza' : 'ambiente',
            date: String(source.date || localDate()),
            notes: String(source.notes || ''),
            archivedAt: Number(source.archivedAt) || null,
            lastExportedAt: Number(source.lastExportedAt) || null,
            points: source.points.map((sourcePoint) => {
                if (!sourcePoint || typeof sourcePoint !== 'object') {
                    throw new Error('Un elemento del JSON non è valido');
                }
                const point = { ...sourcePoint, photos: [] };
                point.photos = (Array.isArray(sourcePoint.photos) ? sourcePoint.photos : []).map((sourcePhoto) => {
                    if (!sourcePhoto || typeof sourcePhoto !== 'object') throw new Error('Una foto nel JSON non è valida');
                    const encoded = sourcePhoto.blob;
                    const blob = encoded instanceof Blob
                        ? encoded
                        : decodeBase64Blob(encoded?.base64 || sourcePhoto.blobBase64 || '', encoded?.type || sourcePhoto.type);
                    return {
                        ...sourcePhoto,
                        id: String(sourcePhoto.id || newId('photo')),
                        name: sanitizePhotoFilename(sourcePhoto.name),
                        blob
                    };
                });
                return point;
            }),
            createdAt: Number(source.createdAt) || Date.now(),
            updatedAt: Date.now()
        };
        normalizeSurveySchema(survey);
        return survey;
    }

    async function importSurveysJson(file) {
        await flushPendingSaves();
        const payload = JSON.parse(await file.text());
        const importedById = new Map();
        surveysFromJson(payload).forEach((source) => {
            const survey = normalizeImportedSurvey(source);
            importedById.set(survey.id, survey);
        });
        const imported = Array.from(importedById.values());
        if (!imported.length) throw new Error('Il file JSON non contiene sopralluoghi');
        await writeSurveys(imported);
        const merged = new Map(surveys.map((survey) => [survey.id, survey]));
        imported.forEach((survey) => merged.set(survey.id, survey));
        surveys = Array.from(merged.values());
        currentSurveySection = 'active';
        activeFilter = 'all';
        renderHome();
        showToast(`${imported.length} ${imported.length === 1 ? 'sopralluogo importato' : 'sopralluoghi importati/aggiornati'}`);
    }

    async function buildReportMarkup(survey, photoSource) {
        const category = survey.category === 'sicurezza' ? 'Sicurezza' : 'Ambiente';
        const categoryClass = survey.category === 'sicurezza' ? 'report-safety' : 'report-environment';
        const specialProfile = isNoiseVibrationSurvey(survey);
        const points = await Promise.all((survey.points || []).map(async (point) => {
            const counters = (point.counters || [])
                .map((counter) => `${escapeHtml(counter.name || 'Contatore')}: ${Number(counter.value) || 0}`)
                .join('; ') || '—';
            const photos = await Promise.all((point.photos || []).map(async (photo) => `
                <figure class="report-photo">
                    <img src="${escapeHtml(await photoSource(photo))}" alt="${escapeHtml(photo.name)}">
                    <figcaption>${escapeHtml(photo.name)}</figcaption>
                </figure>
            `));
            const customFields = (point.customFields || [])
                .filter((field) => field.label.trim())
                .map((field) => `<tr><th>${escapeHtml(field.label.trim())}</th><td>${escapeHtml(field.value || '—')}</td></tr>`);
            const specialRows = specialProfile ? `
                <tr><th>Tipo</th><td>${point.safetyType === 'utensile' ? 'Utensile' : 'Mezzo'}</td></tr>
                <tr><th>Modello / Targa / Matricola</th><td>${escapeHtml(point.equipmentRef || '—')}</td></tr>
                <tr><th>Operatore / Mansione</th><td>${escapeHtml(point.operatorRole || '—')}</td></tr>
                <tr><th>Condizione / Fase di lavoro</th><td>${escapeHtml(point.workCondition || '—')}</td></tr>
                <tr><th>Rumore rilevato</th><td>${point.noiseEnabled ? 'Sì' : 'No'}</td></tr>
                <tr><th>Inizio Rumore</th><td>${escapeHtml(point.noiseStartedAt || '—')}</td></tr>
                <tr><th>Fine Rumore</th><td>${escapeHtml(point.noiseEndedAt || '—')}</td></tr>
                <tr><th>Durata Rumore</th><td>${escapeHtml(point.noiseDuration || '—')}</td></tr>
                <tr><th>Rif. file / misura fonometro</th><td>${escapeHtml(point.noiseReference || '—')}</td></tr>
                <tr><th>Vibrazioni rilevate</th><td>${point.vibrationEnabled ? 'Sì' : 'No'}</td></tr>
                <tr><th>Tipo vibrazione</th><td>${point.vibrationEnabled ? (point.vibrationType === 'wbv' ? 'WBV (Corpo Intero)' : 'HAV (Mano-Braccio)') : '—'}</td></tr>
                <tr><th>Inizio Vibrazioni</th><td>${escapeHtml(point.vibrationStartedAt || '—')}</td></tr>
                <tr><th>Fine Vibrazioni</th><td>${escapeHtml(point.vibrationEndedAt || '—')}</td></tr>
                <tr><th>Durata Vibrazioni</th><td>${escapeHtml(point.vibrationDuration || '—')}</td></tr>
                <tr><th>Rif. file / misura accelerometro</th><td>${escapeHtml(point.vibrationReference || '—')}</td></tr>
            ` : '';
            const epsg = String(point.epsg || '').replace(/^EPSG:/i, '');
            const zone = epsg.slice(-2);
            const easting = Number(point.utmEasting);
            const northing = Number(point.utmNorthing);
            const hasCoordinates = String(point.utmEasting ?? '').trim() !== ''
                && String(point.utmNorthing ?? '').trim() !== ''
                && Number.isFinite(easting) && Number.isFinite(northing);
            const coordinateText = ['32632', '32633'].includes(epsg) && hasCoordinates
                ? `UTM ${zone}N · E ${Math.round(easting)} m · N ${Math.round(northing)} m · EPSG:${epsg}`
                : '—';
            return `
                <article class="report-point ${survey.category === 'sicurezza' ? 'report-point-safety' : 'report-point-environment'}">
                    <h3>${escapeHtml(point.code || 'Elemento')}</h3>
                    <table class="report-table"><tbody>
                        ${specialProfile ? '' : `<tr><th>Inizio / fine</th><td>${escapeHtml(point.startedAt || '—')} / ${escapeHtml(point.endedAt || '—')}</td></tr>`}
                        ${survey.category === 'sicurezza' ? `<tr><th>Tempo di esposizione / utilizzo</th><td>${escapeHtml(point.exposureTime || '—')}</td></tr>` : ''}
                        <tr><th>Coordinate UTM</th><td>${escapeHtml(coordinateText)}</td></tr>
                        ${specialRows}
                        <tr><th>Contatori</th><td>${counters}</td></tr>
                        <tr><th>Note</th><td>${escapeHtml(point.note || '—')}</td></tr>
                    </tbody></table>
                    ${customFields.length ? `<table class="report-table report-custom-fields"><tbody>${customFields.join('')}</tbody></table>` : ''}
                    ${photos.length ? `<div class="report-photos">${photos.join('')}</div>` : ''}
                </article>
            `;
        }));
        return `
            <header class="report-header ${categoryClass}">
                <h1>${escapeHtml(survey.name || 'Sopralluogo senza nome')}</h1>
                <p><strong>${category}</strong> · ${escapeHtml(survey.date || '—')}</p>
                ${specialProfile ? '<p>Rumore + Vibrazioni · Mezzi / Utensili</p>' : ''}
                ${survey.notes ? `<p class="report-notes">${escapeHtml(survey.notes)}</p>` : ''}
            </header>
            <h2>Elementi / rilievi</h2>
            ${points.join('') || '<p>Nessun elemento registrato.</p>'}
        `;
    }

    async function printSurveyReport() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        $('printReport').innerHTML = await buildReportMarkup(survey, async (photo) => photoObjectUrl(photo));
        window.print();
    }

    async function exportSurveyDoc() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        const markup = await buildReportMarkup(survey, async (photo) => {
            const base64 = await blobToBase64(photo.blob);
            return `data:${photo.blob.type || 'image/jpeg'};base64,${base64}`;
        });
        const documentHtml = `<!doctype html>
<html lang="it">
<head>
<meta charset="utf-8">
<title>${escapeHtml(survey.name || 'Report sopralluogo')}</title>
<style>
body{font-family:Arial,sans-serif;color:#17202a;margin:24px}
h1,h2,h3{margin:0 0 10px}
h2{margin-top:22px}
.report-header{padding:14px;border:2px solid #118A30;margin-bottom:18px}
.report-header.report-safety{border-color:#d97706;color:#92400e}
.report-header.report-environment{border-color:#118A30;color:#166534}
.report-notes{color:#17202a;white-space:pre-wrap}
.report-point{border:1px solid #d1d5db;padding:12px;margin:0 0 14px;page-break-inside:avoid}
.report-point-environment{border-left:4px solid #118A30}
.report-point-safety{border-left:4px solid #d97706}
.report-table{width:100%;border-collapse:collapse}
.report-table th,.report-table td{border:1px solid #cbd5e1;padding:6px;text-align:left;vertical-align:top}
.report-table th{width:27%;background:#f1f5f9}
.report-photos{margin-top:10px}
.report-photo{display:inline-block;width:210px;max-width:48%;margin:0 10px 10px 0;vertical-align:top;page-break-inside:avoid}
.report-photo img{display:block;width:100%;height:auto;max-height:180px;object-fit:contain}
.report-photo figcaption{font-size:11px;overflow-wrap:anywhere}
</style>
</head>
<body><main class="report-document">${markup}</main></body>
</html>`;
        downloadBlob(
            new Blob(['\uFEFF', documentHtml], { type: 'application/msword' }),
            `${sanitizeSegment(survey.name)}_Report.doc`
        );
        showToast('Documento editabile scaricato');
    }

    async function toggleSurveyArchive() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        survey.archivedAt = survey.archivedAt ? null : Date.now();
        await saveSurvey(survey);
        renderHome();
        showToast(survey.archivedAt ? 'Sopralluogo archiviato' : 'Sopralluogo ripristinato');
    }

    function handleFieldEdit(event) {
        const target = event.target;
        const survey = getCurrentSurvey();
        if (!survey) return;

        if (target.dataset.surveyField) {
            const field = target.dataset.surveyField;
            survey[field] = target.value;
            if (field === 'name') {
                $('editorTitle').textContent = target.value || 'Sopralluogo senza nome';
            } else if (field === 'category') {
                if (target.value !== 'sicurezza') survey.safetyProfile = 'generic';
                $('headerSubtitle').textContent = target.value === 'sicurezza'
                    ? 'Sopralluogo · Sicurezza'
                    : 'Sopralluogo · Ambiente';
                $('surveyProfileSummary').textContent = isNoiseVibrationSurvey(survey)
                    ? 'Rumore + Vibrazioni · Mezzi / Utensili'
                    : 'Scheda generica personalizzabile per ogni attività sul campo.';
                updateSurveyCategoryStyle(target.value);
                renderPoints();
            }
            scheduleSave(survey);
            return;
        }

        if (target.dataset.customField) {
            const point = findPoint(survey, target.dataset.pointId);
            const field = point?.customFields?.find((item) => item.id === target.dataset.customFieldId);
            if (!field) return;
            field[target.dataset.customField] = target.value;
            scheduleSave(survey);
            return;
        }

        if (target.dataset.counterField) {
            const point = findPoint(survey, target.dataset.pointId);
            const counter = point?.counters?.find((item) => item.id === target.dataset.counterId);
            if (!counter) return;
            counter[target.dataset.counterField] = target.value;
            scheduleSave(survey);
            return;
        }

        if (target.dataset.pointField) {
            const point = findPoint(survey, target.dataset.pointId);
            if (!point) return;
            const field = target.dataset.pointField;
            updatePointField(point, field, target.type === 'checkbox' ? target.checked : target.value);
            if (field === 'epsg' || field === 'utmEasting' || field === 'utmNorthing') {
                const readout = document.querySelector(`[data-utm-for="${CSS.escape(point.id)}"]`);
                if (readout) readout.textContent = utmReadoutText(point);
            }
            scheduleSave(survey);
            return;
        }

        if (target.dataset.photoName) {
            if (event.type === 'input') return;
            const point = (survey.points || []).find((item) =>
                (item.photos || []).some((photo) => photo.id === target.dataset.photoName)
            );
            const photo = point?.photos.find((item) => item.id === target.dataset.photoName);
            if (!photo) return;
            const filename = sanitizePhotoFilename(target.value);
            const duplicate = survey.points.some((item) => (item.photos || []).some((other) =>
                other.id !== photo.id && String(other.name || '').toLowerCase() === filename.toLowerCase()
            ));
            if (duplicate) {
                target.value = photo.name;
                showToast('Questo nome è già usato da un’altra foto del sopralluogo');
                return;
            }
            photo.name = filename;
            target.value = photo.name;
            scheduleSave(survey);
        }
    }

    async function handleClick(event) {
        const button = event.target.closest('[data-action]');
        if (!button) return;
        const action = button.dataset.action;
        const surveyId = button.dataset.surveyId;
        const pointId = button.dataset.pointId;

        if (action === 'open-survey') {
            openSurvey(surveyId);
        } else if (action === 'close-new-survey') {
            $('newSurveyModal').classList.add('hidden');
        } else if (action === 'filter') {
            activeFilter = button.dataset.filter;
            renderSurveyList();
        } else if (action === 'delete-survey') {
            event.stopPropagation();
            const survey = surveys.find((item) => item.id === surveyId);
            if (!survey || !window.confirm(`Eliminare il sopralluogo "${survey.name}" e tutte le sue foto?`)) return;
            clearTimeout(saveTimers.get(surveyId));
            saveTimers.delete(surveyId);
            await deleteSurveyRecord(surveyId);
            surveys = surveys.filter((item) => item.id !== surveyId);
            if (currentSurveyId === surveyId) renderHome();
            else renderSurveyList();
            cleanPhotoUrls();
            showToast('Sopralluogo eliminato');
        } else if (action === 'add-point') {
            addPoint();
        } else if (action === 'mark-end') {
            markEnd(pointId);
        } else if (action === 'mark-safety-end') {
            markSafetyEnd(pointId, button.dataset.timeField);
        } else if (action === 'get-gps') {
            await requestCoordinates(pointId);
        } else if (action === 'custom-field-add') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            if (!survey || !point) return;
            point.customFields = point.customFields || [];
            const field = { id: newId('custom-field'), label: '', value: '' };
            point.customFields.push(field);
            renderPoints();
            scheduleSave(survey);
            document.querySelector(`[data-custom-field-id="${CSS.escape(field.id)}"][data-custom-field="label"]`)?.focus();
        } else if (action === 'custom-field-delete') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            if (!survey || !point) return;
            point.customFields = (point.customFields || []).filter((field) => field.id !== button.dataset.customFieldId);
            renderPoints();
            scheduleSave(survey);
        } else if (action === 'save-custom-field-template') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            if (!survey || !point) return;
            const labels = Array.from(new Set((point.customFields || [])
                .map((field) => field.label.trim())
                .filter(Boolean)));
            if (!labels.length) {
                showToast('Aggiungi almeno un’etichetta prima di salvare il modello');
                return;
            }
            survey.customFieldTemplate = labels;
            renderPoints();
            scheduleSave(survey);
            showToast(`Modello del sopralluogo salvato (${labels.length} ${labels.length === 1 ? 'etichetta' : 'etichette'})`);
        } else if (action === 'counter-add') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            if (!survey || !point) return;
            point.counters = point.counters || [];
            const counter = makeCounter(`Contatore ${point.counters.length + 1}`);
            point.counters.push(counter);
            point.extrasEnabled = true;
            renderPoints();
            scheduleSave(survey);
            const nameInput = document.querySelector(`[data-counter-id="${CSS.escape(counter.id)}"][data-counter-field="name"]`);
            if (nameInput) nameInput.focus();
        } else if (action === 'counter-up' || action === 'counter-down' || action === 'counter-reset') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            const counter = point?.counters?.find((item) => item.id === button.dataset.counterId);
            if (!survey || !counter) return;
            if (action === 'counter-up') counter.value = (Number(counter.value) || 0) + 1;
            if (action === 'counter-down') counter.value = Math.max(0, (Number(counter.value) || 0) - 1);
            if (action === 'counter-reset') counter.value = 0;
            const output = document.querySelector(`[data-counter-value="${CSS.escape(counter.id)}"]`);
            if (output) output.textContent = counter.value;
            scheduleSave(survey);
        } else if (action === 'counter-delete') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            if (!survey || !point) return;
            point.counters = (point.counters || []).filter((counter) => counter.id !== button.dataset.counterId);
            renderPoints();
            scheduleSave(survey);
        } else if (action === 'delete-point') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            if (!point || !window.confirm(`Eliminare l’elemento "${point.code}" e le sue foto?`)) return;
            survey.points = survey.points.filter((item) => item.id !== pointId);
            await saveSurvey(survey);
            renderPoints();
        } else if (action === 'delete-photo') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            if (!point) return;
            point.photos = point.photos.filter((photo) => photo.id !== button.dataset.photoId);
            await saveSurvey(survey);
            renderPoints();
        } else if (action === 'download-photo') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            const photo = point?.photos.find((item) => item.id === button.dataset.photoId);
            if (photo && await confirmAction(`Vuoi scaricare la foto "${photo.name}"?`, 'Conferma download')) {
                downloadBlob(photo.blob, sanitizePhotoFilename(photo.name));
            }
        } else if (action === 'reference-delete') {
            const materialId = button.dataset.referenceId;
            await deleteReferenceMaterial(materialId);
            const url = referenceUrls.get(materialId);
            if (url) URL.revokeObjectURL(url);
            referenceUrls.delete(materialId);
            if (currentSurveyId) await renderReferenceMaterials(currentSurveyId);
            showToast('Materiale di riferimento eliminato');
        }
    }

    async function initialize() {
        db = await openDatabase();
        try {
            await migrateLegacySurveys();
        } catch (error) {
            reportError('Migrazione dei vecchi sopralluoghi non completata; i dati originali restano nel browser', error);
        }
        surveys = await getAllSurveys();
        for (const survey of surveys) {
            if (normalizeSurveySchema(survey)) await writeSurvey(survey);
        }
        renderHome();
    }

    $('newSurveyForm').addEventListener('submit', (event) => {
        createSurvey(event).catch((error) => reportError('Creazione sopralluogo non riuscita', error));
    });
    $('appVersion').addEventListener('click', handleVersionTap);
    $('toast').addEventListener('click', () => {
        clearTimeout($('toast')._timer);
        $('toast').classList.add('hidden');
        $('toast').classList.remove('easter-egg-toast');
    });

    $('btnNewSurvey').addEventListener('click', () => {
        updateNewSurveySafetyProfileVisibility();
        $('newSurveyModal').classList.remove('hidden');
        $('newSurveyName').focus();
    });
    $('newSurveyCategory').addEventListener('change', updateNewSurveySafetyProfileVisibility);
    $('btnBack').addEventListener('click', () => {
        flushPendingSaves()
            .then(renderHome)
            .catch((error) => reportError('Salvataggio prima del rientro non riuscito', error));
    });
    $('btnAddPoint').addEventListener('click', addPoint);
    $('referenceMaterialInput').addEventListener('change', (event) => {
        const input = event.target;
        const files = Array.from(input.files || []);
        input.value = '';
        addReferenceMaterials(files)
            .catch((error) => reportError('Caricamento materiale di riferimento non riuscito', error));
    });
    $('btnExportData').addEventListener('click', async () => {
        try {
            await flushPendingSaves();
            const survey = getCurrentSurvey();
            if (!survey) return;
            const photoCount = (survey.points || []).reduce((total, point) => total + (point.photos || []).length, 0);
            const message = photoCount
                ? `Sono presenti ${photoCount} foto: vuoi scaricare il pacchetto .zip (Tabella + Foto)?`
                : 'Nessuna foto presente: vuoi scaricare solo la tabella .csv?';
            if (await confirmAction(message, 'Conferma esportazione dati')) await exportSurveyData();
        } catch (error) {
            reportError('Esportazione dati non riuscita', error);
        }
    });
    $('btnExportJson').addEventListener('click', async () => {
        try {
            await flushPendingSaves();
            const survey = getCurrentSurvey();
            if (survey && await confirmAction(`Vuoi scaricare una copia completa del sopralluogo "${survey.name}" in formato JSON, incluse le foto?`)) {
                await exportSurveyJson();
            }
        } catch (error) {
            reportError('Esportazione JSON non riuscita', error);
        }
    });
    $('btnBackupJson').addEventListener('click', async () => {
        try {
            await flushPendingSaves();
            if (await confirmAction(`Vuoi scaricare un backup completo in JSON di tutti i ${surveys.length} sopralluoghi, incluse le foto?`)) {
                await exportAllSurveysJson();
            }
        } catch (error) {
            reportError('Backup JSON non riuscito', error);
        }
    });
    $('btnArchiveSurvey').addEventListener('click', async () => {
        try {
            await flushPendingSaves();
            const survey = getCurrentSurvey();
            if (!survey) return;
            const restoring = Boolean(survey.archivedAt);
            const message = restoring
                ? `Vuoi ripristinare "${survey.name}" tra i sopralluoghi attivi?`
                : `Vuoi spostare "${survey.name}" in Archivio?`;
            if (await confirmAction(message, restoring ? 'Conferma ripristino' : 'Conferma archiviazione')) {
                await toggleSurveyArchive();
            }
        } catch (error) {
            reportError('Aggiornamento archivio non riuscito', error);
        }
    });
    $('btnExportReport').addEventListener('click', async () => {
        try {
            await flushPendingSaves();
            const survey = getCurrentSurvey();
            if (!survey) return;
            const format = await chooseReportFormat();
            if (!format) return;
            const isPrint = format === 'print';
            const message = isPrint
                ? `Vuoi aprire il report di "${survey.name}" per stamparlo o salvarlo in PDF?`
                : `Vuoi scaricare il report di "${survey.name}" come documento editabile .doc, con le foto incorporate?`;
            if (!await confirmAction(message, 'Conferma esportazione report')) return;
            if (isPrint) await printSurveyReport();
            else await exportSurveyDoc();
        } catch (error) {
            reportError('Esportazione report non riuscita', error);
        }
    });
    $('btnCancelAction').addEventListener('click', () => resolveActionConfirmation(false));
    $('btnConfirmAction').addEventListener('click', () => resolveActionConfirmation(true));
    $('confirmActionModal').addEventListener('click', (event) => {
        if (event.target === $('confirmActionModal')) resolveActionConfirmation(false);
    });
    $('btnReportPrint').addEventListener('click', () => resolveReportFormat('print'));
    $('btnReportDoc').addEventListener('click', () => resolveReportFormat('doc'));
    $('btnCancelReport').addEventListener('click', () => resolveReportFormat(null));
    $('reportFormatModal').addEventListener('click', (event) => {
        if (event.target === $('reportFormatModal')) resolveReportFormat(null);
    });
    document.addEventListener('keydown', (event) => {
        if (event.key !== 'Escape') return;
        if (!$('confirmActionModal').classList.contains('hidden')) resolveActionConfirmation(false);
        else if (!$('reportFormatModal').classList.contains('hidden')) resolveReportFormat(null);
    });
    $('btnDeleteSurvey').addEventListener('click', () => {
        const survey = getCurrentSurvey();
        if (!survey) return;
        const card = document.querySelector(`[data-action="delete-survey"][data-survey-id="${CSS.escape(survey.id)}"]`);
        if (card) card.click();
        else {
            if (!window.confirm(`Eliminare il sopralluogo "${survey.name}" e tutte le sue foto?`)) return;
            deleteSurveyRecord(survey.id)
                .then(() => {
                    surveys = surveys.filter((item) => item.id !== survey.id);
                    renderHome();
                    cleanPhotoUrls();
                    showToast('Sopralluogo eliminato');
                })
                .catch((error) => reportError('Eliminazione sopralluogo non riuscita', error));
        }
    });

    document.addEventListener('click', (event) => {
        const surveyViewButton = event.target.closest('[data-survey-view]');
        if (surveyViewButton) {
            currentSurveySection = surveyViewButton.dataset.surveyView;
            activeFilter = 'all';
            renderSurveyList();
            return;
        }
        const filter = event.target.closest('[data-filter]');
        if (filter) {
            activeFilter = filter.dataset.filter;
            renderSurveyList();
            return;
        }
        handleClick(event).catch((error) => reportError('Operazione non riuscita', error));
    });
    document.addEventListener('input', handleFieldEdit);
    document.addEventListener('change', (event) => {
        if (event.target.matches('#importJsonInput')) {
            const file = event.target.files?.[0];
            event.target.value = '';
            if (file) {
                importSurveysJson(file).catch((error) => reportError('Importazione JSON non riuscita', error));
            }
            return;
        }
        if (event.target.matches('[data-photo-input]')) {
            const pointId = event.target.dataset.photoInput;
            const files = Array.from(event.target.files || []);
            event.target.value = '';
            addPhotos(pointId, files).catch((error) => reportError('Aggiunta foto non riuscita', error));
            return;
        }
        handleFieldEdit(event);
    });

    window.addEventListener('pagehide', () => {
        for (const url of photoUrls.values()) URL.revokeObjectURL(url);
        photoUrls.clear();
    });

    initialize().catch((error) => {
        reportError('Impossibile aprire l’archivio offline', error);
        $('storageError').classList.remove('hidden');
        $('storageError').textContent = `Archivio locale non disponibile: ${error.message}`;
        $('btnNewSurvey').disabled = true;
    });
})();
