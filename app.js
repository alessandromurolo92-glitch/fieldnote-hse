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

    function blockPhotoFilename(point, block, blockIndex, sequence) {
        const pointCode = sanitizeSegment(point.code).replace(/^P(\d+)$/i, (_, number) => `P${number.padStart(2, '0')}`);
        const blockCode = `B${String(blockIndex + 1).padStart(2, '0')}`;
        return `${pointCode}_${blockCode}_${sanitizeSegment(block.label || block.type)}_${sequence}.jpg`;
    }

    function surveyPhotoEntries(survey) {
        return (survey.points || []).flatMap((point) => [
            ...(point.photos || []).map((photo) => ({ point, block: null, photo, photos: point.photos })),
            ...(point.blocks || []).flatMap((block) =>
                (block.photos || []).map((photo) => ({ point, block, photo, photos: block.photos }))
            )
        ]);
    }

    function findSurveyPhoto(survey, photoId) {
        return surveyPhotoEntries(survey).find((entry) => entry.photo.id === photoId);
    }

    function nextUniqueBlockPhoto(point, block, blockIndex, survey) {
        const usedNames = new Set(surveyPhotoEntries(survey).map(({ photo }) => String(photo.name || '').toLowerCase()));
        let sequence = nextPhotoSequence(block);
        let name = blockPhotoFilename(point, block, blockIndex, sequence);
        while (usedNames.has(name.toLowerCase())) {
            sequence += 1;
            name = blockPhotoFilename(point, block, blockIndex, sequence);
        }
        return { name, sequence };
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
            epsg: '',
            utmEasting: '',
            utmNorthing: '',
            note: '',
            photos: [],
            blockSchemaVersion: 1,
            blocks: customFieldTemplate.map((label) => ({
                id: newId('block'),
                type: 'measure',
                label,
                value: ''
            })),
            customFields: customFieldTemplate.map((label) => ({
                id: newId('custom-field'),
                label,
                value: ''
            })),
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
            delete firstPoint.blocks;
            delete firstPoint.blockSchemaVersion;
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
        if (typeof survey.instructions !== 'string') {
            survey.instructions = '';
            changed = true;
        }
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
            if (!Array.isArray(point.blocks)) {
                const blocks = (point.customFields || []).map((field) => ({
                    id: newId('block'),
                    type: 'measure',
                    label: String(field.label || ''),
                    value: String(field.value || '')
                }));
                (point.counters || []).forEach((counter) => blocks.push({
                    id: newId('block'),
                    type: 'status',
                    label: String(counter.name || 'Conteggio'),
                    mode: 'count',
                    count: Number(counter.value) || 0
                }));
                const legacyDurations = [
                    ['Tempo di esposizione', point.exposureTime, '', '', ''],
                    ['Rumore', '', point.noiseStartedAt, point.noiseEndedAt, point.noiseDuration],
                    ['Vibrazioni', '', point.vibrationStartedAt, point.vibrationEndedAt, point.vibrationDuration]
                ];
                legacyDurations.forEach(([label, value, start, end, duration]) => {
                    if (value || start || end || duration) {
                        blocks.push({
                            id: newId('block'),
                            type: 'duration',
                            label,
                            start: start || '',
                            end: end || '',
                            duration: duration || value || ''
                        });
                    }
                });
                [['File fonometro', point.noiseReference], ['File accelerometro', point.vibrationReference]]
                    .forEach(([label, value]) => {
                        if (value) blocks.push({
                            id: newId('block'),
                            type: 'reference',
                            label,
                            value
                        });
                    });
                if (point.noiseEnabled || point.vibrationEnabled) {
                    if (point.noiseEnabled) blocks.push({
                        id: newId('block'), type: 'status', label: 'Rumore rilevato', mode: 'status', status: 'OK'
                    });
                    if (point.vibrationEnabled) blocks.push({
                        id: newId('block'), type: 'measure', label: 'Tipo vibrazione',
                        value: point.vibrationType === 'wbv' ? 'WBV' : 'HAV'
                    });
                }
                point.blocks = blocks;
                changed = true;
            }
            point.blocks = point.blocks.map((source) => {
                const block = source && typeof source === 'object' ? source : {};
                const type = ['measure', 'duration', 'status', 'reference'].includes(block.type)
                    ? block.type : 'measure';
                const normalized = {
                    ...block,
                    id: String(block.id || newId('block')),
                    type,
                    label: String(block.label ?? '')
                };
                if (type === 'duration') {
                    normalized.start = String(block.start ?? '');
                    normalized.end = String(block.end ?? '');
                    normalized.duration = String(block.duration ?? '');
                } else if (type === 'status') {
                    normalized.mode = block.mode === 'count' ? 'count' : 'status';
                    normalized.count = Math.max(0, Number(block.count) || 0);
                    normalized.status = ['OK', 'Non conforme', 'Da verificare'].includes(block.status)
                        ? block.status : '';
                } else {
                    normalized.value = String(block.value ?? '');
                }
                normalized.notes = String(block.notes ?? '');
                normalized.photos = Array.isArray(block.photos) ? block.photos.map((photo) => {
                    if (!photo || typeof photo !== 'object') {
                        throw new Error('Una foto di un blocco nell’archivio locale non è valida');
                    }
                    const normalizedPhoto = {
                        ...photo,
                        id: String(photo.id || newId('photo')),
                        name: sanitizePhotoFilename(photo.name)
                    };
                    if (photo.id !== normalizedPhoto.id || photo.name !== normalizedPhoto.name) changed = true;
                    return normalizedPhoto;
                }) : [];
                if (JSON.stringify(block) !== JSON.stringify(normalized)) changed = true;
                return normalized;
            });
            if (point.blockSchemaVersion !== 1) {
                point.blockSchemaVersion = 1;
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
            .sort((first, second) => second.updatedAt - first.updatedAt);
        $('emptyState').classList.toggle('hidden', filtered.length > 0);
        $('emptyState').querySelector('strong').textContent = currentSurveySection === 'archive'
            ? 'Archivio vuoto'
            : 'Nessun sopralluogo salvato';
        $('emptyState').querySelector('p').textContent = currentSurveySection === 'archive'
            ? 'I sopralluoghi archiviati compariranno qui.'
            : 'Creane uno per iniziare a registrare elementi di rilievo.';
        list.innerHTML = filtered.map((survey) => `
            <article class="survey-card">
                <button type="button" class="survey-open" data-action="open-survey" data-survey-id="${escapeHtml(survey.id)}">
                    <span class="survey-card-title">${escapeHtml(survey.name || 'Sopralluogo senza nome')}</span>
                    <span class="survey-card-meta">${escapeHtml(survey.date || '')} · ${(survey.points || []).length} ${(survey.points || []).length === 1 ? 'elemento' : 'elementi'}</span>
                    ${survey.lastExportedAt ? `<span class="export-badge">Esportato · ${escapeHtml(new Date(survey.lastExportedAt).toLocaleDateString())}</span>` : ''}
                    ${survey.notes ? `<span class="survey-card-notes">${escapeHtml(survey.notes)}</span>` : ''}
                </button>
                <button type="button" class="icon-button danger" data-action="delete-survey" data-survey-id="${escapeHtml(survey.id)}" aria-label="Elimina sopralluogo">Elimina</button>
            </article>
        `).join('');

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
        $('surveyDate').value = survey.date || localDate();
        $('surveyNotes').value = survey.notes || '';
        $('surveyInstructions').value = survey.instructions || '';
        $('headerSubtitle').textContent = 'Scheda universale · Offline';
        $('editorTitle').textContent = survey.name || 'Sopralluogo senza nome';
        $('surveyProfileSummary').textContent = 'Rilievo universale con blocchi personalizzabili.';
        updateSurveyCategoryStyle('ambiente');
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
            surveyPhotoEntries(survey).map(({ photo }) => photo.id)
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

    function blockStatusClass(status) {
        if (status === 'OK') return 'block-state-ok';
        if (status === 'Da verificare') return 'block-state-review';
        if (status === 'Non conforme') return 'block-state-nonconforming';
        return '';
    }

    function renderBlock(pointId, block) {
        const blockId = escapeHtml(block.id);
        const blockTypes = {
            measure: 'Dato / Misura',
            duration: 'Durata / Orario',
            status: 'Conteggio / Stato',
            reference: 'Riferimento'
        };
        const hasBlockNote = String(block.notes || '').trim().length > 0;
        const blockPhotos = (block.photos || []).map((photo) => `
            <article class="photo-card block-photo-card">
                <a class="block-photo-preview-link" href="${photoObjectUrl(photo)}" target="_blank" rel="noopener" aria-label="Apri anteprima ${escapeHtml(photo.name)}">
                    <img class="photo-preview" src="${photoObjectUrl(photo)}" alt="${escapeHtml(photo.name)}">
                </a>
                <input id="block-photo-name-${escapeHtml(photo.id)}" class="form-control photo-name" type="text" value="${escapeHtml(photo.name)}" aria-label="Nome file della foto" data-photo-name="${escapeHtml(photo.id)}" autocomplete="off">
                <div class="photo-actions">
                    <button type="button" class="button-secondary" data-action="download-photo" data-point-id="${pointId}" data-block-id="${blockId}" data-photo-id="${escapeHtml(photo.id)}">Scarica</button>
                    <button type="button" class="button-danger" data-action="delete-photo" data-point-id="${pointId}" data-block-id="${blockId}" data-photo-id="${escapeHtml(photo.id)}">Rimuovi</button>
                </div>
            </article>
        `).join('');
        const noteIndicator = `<span class="block-tool-indicator${hasBlockNote ? '' : ' hidden'}" data-note-indicator aria-hidden="true">1</span>`;
        const photoCount = (block.photos || []).length;
        const photoIndicator = `<span class="block-tool-indicator${photoCount ? '' : ' hidden'}" aria-hidden="true">${photoCount}</span>`;
        let fields = '';
        if (block.type === 'measure') {
            fields = `
                <label class="field-label">Valore
                    <input class="form-control" type="text" value="${escapeHtml(block.value)}" data-point-id="${pointId}" data-block-id="${blockId}" data-block-field="value" placeholder="es. 24 °C, 120 cm, SN-4821">
                </label>`;
        } else if (block.type === 'duration') {
            fields = `
                <label class="field-label">Inizio
                    <input class="form-control" type="datetime-local" value="${escapeHtml(block.start)}" data-point-id="${pointId}" data-block-id="${blockId}" data-block-field="start">
                </label>
                <label class="field-label">Fine
                    <span class="field-inline">
                        <input class="form-control" type="datetime-local" value="${escapeHtml(block.end)}" data-point-id="${pointId}" data-block-id="${blockId}" data-block-field="end">
                        <button type="button" class="button-secondary" data-action="mark-block-end" data-point-id="${pointId}" data-block-id="${blockId}">Segna fine</button>
                    </span>
                </label>
                <label class="field-label">Durata
                    <input class="form-control" type="text" value="${escapeHtml(block.duration)}" data-point-id="${pointId}" data-block-id="${blockId}" data-block-field="duration" placeholder="es. 15 min, 08:30–09:15">
                </label>`;
        } else if (block.type === 'status') {
            const statusClass = blockStatusClass(block.status);
            fields = block.mode === 'count'
                ? `<div class="block-counter">
                        <button type="button" class="button-secondary" data-action="block-count-step" data-delta="-1" data-point-id="${pointId}" data-block-id="${blockId}" aria-label="Diminuisci">−</button>
                        <output class="counter-value" data-block-count="${blockId}">${Number(block.count) || 0}</output>
                        <button type="button" class="button-primary" data-action="block-count-step" data-delta="1" data-point-id="${pointId}" data-block-id="${blockId}" aria-label="Aumenta">+</button>
                    </div>
                    <button type="button" class="button-secondary block-mode-toggle" data-action="block-mode-toggle" data-point-id="${pointId}" data-block-id="${blockId}">Usa stato</button>`
                : `<label class="field-label">Stato
                        <select class="form-control ${statusClass}" data-point-id="${pointId}" data-block-id="${blockId}" data-block-field="status">
                            <option value="" ${block.status ? '' : 'selected'}>Seleziona...</option>
                            <option value="OK" ${block.status === 'OK' ? 'selected' : ''}>OK</option>
                            <option value="Non conforme" ${block.status === 'Non conforme' ? 'selected' : ''}>Non conforme</option>
                            <option value="Da verificare" ${block.status === 'Da verificare' ? 'selected' : ''}>Da verificare</option>
                        </select>
                    </label>
                    <button type="button" class="button-secondary block-mode-toggle" data-action="block-mode-toggle" data-point-id="${pointId}" data-block-id="${blockId}">Usa contatore</button>`;
        } else {
            fields = `
                <label class="field-label">Codice / ID
                    <input class="form-control" type="text" value="${escapeHtml(block.value)}" data-point-id="${pointId}" data-block-id="${blockId}" data-block-field="value" placeholder="es. MIS_04, LAB-B2, Tav. 3">
                </label>`;
        }
        return `
            <section class="universal-block universal-block-${escapeHtml(block.type)}">
                <div class="block-header">
                    <span class="block-type-badge">${blockTypes[block.type] || blockTypes.measure}</span>
                    <div class="block-actions">
                        <button type="button" class="block-tool-button" data-action="block-note-toggle" data-point-id="${pointId}" data-block-id="${blockId}" aria-label="${hasBlockNote ? 'Apri o chiudi la nota del blocco' : 'Aggiungi nota al blocco'}" aria-expanded="${hasBlockNote ? 'true' : 'false'}" title="Nota del blocco">
                            <span aria-hidden="true">💬</span>${noteIndicator}
                        </button>
                        <button type="button" class="block-tool-button" data-action="block-photo-open" data-point-id="${pointId}" data-block-id="${blockId}" aria-label="Aggiungi foto al blocco" title="Aggiungi o scatta foto">
                            <span aria-hidden="true">📷</span>${photoIndicator}
                        </button>
                        <button type="button" class="button-danger block-delete" data-action="block-delete" data-point-id="${pointId}" data-block-id="${blockId}" aria-label="Rimuovi blocco">×</button>
                    </div>
                </div>
                <div class="block-fields">
                    <label class="field-label">Etichetta
                        <input class="form-control" type="text" value="${escapeHtml(block.label)}" data-point-id="${pointId}" data-block-id="${blockId}" data-block-field="label" placeholder="${
                            block.type === 'measure'
                                ? 'es. Temperatura, Altezza, Matricola, Diametro'
                                : block.type === 'duration'
                                    ? 'es. Misura strumento, Esposizione operatore, Prova'
                                    : block.type === 'status'
                                        ? 'es. Estintori scaduti, Chiusini danneggiati, DPI presenti'
                                        : 'es. File fonometro, Campione lab, Tavola planimetria'
                        }">
                    </label>
                    ${fields}
                </div>
                ${blockPhotos ? `<div class="block-photo-grid">${blockPhotos}</div>` : ''}
                <details class="block-note-editor" ${hasBlockNote ? 'open' : ''}>
                    <label class="field-label">Nota del blocco
                        <textarea class="form-control" rows="2" maxlength="1000" data-point-id="${pointId}" data-block-id="${blockId}" data-block-field="notes" placeholder="Nota breve riferita solo a questo blocco...">${escapeHtml(block.notes || '')}</textarea>
                    </label>
                </details>
                <input class="hidden" type="file" accept="image/*" capture="environment" multiple data-block-photo-input="${pointId}" data-block-id="${blockId}">
            </section>
        `;
    }

    function renderPoint(survey, point) {
        const pointId = escapeHtml(point.id);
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
        const createdAt = String(point.startedAt || '').replace('T', ' ');
        return `
            <article class="point-card" data-point-card="${pointId}">
                <div class="point-heading">
                    <label class="field-label point-title-label" for="point-code-${pointId}">ID / Titolo del punto
                        <input id="point-code-${pointId}" class="form-control point-code" type="text" value="${escapeHtml(point.code)}" data-point-id="${pointId}" data-point-field="code" maxlength="80">
                    </label>
                    <button type="button" class="button-danger" data-action="delete-point" data-point-id="${pointId}">Elimina punto</button>
                </div>
                <div class="point-meta">
                    <span>Creato: ${escapeHtml(createdAt || '—')}</span>
                    <div class="utm-readout" data-utm-for="${pointId}" role="status">${escapeHtml(utmReadoutText(point))}</div>
                    <button type="button" class="button-secondary gps-button" data-action="get-gps" data-point-id="${pointId}">Acquisisci coordinate GPS</button>
                </div>
                <label class="field-label">Note libere
                    <textarea class="form-control" rows="3" data-point-id="${pointId}" data-point-field="note" placeholder="Osservazioni dell’elemento...">${escapeHtml(point.note)}</textarea>
                </label>
                <section class="universal-blocks">
                    <h3 class="extra-title">Blocchi del punto</h3>
                    <div class="universal-block-list">${(point.blocks || []).map((block) => renderBlock(pointId, block)).join('')
                        || '<p class="custom-field-empty">Nessun blocco aggiunto.</p>'}</div>
                    <div class="add-block-bar">
                        <select class="form-control" aria-label="Tipo di blocco da aggiungere" data-block-type-picker="${pointId}">
                            <option value="measure">Dato / Misura</option>
                            <option value="duration">Durata / Orario</option>
                            <option value="status">Conteggio / Stato</option>
                            <option value="reference">Riferimento</option>
                        </select>
                        <button type="button" class="button-secondary" data-action="block-add" data-point-id="${pointId}">+ Aggiungi blocco</button>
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
                    <div class="photo-grid">${photos || '<p class="empty-photos">Nessuna foto allegata a questo punto.</p>'}</div>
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

    function makeBlock(type) {
        const block = { id: newId('block'), type, label: '', notes: '', photos: [] };
        if (type === 'duration') Object.assign(block, { start: '', end: '', duration: '' });
        else if (type === 'status') Object.assign(block, { mode: 'count', count: 0, status: '' });
        else Object.assign(block, { value: '' });
        return block;
    }

    function calculatedDuration(start, end) {
        if (!start || !end) return '';
        const elapsed = new Date(end).getTime() - new Date(start).getTime();
        if (!Number.isFinite(elapsed) || elapsed < 0) return '';
        const minutes = Math.floor(elapsed / 60000);
        const hours = Math.floor(minutes / 60);
        const remainingMinutes = minutes % 60;
        return [hours ? `${hours} h` : '', remainingMinutes ? `${remainingMinutes} min` : '']
            .filter(Boolean).join(' ') || '0 min';
    }

    async function createSurvey(event) {
        event.preventDefault();
        const name = $('newSurveyName').value.trim();
        if (!name) {
            $('newSurveyName').focus();
            showToast('Inserisci il nome del sopralluogo');
            return;
        }

        const survey = {
            id: newId('survey'),
            name,
            category: 'ambiente',
            safetyProfile: 'generic',
            date: localDate(),
            notes: '',
            instructions: '',
            points: [],
            createdAt: Date.now(),
            updatedAt: Date.now()
        };
        await writeSurvey(survey);
        surveys.unshift(survey);
        $('newSurveyModal').classList.add('hidden');
        $('newSurveyForm').reset();
        openSurvey(survey.id);
        showToast('Sopralluogo creato');
    }

    function addPoint() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        survey.points = survey.points || [];
        const previousPoint = survey.points[survey.points.length - 1];
        const template = (previousPoint?.blocks || []).map((block) => ({
            type: block.type,
            label: block.label,
            mode: block.mode
        }));
        const point = makePoint(nextPointCode(survey.points), localDateTime());
        point.blocks = template.map((block) => ({
            id: newId('block'),
            type: block.type,
            label: block.label,
            notes: '',
            photos: [],
            ...(block.type === 'duration' ? { start: '', end: '', duration: '' } : {}),
            ...(block.type === 'status' ? { mode: block.mode === 'count' ? 'count' : 'status', count: 0, status: '' } : {}),
            ...(['measure', 'reference'].includes(block.type) ? { value: '' } : {})
        }));
        survey.points.push(point);
        renderPoints();
        scheduleSave(survey);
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

    async function addPhotos(pointId, files, blockId = null) {
        const survey = getCurrentSurvey();
        const point = findPoint(survey, pointId);
        if (!survey || !point || !files.length) return;
        const block = blockId ? point.blocks?.find((item) => item.id === blockId) : null;
        if (blockId && !block) return;
        const photos = block ? block.photos : point.photos;
        if (!Array.isArray(photos)) {
            if (block) block.photos = [];
            else point.photos = [];
        }
        const targetPhotos = block ? block.photos : point.photos;
        const blockIndex = block ? point.blocks.indexOf(block) : -1;

        let added = 0;
        for (const file of files) {
            if (!file.type.startsWith('image/')) {
                showToast(`File non immagine ignorato: ${file.name}`);
                continue;
            }
            try {
                const blob = await compressImage(file);
                const blockPhoto = block ? nextUniqueBlockPhoto(point, block, blockIndex, survey) : null;
                const sequence = blockPhoto?.sequence || nextPhotoSequence(point);
                targetPhotos.push({
                    id: newId('photo'),
                    name: blockPhoto?.name || photoFilename(point, new Date(), sequence),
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
            showToast(`${added} ${added === 1 ? 'foto aggiunta' : 'foto aggiunte'} ${block ? 'al blocco' : 'al punto'}`);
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

    function blockExportValue(block) {
        if (block.type === 'duration') {
            return [
                block.start && `Inizio: ${block.start.replace('T', ' ')}`,
                block.end && `Fine: ${block.end.replace('T', ' ')}`,
                block.duration && `Durata: ${block.duration}`
            ].filter(Boolean).join(' · ');
        }
        if (block.type === 'status') {
            return block.mode === 'count' ? String(Number(block.count) || 0) : String(block.status || '');
        }
        return String(block.value || '');
    }

    function blockCsvLabel(block) {
        const label = String(block.label || '').trim();
        if (label) return label;
        return {
            measure: 'Dato / Misura',
            duration: 'Durata / Orario',
            status: 'Conteggio / Stato',
            reference: 'Riferimento'
        }[block.type] || 'Blocco';
    }

    function blockCsvValue(block) {
        if (block.type !== 'duration') return blockExportValue(block);
        const interval = [block.start, block.end].filter(Boolean).map((value) => value.replace('T', ' ')).join(' - ');
        const duration = block.duration ? `(${block.duration})` : '';
        return [interval, duration].filter(Boolean).join(' ');
    }

    function buildSurveyCsv(survey) {
        const fixedHeaders = ['Titolo', 'Ora', 'EPSG', 'UTM_Est_m', 'UTM_Nord_m', 'Note_Punto', 'Foto_Punto'];
        const columnsByLabel = new Map();
        (survey.points || []).forEach((point) => {
            (point.blocks || []).forEach((block) => {
                const label = blockCsvLabel(block);
                const column = columnsByLabel.get(label) || { label, hasNote: false, hasPhoto: false };
                column.hasNote ||= String(block.notes || '').trim().length > 0;
                column.hasPhoto ||= (block.photos || []).length > 0;
                columnsByLabel.set(label, column);
            });
        });
        const blockColumns = Array.from(columnsByLabel.values());
        const blockHeaders = blockColumns.flatMap((column) => [
            column.label,
            ...(column.hasNote ? [`${column.label}_Nota`] : []),
            ...(column.hasPhoto ? [`${column.label}_Foto`] : [])
        ]);
        const headers = [...fixedHeaders, ...blockHeaders];
        const rows = (survey.points || []).map((point) => {
            const start = (point.startedAt || '').split('T');
            const hasEasting = String(point.utmEasting ?? '').trim() !== '';
            const hasNorthing = String(point.utmNorthing ?? '').trim() !== '';
            const easting = Number(point.utmEasting);
            const northing = Number(point.utmNorthing);
            const blocksByLabel = new Map();
            (point.blocks || []).forEach((block) => {
                const label = blockCsvLabel(block);
                const blocks = blocksByLabel.get(label) || [];
                blocks.push(block);
                blocksByLabel.set(label, blocks);
            });
            const dynamicValues = blockColumns.flatMap((column) => {
                const blocks = blocksByLabel.get(column.label) || [];
                const values = [blocks.map(blockCsvValue).filter((value) => String(value).trim()).join(' | ')];
                if (column.hasNote) values.push(blocks.map((block) => block.notes || '').filter((value) => String(value).trim()).join(' | '));
                if (column.hasPhoto) values.push(blocks.flatMap((block) => block.photos || []).map((photo) => photo.name).join(' | '));
                return values;
            });
            return [
                point.code,
                start[1] || '',
                point.epsg ? String(point.epsg).replace(/^EPSG:/i, '') : '',
                hasEasting && Number.isFinite(easting) ? easting.toFixed(2) : '',
                hasNorthing && Number.isFinite(northing) ? northing.toFixed(2) : '',
                point.note,
                (point.photos || []).map((photo) => photo.name).join(' | '),
                ...dynamicValues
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
        if (surveyPhotoEntries(survey).length > 0) {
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
        for (const { photo } of surveyPhotoEntries(survey)) {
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
        const exportableSurvey = { ...survey };
        delete exportableSurvey.instructions;
        const exportedPhotos = (photos) => Promise.all((photos || []).map(async (photo) => ({
            ...photo,
            blob: {
                type: photo.blob.type || 'image/jpeg',
                base64: await blobToBase64(photo.blob)
            }
        })));
        return {
            ...exportableSurvey,
            points: await Promise.all((exportableSurvey.points || []).map(async (point) => ({
                ...point,
                photos: await exportedPhotos(point.photos),
                blocks: await Promise.all((point.blocks || []).map(async (block) => ({
                    ...block,
                    photos: await exportedPhotos(block.photos)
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
                const decodePhoto = (sourcePhoto) => {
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
                };
                const point = { ...sourcePoint, photos: [] };
                point.photos = (Array.isArray(sourcePoint.photos) ? sourcePoint.photos : []).map(decodePhoto);
                if (Array.isArray(sourcePoint.blocks)) {
                    point.blocks = sourcePoint.blocks.map((sourceBlock) => {
                        if (!sourceBlock || typeof sourceBlock !== 'object') throw new Error('Un blocco nel JSON non è valido');
                        return {
                            ...sourceBlock,
                            photos: (Array.isArray(sourceBlock.photos) ? sourceBlock.photos : []).map(decodePhoto)
                        };
                    });
                }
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
        const points = await Promise.all((survey.points || []).map(async (point) => {
            const photos = await Promise.all((point.photos || []).map(async (photo) => `
                <figure class="report-photo">
                    <img src="${escapeHtml(await photoSource(photo))}" alt="${escapeHtml(photo.name)}">
                    <figcaption>${escapeHtml(photo.name)}</figcaption>
                </figure>
            `));
            const blocks = await Promise.all((point.blocks || []).map(async (block) => {
                const typeLabel = {
                    measure: 'Dato / Misura',
                    duration: 'Durata / Orario',
                    status: block.mode === 'count' ? 'Conteggio' : 'Stato',
                    reference: 'Riferimento'
                }[block.type] || 'Blocco';
                const photos = await Promise.all((block.photos || []).map(async (photo) => {
                    const source = escapeHtml(await photoSource(photo));
                    return `
                        <figure class="report-block-photo">
                            <a href="${source}" target="_blank" rel="noopener">
                                <img src="${source}" alt="${escapeHtml(photo.name)}">
                            </a>
                            <figcaption>${escapeHtml(photo.name)}</figcaption>
                        </figure>
                    `;
                }));
                const details = [
                    block.notes ? `<p class="report-block-note"><strong>Nota:</strong> ${escapeHtml(block.notes)}</p>` : '',
                    photos.length ? `<div class="report-block-photos">${photos.join('')}</div>` : ''
                ].filter(Boolean).join('');
                return `
                    <tr><th>${escapeHtml(typeLabel)}${block.label ? ` · ${escapeHtml(block.label)}` : ''}</th><td>${escapeHtml(blockExportValue(block) || '—')}${details}</td></tr>
                `;
            }));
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
                <article class="report-point">
                    <h3>${escapeHtml(point.code || 'Elemento')}</h3>
                    <table class="report-table"><tbody>
                        <tr><th>Ora di creazione</th><td>${escapeHtml(String(point.startedAt || '—').replace('T', ' '))}</td></tr>
                        <tr><th>Coordinate UTM</th><td>${escapeHtml(coordinateText)}</td></tr>
                        ${blocks.join('')}
                        <tr><th>Note</th><td>${escapeHtml(point.note || '—')}</td></tr>
                    </tbody></table>
                    ${photos.length ? `<div class="report-photos">${photos.join('')}</div>` : ''}
                </article>
            `;
        }));
        return `
            <header class="report-header">
                <h1>${escapeHtml(survey.name || 'Sopralluogo senza nome')}</h1>
                <p>${escapeHtml(survey.date || '—')}</p>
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
.report-photos{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:10px;margin-top:10px}
.report-photo{margin:0;page-break-inside:avoid}
.report-photo img{display:block;width:100%;height:auto;max-height:260px;object-fit:contain}
.report-photo figcaption{font-size:11px;white-space:nowrap;overflow-wrap:normal;word-break:normal}
.report-block-note{white-space:pre-wrap;margin-bottom:6px}
.report-block-photos{display:flex;flex-wrap:wrap;gap:10px;margin-top:8px}
.report-block-photo{flex:0 1 260px;width:260px;max-width:100%;margin:0;page-break-inside:avoid}
.report-block-photo a{display:block;border:0;color:inherit;line-height:0;text-decoration:none}
.report-block-photo img{display:block;width:100%;height:auto;max-height:220px;object-fit:contain;border:0}
.report-block-photo figcaption{margin-top:4px;font-size:9px;white-space:nowrap;overflow-wrap:normal;word-break:normal}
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

        if (target.id === 'surveyInstructions') {
            survey.instructions = target.value;
            scheduleSave(survey);
            return;
        }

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

        if (target.dataset.blockField) {
            const point = findPoint(survey, target.dataset.pointId);
            const block = point?.blocks?.find((item) => item.id === target.dataset.blockId);
            if (!block) return;
            block[target.dataset.blockField] = target.value;
            if (target.dataset.blockField === 'status') {
                target.classList.remove('block-state-ok', 'block-state-review', 'block-state-nonconforming');
                const statusClass = blockStatusClass(target.value);
                if (statusClass) target.classList.add(statusClass);
            }
            if (target.dataset.blockField === 'notes') {
                const blockCard = target.closest('.universal-block');
                const noteButton = blockCard?.querySelector('[data-action="block-note-toggle"]');
                const noteIndicator = blockCard?.querySelector('[data-note-indicator]');
                const hasNote = target.value.trim().length > 0;
                if (noteButton) {
                    noteButton.setAttribute('aria-label', hasNote ? 'Apri o chiudi la nota del blocco' : 'Aggiungi nota al blocco');
                }
                if (noteIndicator) noteIndicator.classList.toggle('hidden', !hasNote);
            }
            if (block.type === 'duration' && ['start', 'end'].includes(target.dataset.blockField)) {
                const duration = calculatedDuration(block.start, block.end);
                if (duration) block.duration = duration;
                const durationInput = document.querySelector(
                    `[data-point-id="${CSS.escape(point.id)}"][data-block-id="${CSS.escape(block.id)}"][data-block-field="duration"]`
                );
                if (durationInput) durationInput.value = block.duration;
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
            const entry = findSurveyPhoto(survey, target.dataset.photoName);
            const photo = entry?.photo;
            if (!entry) return;
            const filename = sanitizePhotoFilename(target.value);
            const duplicate = surveyPhotoEntries(survey).some(({ photo: other }) =>
                other.id !== photo.id && String(other.name || '').toLowerCase() === filename.toLowerCase()
            );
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
        } else if (action === 'block-add') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            const picker = document.querySelector(`[data-block-type-picker="${CSS.escape(pointId)}"]`);
            if (!survey || !point || !picker) return;
            const block = makeBlock(picker.value);
            point.blocks = point.blocks || [];
            point.blocks.push(block);
            renderPoints();
            scheduleSave(survey);
            document.querySelector(`[data-point-id="${CSS.escape(pointId)}"][data-block-id="${CSS.escape(block.id)}"][data-block-field="label"]`)?.focus();
        } else if (action === 'block-delete') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            if (!survey || !point) return;
            point.blocks = (point.blocks || []).filter((block) => block.id !== button.dataset.blockId);
            renderPoints();
            scheduleSave(survey);
        } else if (action === 'block-note-toggle') {
            const noteEditor = button.closest('.universal-block')?.querySelector('.block-note-editor');
            if (!noteEditor) return;
            noteEditor.open = !noteEditor.open;
            button.setAttribute('aria-expanded', String(noteEditor.open));
            if (noteEditor.open) noteEditor.querySelector('textarea')?.focus();
        } else if (action === 'block-photo-open') {
            button.closest('.universal-block')?.querySelector('[data-block-photo-input]')?.click();
        } else if (action === 'block-count-step') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            const block = point?.blocks?.find((item) => item.id === button.dataset.blockId);
            if (!survey || !block || block.type !== 'status' || block.mode !== 'count') return;
            block.count = Math.max(0, (Number(block.count) || 0) + Number(button.dataset.delta));
            const output = document.querySelector(`[data-block-count="${CSS.escape(block.id)}"]`);
            if (output) output.textContent = block.count;
            scheduleSave(survey);
        } else if (action === 'block-mode-toggle') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            const block = point?.blocks?.find((item) => item.id === button.dataset.blockId);
            if (!survey || !block || block.type !== 'status') return;
            block.mode = block.mode === 'count' ? 'status' : 'count';
            block.count = 0;
            block.status = '';
            renderPoints();
            scheduleSave(survey);
        } else if (action === 'mark-block-end') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            const block = point?.blocks?.find((item) => item.id === button.dataset.blockId);
            if (!survey || !block || block.type !== 'duration') return;
            block.end = localDateTime();
            const duration = calculatedDuration(block.start, block.end);
            if (duration) block.duration = duration;
            const endInput = document.querySelector(
                `[data-point-id="${CSS.escape(pointId)}"][data-block-id="${CSS.escape(block.id)}"][data-block-field="end"]`
            );
            const durationInput = document.querySelector(
                `[data-point-id="${CSS.escape(pointId)}"][data-block-id="${CSS.escape(block.id)}"][data-block-field="duration"]`
            );
            if (endInput) endInput.value = block.end;
            if (durationInput) durationInput.value = block.duration;
            scheduleSave(survey);
            showToast('Ora di fine registrata');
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
            const entry = survey && findSurveyPhoto(survey, button.dataset.photoId);
            if (!entry) return;
            entry.photos.splice(entry.photos.indexOf(entry.photo), 1);
            await saveSurvey(survey);
            renderPoints();
        } else if (action === 'download-photo') {
            const survey = getCurrentSurvey();
            const photo = survey && findSurveyPhoto(survey, button.dataset.photoId)?.photo;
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
        $('newSurveyModal').classList.remove('hidden');
        $('newSurveyName').focus();
    });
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
            const photoCount = surveyPhotoEntries(survey).length;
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
            if (survey && await confirmAction(`Vuoi scaricare i dati e le foto di "${survey.name}" in formato JSON? File di riferimento e istruzioni operative sono esclusi.`)) {
                await exportSurveyJson();
            }
        } catch (error) {
            reportError('Esportazione JSON non riuscita', error);
        }
    });
    $('btnBackupJson').addEventListener('click', async () => {
        try {
            await flushPendingSaves();
            if (await confirmAction(`Vuoi scaricare un backup JSON dei dati e delle foto dei ${surveys.length} sopralluoghi? File di riferimento e istruzioni operative sono esclusi.`)) {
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
        if (event.target.matches('[data-block-photo-input]')) {
            const pointId = event.target.dataset.blockPhotoInput;
            const blockId = event.target.dataset.blockId;
            const files = Array.from(event.target.files || []);
            event.target.value = '';
            addPhotos(pointId, files, blockId)
                .catch((error) => reportError('Aggiunta foto al blocco non riuscita', error));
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
