(() => {
    'use strict';

    const DB_NAME = 'fieldnote_hse_app_db';
    const DB_VERSION = 1;
    const SURVEY_STORE = 'surveys';
    const META_STORE = 'meta';
    const LEGACY_STORAGE_KEY = 'fieldnote_hse_surveys_v1';
    const MIGRATION_KEY = 'legacy-surveys-migrated-v1';
    const EASTER_EGG_MESSAGES = [
        "Tranquillo, è solo un lieve sforamento statistico.",
        "Il cliente: 'È così da vent'anni e non è mai successo niente'.",
        "Se non c'è nel DVR, non esiste.",
        "L'antenna GNSS ha deciso che oggi sei in Guinea-Bissau.",
        "Sei sicuro che il fonometro abbia registrato davvero?"
    ];
    const $ = (id) => document.getElementById(id);

    let db;
    let surveys = [];
    let currentSurveyId = null;
    let activeFilter = 'all';
    let easterEggDeck = [];
    let lastEasterEggMessage = null;
    let versionTapCount = 0;
    let lastVersionTapAt = 0;
    const saveTimers = new Map();
    const photoUrls = new Map();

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
            .slice(0, 48) || 'Punto';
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

    function deleteSurveyRecord(id) {
        return new Promise((resolve, reject) => {
            const transaction = db.transaction(SURVEY_STORE, 'readwrite');
            transaction.objectStore(SURVEY_STORE).delete(id);
            transaction.oncomplete = () => resolve();
            transaction.onerror = () => reject(transaction.error || new Error('Eliminazione non riuscita'));
            transaction.onabort = () => reject(transaction.error || new Error('Eliminazione interrotta'));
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

    function makePoint(code, startedAt = localDateTime()) {
        const sequenceMatch = /^P(\d+)$/i.exec(code);
        return {
            id: newId('point'),
            code,
            sequence: sequenceMatch ? Number(sequenceMatch[1]) : null,
            startedAt,
            endedAt: '',
            lat: '',
            lon: '',
            note: '',
            photos: [],
            extrasEnabled: false,
            counter: { label: 'Contatore', count: 0 },
            measure: { value: '', unit: '' }
        };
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
                firstPoint.counter = { label: 'Passaggi', count: trafficCount };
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
        $('btnExportCsv').classList.toggle('hidden', !showSurvey);
        $('btnDeleteSurvey').classList.toggle('hidden', !showSurvey);
    }

    function renderSurveyList() {
        const list = $('surveyList');
        const filtered = surveys
            .filter((survey) => activeFilter === 'all' || survey.category === activeFilter)
            .sort((first, second) => second.updatedAt - first.updatedAt);
        $('emptyState').classList.toggle('hidden', filtered.length > 0);
        list.innerHTML = filtered.map((survey) => `
            <article class="survey-card">
                <button type="button" class="survey-open" data-action="open-survey" data-survey-id="${escapeHtml(survey.id)}">
                    <span class="category-pill ${survey.category === 'sicurezza' ? 'category-safety' : 'category-environment'}">${survey.category === 'sicurezza' ? 'Sicurezza' : 'Ambiente'}</span>
                    <span class="survey-card-title">${escapeHtml(survey.name || 'Sopralluogo senza nome')}</span>
                    <span class="survey-card-meta">${escapeHtml(survey.date || '')} · ${(survey.points || []).length} ${(survey.points || []).length === 1 ? 'punto' : 'punti'}</span>
                    ${survey.notes ? `<span class="survey-card-notes">${escapeHtml(survey.notes)}</span>` : ''}
                </button>
                <button type="button" class="icon-button danger" data-action="delete-survey" data-survey-id="${escapeHtml(survey.id)}" aria-label="Elimina sopralluogo">Elimina</button>
            </article>
        `).join('');

        document.querySelectorAll('[data-filter]').forEach((button) => {
            button.classList.toggle('filter-active', button.dataset.filter === activeFilter);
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
        setView(true);
        renderPoints();
        window.scrollTo({ top: 0, behavior: 'instant' });
    }

    function renderHome() {
        currentSurveyId = null;
        $('headerSubtitle').textContent = 'Sopralluoghi sul campo · Offline';
        setView(false);
        renderSurveyList();
        window.scrollTo({ top: 0, behavior: 'instant' });
    }

    function photoObjectUrl(photo) {
        if (!photoUrls.has(photo.id)) photoUrls.set(photo.id, URL.createObjectURL(photo.blob));
        return photoUrls.get(photo.id);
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

        return `
            <article class="point-card" data-point-card="${pointId}">
                <div class="point-heading">
                    <div>
                        <label class="field-label" for="point-code-${pointId}">Codice punto</label>
                        <input id="point-code-${pointId}" class="form-control point-code" type="text" value="${escapeHtml(point.code)}" data-point-id="${pointId}" data-point-field="code" maxlength="40">
                    </div>
                    <button type="button" class="button-danger" data-action="delete-point" data-point-id="${pointId}">Elimina punto</button>
                </div>

                <div class="field-grid">
                    <label class="field-label">Data/ora inizio
                        <input class="form-control" type="datetime-local" value="${escapeHtml(point.startedAt)}" data-point-id="${pointId}" data-point-field="startedAt">
                    </label>
                    <label class="field-label">Ora fine
                        <span class="field-inline">
                            <input class="form-control" type="datetime-local" value="${escapeHtml(point.endedAt)}" data-point-id="${pointId}" data-point-field="endedAt">
                            <button type="button" class="button-secondary" data-action="mark-end" data-point-id="${pointId}">Segna fine</button>
                        </span>
                    </label>
                    <label class="field-label">Latitudine
                        <input class="form-control" type="text" inputmode="decimal" placeholder="Es. 41.9028" value="${escapeHtml(point.lat)}" data-point-id="${pointId}" data-point-field="lat">
                    </label>
                    <label class="field-label">Longitudine
                        <input class="form-control" type="text" inputmode="decimal" placeholder="Es. 12.4964" value="${escapeHtml(point.lon)}" data-point-id="${pointId}" data-point-field="lon">
                    </label>
                </div>
                <button type="button" class="button-secondary gps-button" data-action="get-gps" data-point-id="${pointId}">Acquisisci coordinate GPS</button>

                <label class="field-label">Note libere
                    <textarea class="form-control" rows="3" data-point-id="${pointId}" data-point-field="note" placeholder="Osservazioni del punto...">${escapeHtml(point.note)}</textarea>
                </label>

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

                <label class="extra-toggle">
                    <input type="checkbox" data-point-id="${pointId}" data-point-field="extrasEnabled" ${point.extrasEnabled ? 'checked' : ''}>
                    <span><strong>Strumenti extra (opzionali)</strong><small>Attivali solo quando servono per questo punto.</small></span>
                </label>
                <section class="extra-tools ${point.extrasEnabled ? '' : 'hidden'}" data-extra-panel="${pointId}">
                    <div class="extra-tool">
                        <label class="field-label">Contatore rapido
                            <input class="form-control" type="text" value="${escapeHtml(point.counter?.label || '')}" data-point-id="${pointId}" data-point-field="counterLabel" placeholder="Es. Auto">
                        </label>
                        <div class="counter-controls">
                            <button type="button" class="button-secondary" data-action="counter-down" data-point-id="${pointId}" aria-label="Diminuisci contatore">−1</button>
                            <output class="counter-value" data-counter-value="${pointId}">${Number(point.counter?.count) || 0}</output>
                            <button type="button" class="button-primary" data-action="counter-up" data-point-id="${pointId}">+1</button>
                            <button type="button" class="button-secondary" data-action="counter-reset" data-point-id="${pointId}">Reset</button>
                        </div>
                    </div>
                    <div class="extra-tool">
                        <label class="field-label">Valore rapido
                            <input class="form-control" type="text" value="${escapeHtml(point.measure?.value || '')}" data-point-id="${pointId}" data-point-field="measureValue" placeholder="Es. 85">
                        </label>
                        <label class="field-label">Unità
                            <input class="form-control" type="text" value="${escapeHtml(point.measure?.unit || '')}" data-point-id="${pointId}" data-point-field="measureUnit" placeholder="Es. dB(A), m/s², V/m">
                        </label>
                    </div>
                </section>
            </article>
        `;
    }

    function findPoint(survey, pointId) {
        return (survey?.points || []).find((point) => point.id === pointId);
    }

    function updatePointField(point, field, value) {
        if (field === 'counterLabel') {
            point.counter = point.counter || { label: '', count: 0 };
            point.counter.label = value;
        } else if (field === 'measureValue') {
            point.measure = point.measure || { value: '', unit: '' };
            point.measure.value = value;
        } else if (field === 'measureUnit') {
            point.measure = point.measure || { value: '', unit: '' };
            point.measure.unit = value;
        } else if (field === 'extrasEnabled') {
            point.extrasEnabled = Boolean(value);
            const panel = document.querySelector(`[data-extra-panel="${CSS.escape(point.id)}"]`);
            if (panel) panel.classList.toggle('hidden', !point.extrasEnabled);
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

        const survey = {
            id: newId('survey'),
            name,
            category: $('newSurveyCategory').value,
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
        openSurvey(survey.id);
        showToast('Sopralluogo creato');
    }

    function addPoint() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        survey.points = survey.points || [];
        survey.points.push(makePoint(nextPointCode(survey.points)));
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

    function requestCoordinates(pointId) {
        const survey = getCurrentSurvey();
        const point = findPoint(survey, pointId);
        if (!point) return Promise.reject(new Error('Punto non trovato'));
        if (!navigator.geolocation) return Promise.reject(new Error('GPS non disponibile in questo browser'));

        showToast('Acquisizione GPS in corso...');
        return new Promise((resolve, reject) => {
            navigator.geolocation.getCurrentPosition((position) => {
                point.lat = position.coords.latitude.toFixed(6);
                point.lon = position.coords.longitude.toFixed(6);
                const latitude = pointDate(point, 'lat');
                const longitude = pointDate(point, 'lon');
                if (latitude) latitude.value = point.lat;
                if (longitude) longitude.value = point.lon;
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
            showToast(`${added} ${added === 1 ? 'foto aggiunta' : 'foto aggiunte'} al punto`);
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
        const headers = ['Punto', 'Data', 'Ora_Inizio', 'Ora_Fine', 'Lat', 'Lon', 'Note', 'Contatore', 'Valore_Unita', 'File_Foto'];
        const rows = (survey.points || []).map((point) => {
            const start = (point.startedAt || '').split('T');
            const end = (point.endedAt || '').split('T');
            const counter = point.extrasEnabled && point.counter?.label
                ? `${point.counter.label}: ${Number(point.counter.count) || 0}`
                : '';
            const valueUnit = point.extrasEnabled
                ? [point.measure?.value, point.measure?.unit].filter(Boolean).join(' ')
                : '';
            return [
                point.code,
                start[0] || survey.date || '',
                start[1] || '',
                end[1] || '',
                point.lat,
                point.lon,
                point.note,
                counter,
                valueUnit,
                (point.photos || []).map((photo) => photo.name).join(' | ')
            ].map(csvCell).join(';');
        });
        return `\uFEFF${headers.map(csvCell).join(';')}\r\n${rows.join('\r\n')}`;
    }

    function exportSurveyCsv() {
        const survey = getCurrentSurvey();
        if (!survey) return;
        downloadBlob(
            new Blob([buildSurveyCsv(survey)], { type: 'text/csv;charset=utf-8' }),
            `Sopralluogo_${sanitizeSegment(survey.name)}.csv`
        );
        showToast('CSV del sopralluogo scaricato');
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
                $('headerSubtitle').textContent = target.value === 'sicurezza'
                    ? 'Sopralluogo · Sicurezza'
                    : 'Sopralluogo · Ambiente';
            }
            scheduleSave(survey);
            return;
        }

        if (target.dataset.pointField) {
            const point = findPoint(survey, target.dataset.pointId);
            if (!point) return;
            const field = target.dataset.pointField;
            updatePointField(point, field, target.type === 'checkbox' ? target.checked : target.value);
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
            photo.name = sanitizePhotoFilename(target.value);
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
        } else if (action === 'get-gps') {
            await requestCoordinates(pointId);
        } else if (action === 'counter-up' || action === 'counter-down' || action === 'counter-reset') {
            const point = findPoint(getCurrentSurvey(), pointId);
            if (!point) return;
            point.counter = point.counter || { label: 'Contatore', count: 0 };
            if (action === 'counter-up') point.counter.count = (Number(point.counter.count) || 0) + 1;
            if (action === 'counter-down') point.counter.count = Math.max(0, (Number(point.counter.count) || 0) - 1);
            if (action === 'counter-reset') point.counter.count = 0;
            const output = document.querySelector(`[data-counter-value="${CSS.escape(pointId)}"]`);
            if (output) output.textContent = point.counter.count;
            scheduleSave(getCurrentSurvey());
        } else if (action === 'delete-point') {
            const survey = getCurrentSurvey();
            const point = findPoint(survey, pointId);
            if (!point || !window.confirm(`Eliminare il punto "${point.code}" e le sue foto?`)) return;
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
            const point = findPoint(getCurrentSurvey(), pointId);
            const photo = point?.photos.find((item) => item.id === button.dataset.photoId);
            if (photo) downloadBlob(photo.blob, sanitizePhotoFilename(photo.name));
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
    $('btnExportCsv').addEventListener('click', () => {
        flushPendingSaves()
            .then(exportSurveyCsv)
            .catch((error) => reportError('Esportazione CSV non riuscita', error));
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
