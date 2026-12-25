

(function(){
"use strict";
/* ================================================================
   Layer 1 — DOM / UI, bound first with zero WebGL dependency:
   buttons, settings, music, photos, viewer, share/save, camera.
   Layer 2 (init3D below) only adds the 3D scene. If WebGL is
   unavailable (in-app browser, file:// limits, old GPU) Layer 1
   keeps working and a fallback panel explains the missing scene
   instead of leaving a dead page.
   ================================================================ */
var errBox = document.getElementById('errOverlay');
var lastErrToastAt = 0;
function noteSoftError(msg){
  var now = Date.now();
  if (now - lastErrToastAt < 6000) return;
  lastErrToastAt = now;
  if (typeof showToast === 'function' && toastEl) showToast(msg, 5200);
}
window.addEventListener('error', function(e){
  if (window.console && console.warn) console.warn(e.message || e);
  noteSoftError('有个小功能出了点问题，不影响继续玩。');
});
window.addEventListener('unhandledrejection', function(e){
  if (e && e.preventDefault) e.preventDefault();
  if (window.console && console.warn) console.warn(e.reason);
  noteSoftError('有个小功能没响应，不影响继续玩。');
});

/* ================= shared state ================= */
var MODE = { TREE:'tree', SCATTER:'scatter', HEART:'heart' }; window.__fxModes = MODE;
var mode = MODE.TREE;
/* entrance choreography clocks: decoClock runs on the intro timeline
   (act 2 decorations 6.0-11.25, act 3 bubbles 11.25-13.5); returning to
   the tree replays the same clock compressed. 99 = everything settled. */
var decoClock = 0, introTimeCur = 0, replayT0 = -1;
var heartScale = 0, introDone = false, lastSkipAt = 0, clock = null;
var morphCur = 0, heartCur = 0, burstCur = 0, lastBurstAt = 0;
var targetRotY = 0, targetRotX = 0, autoSpin = 0.0035, handRotY = null;
var dustDim = 1, glReady = false;
var toastTimer = null;
/* hooks filled by init3D when (and only when) the scene exists */
var hookApplyTheme = null, hookApplySettings = null, hookSyncPhotos = null;
var hookSkipIntro = null, hookSaveImage = null;

var modeLabel = document.getElementById('modeLabel');
var gestureLabel = document.getElementById('gestureLabel');
var toastEl = document.getElementById('toast');
var statusHandEl = document.getElementById('statusHand');
var statusHandIconEl = document.getElementById('statusHandIcon');
var guideBubbleEl = document.getElementById('guideBubble');
var guideFormEl = document.getElementById('guideForm');
var guideNextEl = document.getElementById('guideNext');
var moodTextEl = document.getElementById('moodText');
/* every settings control is wired to a live value below — no dead switches */
var SETTINGS = {
  theme:'ice', photoMax:40, decoFrac:1, brightness:1, nebula:1, glow:1, stardust:1,
  guide:true, reflection:true, fan:true, crystal:true, deco:true, photoGlow:true, music:false
};
var softGlowVal = 1;
function setHandStatus(text, icon){
  statusHandEl.textContent = text;
  if (icon) statusHandIconEl.textContent = icon;
}
var GUIDE_COPY = {};
GUIDE_COPY[MODE.TREE]    = { form:'圣诞树',   next:'继续<b>张开手掌</b>，展开星云',       mood:'把回忆，藏进一树星光。' };
GUIDE_COPY[MODE.SCATTER] = { form:'银河星系',   next:'<b>握拳</b>聚拢，回到圣诞树',         mood:'让美好，慢慢聚拢' };
GUIDE_COPY[MODE.HEART]   = { form:'爱心',     next:'<b>握拳</b>聚拢，回到圣诞树',         mood:'把心意，亮成一颗心。' };

function showToast(msg, ms){
  toastEl.textContent = msg;
  toastEl.classList.add('show');
  clearTimeout(toastTimer);
  toastTimer = setTimeout(function(){ toastEl.classList.remove('show'); }, ms || 4200);
}
function modeName(m){ return m===MODE.TREE ? '圣诞树' : (m===MODE.SCATTER ? '星云散开' : '爱心'); }
function setMode(m){
  window.__fxMode = m;  var prevMode = mode;
  mode = m;
  if (m === MODE.TREE && prevMode !== MODE.TREE && introDone && typeof clock !== 'undefined' && clock){
    /* compressed replay: decorations and bubbles re-land in the same
       order as the intro (bows -> bells -> gifts -> string -> bubbles),
       heart re-ignites last */
    replayT0 = clock.elapsedTime;
    heartScale = 0;
  } else if (m !== MODE.TREE && replayT0 >= 0){
    replayT0 = -1; decoClock = 99; heartScale = 1;
  }
  modeLabel.textContent = modeName(m);
  var gc = GUIDE_COPY[m];
  if (gc){
    guideFormEl.textContent = gc.form;
    guideNextEl.innerHTML = gc.next;
    moodTextEl.textContent = gc.mood;
  }
  document.getElementById('btnTree').classList.toggle('active', m===MODE.TREE);
  document.getElementById('btnScatter').classList.toggle('active', m===MODE.SCATTER);
  document.getElementById('btnHeart').classList.toggle('active', m===MODE.HEART);
}


/* ================= photos: blank-template data model =================
   Default state is an empty template: no preset photos. A forwarded
   file carries its sender's photos in #embeddedState; the receiver
   can delete/replace them and forward again (cap stays 40). */
var canvas = document.getElementById('scene');
var bubbleLayer = document.getElementById('bubbleLayer');
var photoInput = document.getElementById('photoInput');
var photoListEl = document.getElementById('photoList');
var photos = [];
var viewerIndex = 0, viewerOpen = false;

/* ================= local persistence =================
   Photos survive a refresh: the current list (compressed dataURLs,
   in display order) is mirrored into IndexedDB on every upload,
   delete, reorder and clear-to-empty. IndexedDB, not localStorage —
   40 compressed photos overflow localStorage's ~5MB. The theme is
   tiny, so it rides localStorage instead. Every storage failure
   (private mode, quota, blocked DB) degrades to session-only with
   one light toast; nothing here may throw into the page.
   The record also carries the fingerprint of the embedded photo set
   that was already imported from a forwarded file, so a refresh of
   that file restores the visitor's edited list from IndexedDB
   instead of resurrecting the sender's originals. */
var THEME_STORAGE_KEY = 'star-track-tree:theme';
var PHOTO_DB_NAME = 'star-track-tree';
var PHOTO_DB_STORE = 'state';
var PHOTO_DB_KEY = 'photos';
var photoDbPromise = null;
var persistInFlight = false, persistQueued = false;
var storageWarned = false;
var importedEmbeddedKey = null;
function warnStorageOnce(){
  if (storageWarned) return;
  storageWarned = true;
  showToast('这个浏览器没法把照片存下来，刷新后需要重新放入；这次先挂着，照常玩。', 5600);
}
function readStoredTheme(){
  try {
    var t = window.localStorage.getItem(THEME_STORAGE_KEY);
    return (t === 'pink' || t === 'classic' || t === 'silver') ? t : null;
  } catch(e){ return null; }
}
function saveStoredTheme(name){
  try { window.localStorage.setItem(THEME_STORAGE_KEY, name); } catch(e){}
}
function embeddedFingerprint(list){
  var h1 = 5381, h2 = 52711;
  for (var i = 0; i < list.length; i++){
    var s = list[i];
    for (var j = 0; j < s.length; j++){
      var c = s.charCodeAt(j);
      h1 = ((h1 << 5) + h1 + c) | 0;
      h2 = ((h2 << 5) - h2 + c) | 0;
    }
    h1 = ((h1 << 5) + h1 + 10) | 0;
    h2 = ((h2 << 5) - h2 + 10) | 0;
  }
  return list.length + ':' + (h1 >>> 0).toString(36) + ':' + (h2 >>> 0).toString(36);
}
function openPhotoDb(){
  if (photoDbPromise) return photoDbPromise;
  photoDbPromise = new Promise(function(resolve, reject){
    var idb = null;
    try { idb = window.indexedDB; } catch(e){ reject(e); return; }
    if (!idb){ reject(new Error('IndexedDB unavailable')); return; }
    var req;
    try { req = idb.open(PHOTO_DB_NAME, 1); } catch(e){ reject(e); return; }
    req.onupgradeneeded = function(){
      var db = req.result;
      if (!db.objectStoreNames.contains(PHOTO_DB_STORE))
        db.createObjectStore(PHOTO_DB_STORE);
    };
    req.onsuccess = function(){ resolve(req.result); };
    req.onerror = function(){ reject(req.error || new Error('IndexedDB open failed')); };
    req.onblocked = function(){ reject(new Error('IndexedDB blocked')); };
  });
  return photoDbPromise;
}
function idbGetState(){
  return openPhotoDb().then(function(db){
    return new Promise(function(resolve, reject){
      var req = db.transaction(PHOTO_DB_STORE, 'readonly')
                  .objectStore(PHOTO_DB_STORE).get(PHOTO_DB_KEY);
      req.onsuccess = function(){ resolve(req.result || null); };
      req.onerror = function(){ reject(req.error || new Error('IndexedDB read failed')); };
    });
  });
}
function idbPutState(record){
  return openPhotoDb().then(function(db){
    return new Promise(function(resolve, reject){
      var tx = db.transaction(PHOTO_DB_STORE, 'readwrite');
      tx.objectStore(PHOTO_DB_STORE).put(record, PHOTO_DB_KEY);
      tx.oncomplete = function(){ resolve(); };
      tx.onerror = function(){ reject(tx.error || new Error('IndexedDB write failed')); };
      tx.onabort = function(){ reject(tx.error || new Error('IndexedDB write aborted')); };
    });
  });
}
/* mirror the live list into IndexedDB; writes coalesce so a batch
   upload lands as one final write of the complete ordered list */
function persistPhotos(){
  if (persistInFlight){ persistQueued = true; return; }
  persistInFlight = true;
  var record = {
    photos: photos.map(function(rec){ return rec.src; }),
    embeddedKey: importedEmbeddedKey,
    savedAt: Date.now()
  };
  idbPutState(record).then(function(){
    persistInFlight = false;
    if (persistQueued){ persistQueued = false; persistPhotos(); }
  }, function(){
    persistInFlight = false;
    persistQueued = false;
    photoDbPromise = null; /* let the next change retry the open */
    warnStorageOnce();
  });
}

var BUBBLE_TIERS = [22, 35, 50];
var PHOTO_SLOTS = 40;
function slotRand(i, salt){
  var x = Math.sin(i * 127.1 + salt * 311.7) * 43758.5453;
  return x - Math.floor(x);
}
function slotStrat(i){
  var n = i + 1, f = 0.5, v = 0;
  while (n > 0){ if (n & 1) v += f; n >>= 1; f /= 2; }
  return v;
}
function nextPhotoSlot(){
  var used = {};
  photos.forEach(function(rec){ used[rec.slot] = 1; });
  for (var i=0; i<PHOTO_SLOTS; i++) if (!used[i]) return i;
  return photos.length % PHOTO_SLOTS;
}
function effectivePhotoCount(){ return Math.min(photos.length, SETTINGS.photoMax); }
function updateEmptyState(){
  var empty = photos.length === 0;
  document.body.classList.toggle('empty-photos', empty);
  var hint = document.getElementById('emptyHint');
  if (hint) hint.style.display = empty ? '' : 'none';
  var bp = document.getElementById('btnPhotos');
  if (bp) bp.classList.toggle('primary', empty);
  var bs = document.getElementById('btnShare');
  if (bs) bs.classList.toggle('primary', !empty);
}
function syncBubbleVisibility(){
  if (!document.body.classList.contains('no-gl')) return;
  photos.forEach(function(rec, idx){
    rec.el.style.display = idx < SETTINGS.photoMax ? '' : 'none';
    rec.el.style.transform = 'none';
    rec.el.style.width = ''; rec.el.style.height = '';
    rec.el.style.opacity = '1'; rec.el.style.pointerEvents = 'auto';
  });
}
function addPhoto(src, opts){
  var el = document.createElement('button');
  el.type = 'button';
  el.className = 'photo-bubble';
  el.setAttribute('aria-label', '放大这张照片');
  var ring = document.createElement('span');
  ring.className = 'ring';
  var img = document.createElement('img');
  img.alt = '';
  img.draggable = false;
  img.src = src;
  ring.appendChild(img);
  el.appendChild(ring);
  var tier = Math.random() < 0.38 ? 0 : (Math.random() < 0.72 ? 1 : 2);
  var rec = {
    src: src, el: el, slot: nextPhotoSlot(),
    tree: null, scat: null, scatR: 0, heart: null, cur: null,
    size: BUBBLE_TIERS[tier] + Math.random()*5,
    depthScale: 0.80 + tier * 0.12 + Math.random()*0.08,
    phase: Math.random()*Math.PI*2
  };
  el.addEventListener('click', function(){
    var idx = photos.indexOf(rec);
    if (idx >= 0 && idx < effectivePhotoCount()) openViewer(idx);
  });
  photos.push(rec);
  bubbleLayer.appendChild(el);
  if (hookSyncPhotos){ try { hookSyncPhotos(); } catch(e){} }
  renderPhotoList();
  updateEmptyState();
  syncBubbleVisibility();
  /* uploads persist immediately; boot restore / embedded import pass
     {persist:false} and write once, after the full list is decided */
  if (!opts || opts.persist !== false) persistPhotos();
  return rec;
}

/* uploads are compressed up front (long edge <= 1024, JPEG 0.82):
   light in memory, and already the right size to embed when the
   file is forwarded */
function loadImageEl(src){
  return new Promise(function(resolve, reject){
    var img = new Image();
    img.onload = function(){ resolve(img); };
    img.onerror = function(){ reject(new Error('image load failed')); };
    img.src = src;
  });
}
function compressImageSource(src, maxEdge, quality){
  return loadImageEl(src).then(function(img){
    var w = img.naturalWidth || img.width, h = img.naturalHeight || img.height;
    if (!w || !h) throw new Error('empty image');
    var scale = Math.min(1, maxEdge / Math.max(w, h));
    var cw = Math.max(1, Math.round(w * scale)), ch = Math.max(1, Math.round(h * scale));
    var c = document.createElement('canvas'); c.width = cw; c.height = ch;
    var x = c.getContext('2d');
    x.fillStyle = '#ffffff'; x.fillRect(0, 0, cw, ch);
    x.drawImage(img, 0, 0, cw, ch);
    return c.toDataURL('image/jpeg', quality);
  });
}
function fileToDataUrl(file){
  return new Promise(function(resolve, reject){
    var url = URL.createObjectURL(file);
    compressImageSource(url, 1024, 0.82).then(
      function(d){ URL.revokeObjectURL(url); resolve(d); },
      function(e){ URL.revokeObjectURL(url); reject(e); });
  });
}
document.getElementById('btnPhotos').addEventListener('click', function(){
  try { photoInput.click(); }
  catch(e){ showToast('这个浏览器打不开相册，请换 Chrome / Safari 再试。', 5200); }
});
photoInput.addEventListener('change', function(){
  var files = Array.prototype.slice.call(photoInput.files || []);
  photoInput.value = '';
  if (!files.length) return;
  var room = Math.max(0, SETTINGS.photoMax - photos.length);
  var take = files.slice(0, room);
  if (!take.length){
    showToast('照片已经挂满 ' + SETTINGS.photoMax + ' 张了。可以在设置里调高上限，或删掉旧照片再加。', 5600);
    return;
  }
  showToast('正在把照片挂上树…', 30000);
  var added = 0, failed = 0, chain = Promise.resolve();
  take.forEach(function(f){
    chain = chain.then(function(){
      return fileToDataUrl(f).then(
        function(d){ addPhoto(d); added++; },
        function(){ failed++; });
    });
  });
  chain.then(function(){
    var msg;
    if (files.length > take.length)
      msg = '照片球上限是 ' + SETTINGS.photoMax + ' 张，这次挂上 ' + added + ' 张。可以在设置里调高上限，或删掉旧照片再加。';
    else
      msg = '已把 ' + added + ' 张照片挂上树，现在一共 ' + photos.length + ' 张。点任意一张泡泡可以放大看。';
    if (failed) msg += ' 有 ' + failed + ' 张没读出来（格式可能不支持），换一张试试。';
    showToast(msg, 5600);
  }).catch(function(){ showToast('照片没挂上，换一张再试试。', 5200); });
});

function renderPhotoList(){
  photoListEl.innerHTML = '';
  if (!photos.length){
    var empty = document.createElement('div');
    empty.className = 'empty';
    empty.textContent = '还没有照片。点「放入我的照片」把回忆挂上树。';
    photoListEl.appendChild(empty);
    return;
  }
  photos.forEach(function(rec, idx){
    var row = document.createElement('div');
    row.className = 'pl-row';
    var img = document.createElement('img');
    img.src = rec.src; img.alt = '';
    var name = document.createElement('span');
    name.className = 'pl-name';
    name.textContent = '照片 ' + (idx + 1) + (idx >= SETTINGS.photoMax ? '（超出上限）' : '');
    row.appendChild(img); row.appendChild(name);
    [['up','↑','上移'],['down','↓','下移'],['del','删除','删除这张照片']].forEach(function(cfg){
      var b = document.createElement('button');
      b.type = 'button';
      b.textContent = cfg[1];
      b.setAttribute('aria-label', cfg[2]);
      b.disabled = (cfg[0] === 'up' && idx === 0) || (cfg[0] === 'down' && idx === photos.length - 1);
      b.addEventListener('click', function(){ photoListAction(cfg[0], idx); });
      row.appendChild(b);
    });
    photoListEl.appendChild(row);
  });
}
function photoListAction(action, idx){
  if (action === 'del'){
    var rec = photos[idx];
    if (rec && rec.el.parentNode) rec.el.parentNode.removeChild(rec.el);
    photos.splice(idx, 1);
    if (viewerIndex >= photos.length) viewerIndex = Math.max(0, photos.length - 1);
    if (viewerOpen && photos.length) openViewer(viewerIndex);
    if (viewerOpen && !photos.length) closeViewer();
    showToast('已删除这张照片，现在一共 ' + photos.length + ' 张。', 3200);
    updateEmptyState(); syncBubbleVisibility();
  } else {
    var j = action === 'up' ? idx - 1 : idx + 1;
    if (j < 0 || j >= photos.length) return;
    var tmp = photos[idx]; photos[idx] = photos[j]; photos[j] = tmp;
  }
  renderPhotoList();
  /* delete (including clearing the last photo) and reorder both
     mirror the new list + order into IndexedDB */
  persistPhotos();
}
var pvEl = document.getElementById('photoViewer');
var pvImg = document.getElementById('pvImg');
var pvCount = document.getElementById('pvCount');
function openViewer(i){
  var n = effectivePhotoCount();
  if (!n) return;
  viewerIndex = ((i % n) + n) % n;
  viewerOpen = true;
  pvImg.src = photos[viewerIndex].src;
  pvCount.textContent = (viewerIndex + 1) + ' / ' + n;
  pvEl.classList.add('open');
}
function closeViewer(){ viewerOpen = false; pvEl.classList.remove('open'); }
function stepViewer(d){ if (viewerOpen) openViewer(viewerIndex + d); }
document.getElementById('pvPrev').addEventListener('click', function(e){ e.stopPropagation(); stepViewer(-1); });
document.getElementById('pvNext').addEventListener('click', function(e){ e.stopPropagation(); stepViewer(1); });
pvEl.addEventListener('click', function(e){ if (e.target === pvEl) closeViewer(); });
window.addEventListener('keydown', function(e){
  if (!viewerOpen) return;
  if (e.key === 'Escape') closeViewer();
  else if (e.key === 'ArrowLeft') stepViewer(-1);
  else if (e.key === 'ArrowRight') stepViewer(1);
});
/* pinch is the photo gesture: pinch once to bring a photo up,
   pinch again (or tap the empty backdrop) to put it back */
function togglePhotoByPinch(){
  if (viewerOpen) closeViewer();
  else if (effectivePhotoCount()) openViewer(viewerIndex);
}

/* ================= theme / settings: DOM half =================
   The 3D half runs through hooks when the scene exists; without
   WebGL the panel still opens and every control still responds. */
function applyTheme(name){
  if (name !== 'pink' && name !== 'classic' && name !== 'silver' && name !== 'ice') name = 'ice';
  SETTINGS.theme = name;
  saveStoredTheme(name); /* refresh keeps the last chosen theme */
  document.body.setAttribute('data-theme', name);
  document.getElementById('themeClassic').classList.toggle('active', name === 'classic');
  document.getElementById('themePink').classList.toggle('active', name === 'pink');
  document.getElementById('themeSilver').classList.toggle('active', name === 'silver');
  if (hookApplyTheme){ try { hookApplyTheme(name); } catch(e){} }
}
function applySettings(){
  document.body.classList.toggle('guide-off', !SETTINGS.guide);
  document.body.classList.toggle('photo-glow-off', !SETTINGS.photoGlow);
  renderPhotoList();
  syncBubbleVisibility();
  if (hookApplySettings){ try { hookApplySettings(); } catch(e){} }
}
function skipIntroUI(){
  document.body.classList.add('intro-finished');
  if (introDone) return;
  if (hookSkipIntro){ try { hookSkipIntro(); return; } catch(e){} }
  introDone = true;
  lastSkipAt = Date.now();
  var sb = document.getElementById('btnSkip');
  sb.classList.remove('on'); sb.style.display = 'none';
  document.getElementById('sideText').classList.add('show');
  guideBubbleEl.classList.add('show');
}
document.getElementById('btnSkip').addEventListener('click', function(e){
  e.stopPropagation(); skipIntroUI();
});
function showGlFallback(){
  glReady = false;
  document.body.classList.add('intro-finished');
  document.body.classList.remove('boot-pending');
  document.body.classList.add('no-gl');
  var fb = document.getElementById('glFallback');
  if (fb) fb.classList.add('show');
  var sb = document.getElementById('btnSkip');
  sb.classList.remove('on'); sb.style.display = 'none';
  introDone = true;
  if (window.__fxSignalReady) window.__fxSignalReady();
  document.getElementById('sideText').classList.add('show');
  guideBubbleEl.classList.add('show');
  syncBubbleVisibility();
  /* the fallback panel itself carries the explanation; no toast on top */
}

function bindRange(id, valId, fmt, fn){
  var el = document.getElementById(id), val = document.getElementById(valId);
  el.addEventListener('input', function(){
    var v = parseFloat(el.value);
    val.textContent = fmt(v);
    fn(v);
    applySettings();
  });
}
function bindToggle(id, fn){
  var el = document.getElementById(id);
  el.addEventListener('change', function(){ fn(el.checked); applySettings(); });
}
bindRange('setPhotoMax', 'valPhotoMax', function(v){ return '' + v; }, function(v){ SETTINGS.photoMax = Math.round(v); });
bindRange('setDecoCount', 'valDecoCount', function(v){ return v + '%'; }, function(v){ SETTINGS.decoFrac = v / 100; });
bindRange('setBrightness', 'valBrightness', function(v){ return v + '%'; }, function(v){ SETTINGS.brightness = v / 100; });
bindRange('setNebula', 'valNebula', function(v){ return v + '%'; }, function(v){ SETTINGS.nebula = v / 100; });
bindRange('setGlow', 'valGlow', function(v){ return v + '%'; }, function(v){ SETTINGS.glow = v / 100; });
bindRange('setStardust', 'valStardust', function(v){ return v + '%'; }, function(v){ SETTINGS.stardust = v / 100; });
bindToggle('setGuide', function(v){ SETTINGS.guide = v; });
bindToggle('setReflection', function(v){ SETTINGS.reflection = v; });
bindToggle('setFan', function(v){ SETTINGS.fan = v; });
bindToggle('setCrystal', function(v){ SETTINGS.crystal = v; });
bindToggle('setDeco', function(v){ SETTINGS.deco = v; });
bindToggle('setPhotoGlow', function(v){ SETTINGS.photoGlow = v; });
document.getElementById('themeClassic').addEventListener('click', function(){ applyTheme('classic'); });
document.getElementById('themePink').addEventListener('click', function(){ applyTheme('pink'); });
document.getElementById('themeSilver').addEventListener('click', function(){ applyTheme('silver'); });
var settingsPanel = document.getElementById('settingsPanel');
var btnSettings = document.getElementById('btnSettings');
btnSettings.addEventListener('click', function(e){
  e.stopPropagation();
  var open = settingsPanel.classList.toggle('open');
  btnSettings.setAttribute('aria-expanded', open ? 'true' : 'false');
  btnSettings.classList.toggle('on', open);
});
settingsPanel.addEventListener('click', function(e){ e.stopPropagation(); });
document.addEventListener('click', function(){
  if (settingsPanel.classList.contains('open')){
    settingsPanel.classList.remove('open');
    btnSettings.setAttribute('aria-expanded', 'false');
    btnSettings.classList.remove('on');
  }
});

/* ---------- light bell music: WebAudio-synthesised jingle bells ----------
   No audio files. A bell voice = sine fundamental + inharmonic partials
   with fast-decaying gains. Default off; only ever starts from a tap. */
var bellCtx = null, bellMaster = null, bellTimer = null, bellIdx = 0, bellNextAt = 0;
var BELL_MELODY = [
  [64,1],[64,1],[64,2],[64,1],[64,1],[64,2],[64,1],[67,1],[60,1],[62,1],[64,3],[0,1],
  [65,1],[65,1],[65,1],[65,1],[65,1],[64,1],[64,1],[64,1],[64,1],[62,1],[62,1],[64,1],[62,2],[67,2],
  [64,1],[64,1],[64,2],[64,1],[64,1],[64,2],[64,1],[67,1],[60,1],[62,1],[64,3],[0,1],
  [65,1],[65,1],[65,1],[65,1],[65,1],[64,1],[64,1],[64,1],[67,1],[67,1],[65,1],[62,1],[60,4]
];
var BELL_BEAT = 0.4;
function bellTone(midi, when, vol){
  var freq = 440 * Math.pow(2, (midi - 69) / 12);
  [[1, 1, 1.9], [2.76, 0.32, 0.75], [5.4, 0.1, 0.32]].forEach(function(part){
    var osc = bellCtx.createOscillator();
    var gain = bellCtx.createGain();
    osc.type = 'sine';
    osc.frequency.value = freq * part[0];
    gain.gain.setValueAtTime(0, when);
    gain.gain.linearRampToValueAtTime(vol * part[1], when + 0.008);
    gain.gain.exponentialRampToValueAtTime(0.0001, when + part[2]);
    osc.connect(gain); gain.connect(bellMaster);
    osc.start(when); osc.stop(when + part[2] + 0.05);
  });
}
function bellSchedule(){
  while (bellNextAt < bellCtx.currentTime + 0.45){
    var note = BELL_MELODY[bellIdx % BELL_MELODY.length];
    if (note[0]) bellTone(note[0], bellNextAt, 0.16);
    if (bellIdx % 8 === 0) bellTone(48, bellNextAt, 0.05);
    if (bellIdx % 8 === 4) bellTone(55, bellNextAt, 0.045);
    bellNextAt += note[1] * BELL_BEAT;
    bellIdx++;
  }
}
function setMusic(on){ on = false;
  SETTINGS.music = on;
  document.getElementById('setMusic').checked = on;
  var btn = document.getElementById('btnMusic');
  btn.classList.toggle('on', on);
  btn.setAttribute('aria-pressed', on ? 'true' : 'false');
  if (on){
    if (!bellCtx){
      var AC = window.AudioContext || window.webkitAudioContext;
      if (!AC){ showToast('这个浏览器不支持合成铃音。', 4000); SETTINGS.music = false; return; }
      bellCtx = new AC();
      bellMaster = bellCtx.createGain();
      bellMaster.gain.value = 0;
      bellMaster.connect(bellCtx.destination);
    }
    var rp = bellCtx.resume(); if (rp && rp.catch) rp.catch(function(){});
    bellMaster.gain.cancelScheduledValues(bellCtx.currentTime);
    bellMaster.gain.setValueAtTime(bellMaster.gain.value, bellCtx.currentTime);
    bellMaster.gain.linearRampToValueAtTime(0.9, bellCtx.currentTime + 0.4);
    bellIdx = 0;
    bellNextAt = bellCtx.currentTime + 0.08;
    if (bellTimer) clearInterval(bellTimer);
    bellTimer = setInterval(bellSchedule, 120);
    bellSchedule();
  } else {
    if (bellTimer){ clearInterval(bellTimer); bellTimer = null; }
    if (bellCtx && bellMaster){
      bellMaster.gain.cancelScheduledValues(bellCtx.currentTime);
      bellMaster.gain.setValueAtTime(bellMaster.gain.value, bellCtx.currentTime);
      bellMaster.gain.linearRampToValueAtTime(0, bellCtx.currentTime + 0.3);
    }
  }
}
document.getElementById('setMusic').addEventListener('change', function(e){ setMusic(e.target.checked); });
document.getElementById('btnMusic').addEventListener('click', function(e){ e.stopPropagation();
  if (parent !== window){ try{ parent.document.getElementById('bgmBtn').click(); }
    catch(err){ parent.postMessage({fx:'toggleBgm'},'*'); } }
});

/* ================= buttons / drag / tap ================= */
window.__fxSetMode = setMode;
function userSetMode(m){ if (!introDone) skipIntroUI(); setMode(m); }
document.getElementById('btnTree').addEventListener('click', function(){ userSetMode(MODE.TREE); });
document.getElementById('btnScatter').addEventListener('click', function(){ userSetMode(MODE.SCATTER); });
document.getElementById('btnHeart').addEventListener('click', function(){ userSetMode(MODE.HEART); });
document.getElementById('btnFull').addEventListener('click', function(){
  var el = document.documentElement;
  try {
    if (document.fullscreenElement || document.webkitFullscreenElement) {
      var xp = document.exitFullscreen ? document.exitFullscreen()
             : (document.webkitExitFullscreen && document.webkitExitFullscreen());
      if (xp && xp.catch) xp.catch(function(){});
    } else {
      var req = el.requestFullscreen || el.webkitRequestFullscreen;
      if (!req){ showToast('当前环境不支持全屏，继续这样看也行。'); return; }
      var p = req.call(el);
      if (p && p.catch) p.catch(function(){ showToast('这个浏览器没允许全屏，继续这样看也行。'); });
    }
  } catch(e){ showToast('当前环境不支持全屏，继续这样看也行。'); }
});

var dragging=false, lastPX=0, lastPY=0;
canvas.addEventListener('pointerdown', function(e){ dragging=true; lastPX=e.clientX; lastPY=e.clientY; });
window.addEventListener('pointermove', function(e){
  if (!dragging) return;
  targetRotY += (e.clientX-lastPX)*0.008;
  targetRotX += (e.clientY-lastPY)*0.004;
  targetRotX = Math.max(-0.45, Math.min(0.45, targetRotX));
  lastPX=e.clientX; lastPY=e.clientY;
});
window.addEventListener('pointerup', function(){ dragging=false; });
var downAt=0;
canvas.addEventListener('pointerdown', function(){ downAt = Date.now(); });
canvas.addEventListener('pointerup', function(e){
  if (Date.now()-downAt > 260) return;
  if (Date.now()-lastSkipAt < 500) return;
  /* tap = the click equivalent of the pinch: open/close the photo frame */
  var nx = e.clientX/window.innerWidth - 0.5, ny = e.clientY/window.innerHeight - 0.46;
  if (nx*nx + ny*ny < 0.17) togglePhotoByPinch();
});

/* ================= camera + hands: dual engine =================
   Engine A (preferred): TensorFlow.js hand-pose-detection, loaded
   from the same-origin assets/tfjs-hand/ copy when it is reachable
   (GitHub Pages / hosted deployments). The bundled MediaPipe Hands
   WASM build loads its model and opens the camera on iOS Safari but
   its inference callback never fires there, so it cannot be the
   primary engine on phones.
   Engine B (fallback): the bundled MediaPipe Hands build below,
   used when the TFJS assets are absent (standalone exported file)
   or when the TFJS engine fails to start. Both engines feed the
   same onHandResults(), so gesture behaviour is identical. */
var camStream = null, handsObj = null, camRunning = false, camBusy = false;
var lastPinchAt = 0, pinchHeld = false;
var handsReady = false, lastResultAt = 0, watchdog = null;
var streakG = null, streakN = 0;
/* dual-engine state, surfaced in the status line for diagnosis */
var engineKind = '', engineLabel = '';
var inferCount = 0, lastInferAt = 0, camStartedAt = 0, engineBooted = false;
var inferStartedAt = 0;
var engineRestarted = false, camSession = 0, pumpGen = 0;
var tfjsDetector = null, tfjsScriptsReady = false;
var lastErrMsg = '', lastErrAt = 0;

function dist(a,b){ var dx=a.x-b.x, dy=a.y-b.y; return Math.sqrt(dx*dx+dy*dy); }
function fingerExtended(lm, tip, pip, wrist){
  return dist(lm[tip], lm[wrist]) > dist(lm[pip], lm[wrist]) * 1.18;
}
function classifyGesture(lm){
  var wrist = lm[0];
  var handScale = dist(lm[0], lm[9]) || 0.2;
  if (dist(lm[4], lm[8]) < 0.38 * handScale){
    var okExt = fingerExtended(lm,12,10,wrist) && fingerExtended(lm,16,14,wrist) && fingerExtended(lm,20,18,wrist);
    return okExt ? 'ok' : 'pinch';
  }
  var ext = [
    fingerExtended(lm, 8, 6, wrist),
    fingerExtended(lm, 12, 10, wrist),
    fingerExtended(lm, 16, 14, wrist),
    fingerExtended(lm, 20, 18, wrist)
  ];
  var n = ext.filter(Boolean).length;
  if (n >= 3) return 'open';
  if (n <= 1) return 'fist';
  return 'other';
}
function streak(g){
  if (g === streakG) streakN++; else { streakG = g; streakN = 1; }
  return streakN >= 2;
}
function engineTag(){
  return engineLabel ? (' · ' + engineLabel + ' · 已处理 ' + inferCount + ' 帧') : '';
}
function engineErrorText(e){
  if (!e) return '未知错误';
  return (e && e.message) ? String(e.message) : String(e);
}
function reportEngineError(e, where){
  if (!camRunning) return; /* stale in-flight call after stop/dispose */
  var msg = engineErrorText(e);
  if (window.console && console.warn) console.warn('[gesture]', where || '', e);
  var now = Date.now();
  if (msg === lastErrMsg && now - lastErrAt < 3000) return;
  lastErrMsg = msg; lastErrAt = now;
  setHandStatus('识别出错（' + (engineLabel || '引擎未就绪') + '）：' + msg, '⚠️');
  gestureLabel.textContent = '识别出错：' + msg;
}
function onHandResults(results){
  camBusy = false;
  lastResultAt = Date.now();
  lastInferAt = lastResultAt;
  inferCount++;
  if (!handsReady){ handsReady = true; }
  var list = results.multiHandLandmarks;
  if (!list || !list.length){
    gestureLabel.textContent = '没看到手，把手放到镜头前';
    setHandStatus('未检测到手 · 未检测到手势' + engineTag(), '✋');
    handRotY = null;
    pinchHeld = false;
    streakG = null; streakN = 0;
    return;
  }
  var lm = list[0];
  var cx = 1 - lm[9].x, cy = lm[9].y;
  targetRotY = (cx - 0.5) * 2.4;
  targetRotX = Math.max(-0.4, Math.min(0.4, (cy - 0.5) * 0.9));
  handRotY = targetRotY;

  var g = classifyGesture(lm);
  var now = Date.now();
  var stable = streak(g);
  var handWord = list.length >= 2 ? '双手' : '单手';
  var gName = g === 'open' ? '张开手掌' : (g === 'fist' ? '握拳' : (g === 'pinch' ? '捏合手指' : (g === 'ok' ? 'OK 手势' : '未检测到手势')));
  setHandStatus(handWord + ' · ' + gName + engineTag(), g === 'fist' ? '✊' : (g === 'pinch' ? '🤏' : (g === 'ok' ? '👌' : '🖐️')));
  if (g === 'ok' || g === 'pinch'){
    /* pinch and OK are the same gesture: open/close the photo frame;
       with no photos hung, neither changes the form. OK keeps its
       starlight burst as a flourish on top. */
    var gWord = g === 'ok' ? 'OK' : '捏合';
    gestureLabel.textContent = viewerOpen ? gWord + ' · 收回照片' : gWord + ' · 放大照片';
    if (g === 'ok' && stable && now - lastBurstAt > 1200){ lastBurstAt = now; burstCur = 1.7; }
    if (stable && !pinchHeld && now - lastPinchAt > 900){
      lastPinchAt = now;
      togglePhotoByPinch();
    }
    if (stable) pinchHeld = true;
  } else {
    pinchHeld = false;
    if (!stable) return;
    if (g === 'fist'){ gestureLabel.textContent = '握拳 · 聚成圣诞树'; setMode(MODE.TREE); }
    else if (g === 'open'){ gestureLabel.textContent = '张开手掌 · 散开星云'; setMode(MODE.SCATTER); }
    else gestureLabel.textContent = '手掌移动 · 旋转中';
  }
}

var btnCam = document.getElementById('btnCam');
btnCam.addEventListener('click', function(){
  if (camRunning){ stopCamera(); return; }
  startCamera();
});
/* Resolve where the MediaPipe Hands model assets load from, before
   constructing Hands: prefer the local assets/mediapipe/ copy when it
   is actually reachable (space version); otherwise fall back to the
   CDN build matching the inlined glue's VERSION (0.4.1675469240), so
   a standalone exported file — which has no assets/ beside it — can
   still load the model when online. file:// cannot fetch relative
   paths, so it goes straight to the CDN without probing. */
function resolveHandsAssetBase(){
  var cdnBase = 'https://cdn.jsdelivr.net/npm/@mediapipe/hands@0.4.1675469240/';
  if (window.location.protocol === 'file:' || typeof fetch === 'undefined'){
    return Promise.resolve(cdnBase);
  }
  var ctrl = null, timer = null;
  try { ctrl = new AbortController(); } catch(e) {}
  /* Probe URL and local base are built by concatenation, never as one
     literal path: the single-file export inliner rewrites literal
     asset paths into inline data URIs, and fetching one of those
     always succeeds, faking a reachable local copy that is not there. */
  var probe = fetch('assets/' + 'mediapipe/' + 'hands' + '_solution_packed_assets_loader.js',
                    ctrl ? { signal: ctrl.signal } : undefined)
    .then(function(r){
      var url = (r && r.url) ? String(r.url) : '';
      var ok = !!(r && r.ok && url.indexOf('data:') !== 0);
      return ok ? ('assets/' + 'mediapipe' + '/') : cdnBase;
    })
    .catch(function(){ return cdnBase; });
  var timeout = new Promise(function(resolve){
    timer = setTimeout(function(){
      if (ctrl){ try { ctrl.abort(); } catch(e){} }
      resolve(cdnBase);
    }, 3000);
  });
  return Promise.race([probe, timeout]).then(function(base){
    if (timer) clearTimeout(timer);
    return base;
  });
}
/* ================= TFJS engine (primary) =================
   Asset paths are built by concatenation for the same inliner reason
   as the MediaPipe probe above. */
var TFJS_BASE = 'assets/' + 'tfjs-hand' + '/';
function probeTfjsAssets(){
  if (window.location.protocol === 'file:' || typeof fetch === 'undefined'){
    return Promise.resolve(false);
  }
  var ctrl = null, timer = null;
  try { ctrl = new AbortController(); } catch(e) {}
  var probe = fetch(TFJS_BASE + 'hand-pose-detection.min.js',
                    ctrl ? { signal: ctrl.signal } : undefined)
    .then(function(r){
      var url = (r && r.url) ? String(r.url) : '';
      return !!(r && r.ok && url.indexOf('data:') !== 0);
    })
    .catch(function(){ return false; });
  var timeout = new Promise(function(resolve){
    timer = setTimeout(function(){
      if (ctrl){ try { ctrl.abort(); } catch(e){} }
      resolve(false);
    }, 3000);
  });
  return Promise.race([probe, timeout]).then(function(ok){
    if (timer) clearTimeout(timer);
    return ok;
  });
}
function loadScriptSeq(urls){
  var p = Promise.resolve();
  urls.forEach(function(url){
    p = p.then(function(){
      return new Promise(function(resolve, reject){
        var sc = document.createElement('script');
        sc.src = url;
        sc.onload = function(){ resolve(); };
        sc.onerror = function(){ reject(new Error('脚本加载失败 ' + url)); };
        document.head.appendChild(sc);
      });
    });
  });
  return p;
}
function startTfjsEngine(video, session){
  engineKind = 'tfjs'; engineLabel = 'TFJS';
  var gen = ++pumpGen;
  var chain = tfjsScriptsReady ? Promise.resolve()
    : loadScriptSeq([TFJS_BASE + 'tf.min.js', TFJS_BASE + 'hand-pose-detection.min.js'])
        .then(function(){ tfjsScriptsReady = true; });
  return chain.then(function(){
    if (session !== camSession || !camRunning) throw new Error('__aborted');
    if (typeof tf === 'undefined' || typeof handPoseDetection === 'undefined')
      throw new Error('TFJS 组件加载不完整');
    gestureLabel.textContent = 'TFJS 引擎初始化…';
    return tf.setBackend('webgl').then(function(ok){
      if (!ok) return tf.setBackend('cpu');
      return true;
    }).catch(function(){ return tf.setBackend('cpu'); })
    .then(function(){ return tf.ready(); });
  }).then(function(){
    if (session !== camSession || !camRunning) throw new Error('__aborted');
    gestureLabel.textContent = 'TFJS 模型加载中…';
    return handPoseDetection.createDetector(
      handPoseDetection.SupportedModels.MediaPipeHands, {
        runtime: 'tfjs', modelType: 'lite', maxHands: 2,
        detectorModelUrl: TFJS_BASE + 'detector_lite/model.json',
        landmarkModelUrl: TFJS_BASE + 'landmark_lite/model.json'
      });
  }).then(function(detector){
    if (session !== camSession || !camRunning){
      try { detector.dispose(); } catch(e) {}
      throw new Error('__aborted');
    }
    tfjsDetector = detector;
    engineBooted = true;
    lastInferAt = Date.now(); lastResultAt = lastInferAt;
    setHandStatus('摄像头已开启 · TFJS 引擎 · 等待手势', '✋');
    gestureLabel.textContent = '把手放到镜头前';
    (function pump(){
      if (!camRunning || engineKind !== 'tfjs' || gen !== pumpGen) return;
      if (!camBusy && video.readyState >= 2 && tfjsDetector){
        camBusy = true;
        inferStartedAt = Date.now();
        tfjsDetector.estimateHands(video, { flipHorizontal: false })
        .then(function(hands){
          camBusy = false;
          if (gen !== pumpGen || !camRunning) return; /* stale call from a disposed detector */
          var vw = video.videoWidth || 1, vh = video.videoHeight || 1;
          var ml = [];
          for (var i = 0; i < hands.length; i++){
            var kps = hands[i].keypoints || [], arr = [], valid = true;
            for (var j = 0; j < kps.length && j < 21; j++){
              var kp = kps[j];
              if (!kp || typeof kp.x !== 'number' || typeof kp.y !== 'number'){ valid = false; break; }
              arr.push({ x: kp.x / vw, y: kp.y / vh, z: kp.z || 0 });
            }
            if (valid && arr.length >= 21) ml.push(arr);
          }
          onHandResults({ multiHandLandmarks: ml });
        })
        .catch(function(err){ camBusy = false; if (gen === pumpGen) reportEngineError(err, 'tfjs-infer'); });
      }
      requestAnimationFrame(pump);
    })();
  });
}
/* ================= MediaPipe engine (fallback) ================= */
function startMediapipeEngine(video, session){
  engineKind = 'mediapipe'; engineLabel = 'MediaPipe';
  var gen = ++pumpGen;
  if (typeof Hands === 'undefined'){
    reportEngineError(new Error('MediaPipe 手势组件未加载'), 'mediapipe-init');
    return Promise.resolve();
  }
  gestureLabel.textContent = '识别模型加载中…';
  return resolveHandsAssetBase().then(function(handsBase){
    if (session !== camSession || !camRunning) return;
    try {
      handsObj = new Hands({ locateFile: function(f){ return handsBase + f; } });
    } catch(e) {
      reportEngineError(e, 'mediapipe-init');
      return;
    }
    handsObj.setOptions({ maxNumHands:2, modelComplexity:0, minDetectionConfidence:0.55, minTrackingConfidence:0.5 });
    handsObj.onResults(onHandResults);
    engineBooted = true;
    lastInferAt = Date.now(); lastResultAt = lastInferAt;
    setHandStatus('摄像头已开启 · MediaPipe 引擎 · 等待手势', '✋');
    (function pump(){
      if (!camRunning || engineKind !== 'mediapipe' || gen !== pumpGen) return;
      if (!camBusy && video.readyState >= 2 && handsObj){
        camBusy = true;
        inferStartedAt = Date.now();
        try {
          var sp = handsObj.send({ image: video });
          if (sp && sp.catch) sp.catch(function(err){ camBusy = false; reportEngineError(err, 'mediapipe-send'); });
        } catch(e){ camBusy = false; reportEngineError(e, 'mediapipe-send'); }
      }
      requestAnimationFrame(pump);
    })();
  });
}
function teardownEngine(){
  pumpGen++;
  engineBooted = false;
  inferStartedAt = 0;
  if (tfjsDetector){ try { tfjsDetector.dispose(); } catch(e) {} tfjsDetector = null; }
  if (handsObj){ try { handsObj.close(); } catch(e) {} handsObj = null; }
  camBusy = false;
}
function launchEngine(video, session){
  probeTfjsAssets().then(function(hasTfjs){
    if (session !== camSession || !camRunning) return;
    if (!hasTfjs){ startMediapipeEngine(video, session); return; }
    startTfjsEngine(video, session).catch(function(err){
      if (err && err.message === '__aborted') return;
      if (session !== camSession || !camRunning) return;
      reportEngineError(err, 'tfjs-init');
      showToast('TFJS 引擎没起来（' + engineErrorText(err) + '），已自动切换备用引擎。', 6000);
      teardownEngine();
      startMediapipeEngine(video, session);
    });
  });
}
function restartEngine(){
  var video = document.getElementById('camVideo');
  var kind = engineKind;
  teardownEngine();
  handsReady = false;
  lastInferAt = Date.now(); lastResultAt = lastInferAt;
  gestureLabel.textContent = '引擎重启中…';
  if (kind === 'tfjs'){
    startTfjsEngine(video, camSession).catch(function(err){
      if (err && err.message === '__aborted') return;
      if (!camRunning) return;
      reportEngineError(err, 'tfjs-restart');
      teardownEngine();
      startMediapipeEngine(video, camSession);
    });
  } else {
    startMediapipeEngine(video, camSession);
  }
}
function startWatchdog(){
  if (watchdog) clearInterval(watchdog);
  watchdog = setInterval(function(){
    if (!camRunning){ clearInterval(watchdog); watchdog = null; return; }
    var now = Date.now();
    if (!handsReady && !engineBooted){
      /* engine still loading: keep the label honest about which one.
         The deadline is generous — a first load can take a while on a
         busy or slow device; only a truly stuck load times out. */
      if (engineKind === 'tfjs') gestureLabel.textContent = 'TFJS 识别引擎加载中…';
      else if (engineKind === 'mediapipe') gestureLabel.textContent = '识别模型加载中…';
      if (now - camStartedAt > 90000){
        /* neither engine produced a single result: stop cleanly
           instead of loading forever */
        stopCamera();
        showToast('手势识别组件没加载成功，这个环境可能不支持。先用下方按钮和拖动玩，星光树都正常。', 6500);
      }
    } else {
      /* heartbeat-based: no inference callback for 5s while nothing
         is in flight, or one inference stuck in flight for 30s */
      var stale = now - lastInferAt > 5000 && !camBusy;
      var hung = camBusy && inferStartedAt && (now - inferStartedAt > 30000);
      if (stale || hung){
        if (!engineRestarted){
          engineRestarted = true;
          gestureLabel.textContent = '识别没响应，正在自动重启引擎…';
          restartEngine();
        } else if (!camBusy) {
          gestureLabel.textContent = '识别没响应（' + engineLabel + '），关掉重开试试';
          setHandStatus('识别没响应 · ' + engineLabel + ' · 已处理 ' + inferCount + ' 帧', '⚠️');
        }
      }
    }
  }, 1200);
}
function startCamera(){
  var video = document.getElementById('camVideo');
  if (!navigator.mediaDevices || !navigator.mediaDevices.getUserMedia){
    setHandStatus('摄像头不可用 · 用按钮玩', '✋');
    showToast('当前环境打不开摄像头（App 内置浏览器常会拦截）。请用手机自带浏览器打开这个页面再试；没关系，用下方按钮和拖动一样能玩。', 6500);
    return;
  }
  btnCam.textContent = '正在打开摄像头…';
  setTimeout(function(){
    if (!camRunning && btnCam.textContent === '正在打开摄像头…'){
      btnCam.textContent = '开启摄像头手势';
      showToast('摄像头一直没响应，可能被 App 内置浏览器拦截了。请用手机自带浏览器打开这个页面再试；下方按钮和拖动一样能玩。', 6500);
    }
  }, 20000);
  navigator.mediaDevices.getUserMedia({ video:{ facingMode:'user', width:{ideal:640}, height:{ideal:480} }, audio:false })
  .then(function(stream){
    camStream = stream;
    video.srcObject = stream;
    return video.play();
  })
  .then(function(){
    camSession++;
    camRunning = true;
    handsReady = false;
    engineRestarted = false;
    inferCount = 0;
    lastInferAt = Date.now(); lastResultAt = lastInferAt;
    camStartedAt = lastInferAt;
    document.getElementById('camWrap').classList.add('on');
    btnCam.textContent = '关闭摄像头';
    gestureLabel.textContent = '识别引擎加载中…';
    setHandStatus('摄像头已开启 · 等待手势', '✋');
    startWatchdog();
    launchEngine(video, camSession);
  })
  .catch(function(){
    btnCam.textContent = '开启摄像头手势';
    setHandStatus('摄像头未开启 · 等待手势', '✋');
    showToast('摄像头没打开：可能被拒绝授权，或 App 内置浏览器拦截了摄像头。请点允许，或用手机自带浏览器打开这个页面再试。下方按钮和拖动一样能玩。', 6500);
  });
}
function stopCamera(){
  camRunning = false;
  camSession++;
  if (watchdog){ clearInterval(watchdog); watchdog = null; }
  if (camStream){ camStream.getTracks().forEach(function(t){ t.stop(); }); camStream = null; }
  teardownEngine();
  engineKind = ''; engineLabel = '';
  document.getElementById('camWrap').classList.remove('on');
  btnCam.textContent = '开启摄像头手势';
  setHandStatus('摄像头未开启 · 等待手势', '✋');
  handRotY = null;
}

window.__fxAddPhoto = addPhoto;
/* ================= forward to a friend / save poster =================
   Forwarding serialises this very document (libraries inlined, so
   the copy is self-contained), scrubs transient UI state, and embeds
   the current photos (compressed, long edge <= 1024, JPEG 0.82) plus
   the chosen theme into #embeddedState. The receiver opens it, sees
   the sender's tree, and can delete/replace photos and forward on. */
function downloadBlob(blob, filename){
  var url = URL.createObjectURL(blob);
  var a = document.createElement('a');
  a.href = url; a.download = filename;
  document.body.appendChild(a);
  a.click();
  setTimeout(function(){
    if (a.parentNode) a.parentNode.removeChild(a);
    URL.revokeObjectURL(url);
  }, 4000);
}
function shareOrDownload(blob, filename, shareTitle, sharedMsg, downloadedMsg){
  var file = null;
  try { file = new File([blob], filename, { type: blob.type || 'application/octet-stream' }); } catch(e){}
  if (file && navigator.share && navigator.canShare){
    var can = false;
    try { can = navigator.canShare({ files: [file] }); } catch(e){}
    if (can){
      return navigator.share({ files: [file], title: shareTitle }).then(function(){
        showToast(sharedMsg, 5600);
      }, function(err){
        if (err && err.name === 'AbortError'){ showToast('已取消分享。', 3200); return; }
        downloadBlob(blob, filename);
        showToast('系统分享没成功，已改成下载这份文件，下载好再发给朋友。', 6500);
      });
    }
  }
  downloadBlob(blob, filename);
  showToast(downloadedMsg, 6500);
  return Promise.resolve();
}
function buildShareHtml(compressed){
  var clone = document.documentElement.cloneNode(true);
  function q(sel){ return clone.querySelector(sel); }
  var bl = q('#bubbleLayer'); if (bl) bl.innerHTML = '';
  var pl = q('#photoList'); if (pl) pl.innerHTML = '';
  var sp = q('#settingsPanel'); if (sp) sp.classList.remove('open');
  var bs = q('#btnSettings');
  if (bs){ bs.classList.remove('on'); bs.setAttribute('aria-expanded', 'false'); }
  var pv = q('#photoViewer'); if (pv) pv.classList.remove('open');
  var pvi = q('#pvImg'); if (pvi) pvi.removeAttribute('src');
  var pvc = q('#pvCount'); if (pvc) pvc.textContent = '';
  var toast = q('#toast');
  if (toast){ toast.classList.remove('show'); toast.textContent = ''; }
  var err = q('#errOverlay');
  if (err){ err.style.display = 'none'; err.textContent = ''; }
  var fb = q('#glFallback'); if (fb) fb.classList.remove('show');
  var cam = q('#camWrap'); if (cam) cam.classList.remove('on');
  var bc = q('#btnCam'); if (bc) bc.textContent = '开启摄像头手势';
  var sh = q('#statusHand'); if (sh) sh.textContent = '摄像头未开启 · 等待手势';
  var shi = q('#statusHandIcon'); if (shi) shi.textContent = '✋';
  var ml = q('#modeLabel'); if (ml) ml.textContent = '圣诞树';
  ['btnTree','btnScatter','btnHeart'].forEach(function(id){
    var b = q('#' + id); if (b) b.classList.toggle('active', id === 'btnTree');
  });
  var gf = q('#guideForm'); if (gf) gf.textContent = '圣诞树';
  var gn = q('#guideNext'); if (gn) gn.innerHTML = '继续<b>张开手掌</b>，展开星云';
  var mt = q('#moodText'); if (mt) mt.textContent = '把回忆，藏进一树星光。';
  var st = q('#sideText'); if (st) st.classList.remove('show');
  var gb = q('#guideBubble'); if (gb) gb.classList.remove('show');
  var sk = q('#btnSkip');
  if (sk){ sk.classList.add('on'); sk.removeAttribute('style'); }
  var eh = q('#emptyHint'); if (eh) eh.style.display = compressed.length ? 'none' : '';
  var bp = q('#btnPhotos'); if (bp) bp.classList.toggle('primary', !compressed.length);
  var bsh = q('#btnShare'); if (bsh) bsh.classList.toggle('primary', !!compressed.length);
  var body = clone.querySelector('body');
  body.className = compressed.length ? 'boot-pending' : 'empty-photos boot-pending';
  body.setAttribute('data-theme', SETTINGS.theme);
  var state = q('#embeddedState');
  if (state) state.textContent =
    JSON.stringify({ theme: SETTINGS.theme, photos: compressed }).replace(/</g, '\\u003c');
  return '<!doctype html>\n' + clone.outerHTML;
}
var shareBusy = false;
function generateShareFile(){
  if (shareBusy) return;
  shareBusy = true;
  showToast('正在生成你的圣诞树文件…', 30000);
  var jobs = photos.map(function(rec){
    return compressImageSource(rec.src, 1024, 0.82).catch(function(){ return rec.src; });
  });
  Promise.all(jobs).then(function(compressed){
    var html = buildShareHtml(compressed);
    var blob = new Blob([html], { type: 'text/html;charset=utf-8' });
    shareBusy = false;
    return shareOrDownload(blob, '星轨绘树.html', '星轨绘树',
      '已调起分享，把文件发给朋友，对方打开就能看到你的圣诞树。',
      '已下载你的圣诞树文件，把它发给朋友，对方打开就能看到。');
  }).catch(function(){
    shareBusy = false;
    showToast('生成文件失败了，再点一次试试；还不行就换 Chrome / Safari 打开。', 6500);
  });
}
document.getElementById('btnShare').addEventListener('click', generateShareFile);
function savePoster(){
  if (!hookSaveImage){
    showToast('当前浏览器显示不了 3D 画面，保存不了成品图。请用 Chrome / Safari 打开这个文件再试。', 6500);
    return;
  }
  showToast('正在生成成品图…', 30000);
  hookSaveImage().then(function(blob){
    return shareOrDownload(blob, '星轨绘树.png', '星轨绘树',
      '已调起分享，可以保存到相册或发给朋友。',
      '已下载成品图，可以发朋友圈了。');
  }).catch(function(){ showToast('成品图生成失败，再点一次试试。', 5200); });
}
document.getElementById('btnSave').addEventListener('click', savePoster);

/* ================================================================
   Layer 2 — 3D scene. Everything Three.js lives inside init3D;
   a failure anywhere in here is caught by boot() and can never
   take the DOM layer down with it.
   ================================================================ */
function init3D(){
if (typeof THREE === "undefined") throw new Error("Three.js unavailable");
/* ================= three setup ================= */
var canvas = document.getElementById('scene');
var COARSE = (window.matchMedia && window.matchMedia('(pointer: coarse)').matches) || window.innerWidth < 820;
var Q = COARSE ? 0.62 : 1;
if ((navigator.hardwareConcurrency || 8) <= 4) Q = Math.min(Q, 0.55);
/* degradation order (revised): the background starfield / bokeh and the
   galaxy disc are cut FIRST and deepest on weak devices; the tree body
   keeps near-full density and is the last thing ever thinned out */
var Q_TREE = COARSE ? 0.85 : 1;
var Q_BG = COARSE ? 0.38 : 1;
var Q_DISC = COARSE ? 0.45 : 1;
if ((navigator.hardwareConcurrency || 8) <= 4){ Q_TREE = Math.min(Q_TREE, 0.8); Q_BG = Math.min(Q_BG, 0.32); Q_DISC = Math.min(Q_DISC, 0.4); }
/* software rasterisers (SwiftShader / llvmpipe in VMs and some
   in-app browsers) get the deepest degradation tier: fewer
   particles, pixel ratio 1, no Bloom pass — real GPUs untouched */
var SOFTWARE_GL = false;
try {
  var probeCanvas = document.createElement('canvas');
  var probeGl = probeCanvas.getContext('webgl2') || probeCanvas.getContext('webgl');
  if (probeGl){
    var dbgExt = probeGl.getExtension('WEBGL_debug_renderer_info');
    var rendererName = dbgExt ? String(probeGl.getParameter(dbgExt.UNMASKED_RENDERER_WEBGL)) : '';
    SOFTWARE_GL = /swiftshader|llvmpipe|software rasterizer/i.test(rendererName);
    var loseExt = probeGl.getExtension('WEBGL_lose_context');
    if (loseExt) loseExt.loseContext();
  }
} catch(e){}
if (SOFTWARE_GL){
  Q = Math.min(Q, 0.4); Q_TREE = Math.min(Q_TREE, 0.5);
  Q_BG = Math.min(Q_BG, 0.2); Q_DISC = Math.min(Q_DISC, 0.25);
}
var renderer = null;
try {
  renderer = new THREE.WebGLRenderer({ canvas: canvas, antialias:true, alpha:false });
} catch(e) {
  /* in-app browsers / file:// limits / old GPUs land here: keep the
     DOM layer alive and explain, never die on a blank page */
  showGlFallback();
  return;
}
if (!renderer || !renderer.getContext || !renderer.getContext()){
  showGlFallback();
  return;
}
canvas.addEventListener('webglcontextlost', function(e){
  e.preventDefault();
  showGlFallback();
});
/* mobile keeps Bloom on: it saves fill rate through a lower pixel-ratio
   cap and a half-resolution bloom buffer instead of dropping the pass */
renderer.setPixelRatio(SOFTWARE_GL ? 1 : Math.min(window.devicePixelRatio || 1, COARSE ? 1.5 : 2));
renderer.outputColorSpace = THREE.SRGBColorSpace;
renderer.toneMapping = THREE.ACESFilmicToneMapping;
renderer.toneMappingExposure = 1.12;

var scene = new THREE.Scene();
scene.background = new THREE.Color(0x0B0A1E);
scene.fog = new THREE.FogExp2(0x0B0A1E, 0.008);

var camera = new THREE.PerspectiveCamera(55, 1, 0.1, 200);
camera.position.set(0, 2.6, 18.5);

var worldGroup = new THREE.Group();
scene.add(worldGroup);
var treeGroup = new THREE.Group();
worldGroup.add(treeGroup);

var ambientLight = new THREE.AmbientLight(0x8a6a86, 0.65);
scene.add(ambientLight);
var keyLight = new THREE.PointLight(0xF0C75E, 1.3, 60); keyLight.position.set(6, 8, 10); scene.add(keyLight);
var rimLight = new THREE.PointLight(0x1A6B3C, 0.65, 60); rimLight.position.set(-8, 3, -6); scene.add(rimLight);
var frontLight = new THREE.PointLight(0xfff1cf, 0.5, 40); frontLight.position.set(0, 0, 12); scene.add(frontLight);
var pinkLight = new THREE.PointLight(0xE9C87E, 0.5, 55); pinkLight.position.set(-6, 2, 9); scene.add(pinkLight);
var dirLight = new THREE.DirectionalLight(0xfff1d6, 1.15);
dirLight.position.set(6, 11, 13);
scene.add(dirLight);
var fillLight = new THREE.DirectionalLight(0xd8e6da, 0.3);
fillLight.position.set(-9, 4, 8);
scene.add(fillLight);

/* ---------- true Bloom post pipeline ----------
   EffectComposer + RenderPass + UnrealBloomPass + OutputPass replaces
   the old sprite-halo fake glow (the halo layers stay, turned far down).
   The route and starting parameters follow the MIT-licensed open-source
   project Timo8848/gesture-Christmas_tree-3d_with_photo (scene.js);
   the final values below are tuned to this scene so the glow only
   lifts the bright parts and never melts the tiered silhouette.
   Desktop: full-resolution bloom, pixelRatio cap 2, MSAA x4 target.
   Mobile/coarse: Bloom stays enabled at half resolution (quarter after
   the pass's own downsample), pixelRatio cap 1.5, no MSAA. */
var BLOOM = { strength:0.42, radius:0.38, threshold:0.68 };
var BLOOM_SCALE = COARSE ? 0.5 : 1.0;
if ((navigator.hardwareConcurrency || 8) <= 4) BLOOM_SCALE = Math.min(BLOOM_SCALE, 0.4);
var composer = null, bloomPass = null;
try {
  if (!SOFTWARE_GL && THREE.EffectComposer && THREE.RenderPass && THREE.UnrealBloomPass && THREE.OutputPass){
    var composerRT = new THREE.WebGLRenderTarget(window.innerWidth, window.innerHeight, {
      type: THREE.HalfFloatType, samples: COARSE ? 0 : 4
    });
    composer = new THREE.EffectComposer(renderer, composerRT);
    composer.setPixelRatio(renderer.getPixelRatio());
    composer.addPass(new THREE.RenderPass(scene, camera));
    bloomPass = new THREE.UnrealBloomPass(
      new THREE.Vector2(window.innerWidth, window.innerHeight),
      BLOOM.strength, BLOOM.radius, BLOOM.threshold);
    composer.addPass(bloomPass); bloomPass.enabled = false;
    composer.addPass(new THREE.OutputPass());
  }
} catch(e){ composer = null; bloomPass = null; }
function sizeComposer(w, h){
  if (!composer) return;
  composer.setPixelRatio(renderer.getPixelRatio());
  composer.setSize(w, h);
  if (bloomPass){
    var pr = renderer.getPixelRatio();
    bloomPass.setSize(Math.max(2, Math.round(w * pr * BLOOM_SCALE)),
                      Math.max(2, Math.round(h * pr * BLOOM_SCALE)));
  }
}

var camBaseZ = 18.5;
function resize(){
  var w = window.innerWidth, h = window.innerHeight;
  renderer.setSize(w, h, false);
  sizeComposer(w, h);
  camera.aspect = w / h;
  camBaseZ = camera.aspect < 0.55 ? 29.5 : (camera.aspect < 0.8 ? 23.0 : 19.3);
  camera.position.z = camBaseZ;
  camera.updateProjectionMatrix();
}
window.addEventListener('resize', resize);

/* ---------- soft round sprite ---------- */
function makeSprite(inner, outer){
  var c = document.createElement('canvas'); c.width = c.height = 64;
  var ctx = c.getContext('2d');
  var g = ctx.createRadialGradient(32,32,0, 32,32,32);
  g.addColorStop(0, inner); g.addColorStop(0.35, outer); g.addColorStop(1, 'rgba(0,0,0,0)');
  ctx.fillStyle = g; ctx.fillRect(0,0,64,64);
  return new THREE.CanvasTexture(c);
}
var softTex = makeSprite('rgba(255,255,255,1)','rgba(255,255,255,.55)');

/* ---------- dust texture: tiny hot core, long soft falloff ----------
   Powder-fine light dust: a small bright centre that melts into a wide,
   faint halo so neighbouring grains fuse into one continuous glowing
   volume under additive blending instead of reading as separate dots. */
function makeDustTexture(){
  var c = document.createElement('canvas'); c.width = c.height = 128;
  var ctx = c.getContext('2d');
  var g = ctx.createRadialGradient(64,64,0, 64,64,64);
  g.addColorStop(0, 'rgba(255,255,255,1)');
  g.addColorStop(0.12, 'rgba(255,255,255,.92)');
  g.addColorStop(0.30, 'rgba(255,255,255,.42)');
  g.addColorStop(0.55, 'rgba(255,255,255,.14)');
  g.addColorStop(1, 'rgba(255,255,255,0)');
  ctx.fillStyle = g; ctx.fillRect(0,0,128,128);
  return new THREE.CanvasTexture(c);
}
var dustTex = makeDustTexture();
/* wide, very faint halo texture: the second sprite layer of every dust
   grain, giving real bloom bleed and mutual colour staining */
function makeHaloTexture(){
  var c = document.createElement('canvas'); c.width = c.height = 128;
  var ctx = c.getContext('2d');
  var g = ctx.createRadialGradient(64,64,0, 64,64,64);
  g.addColorStop(0, 'rgba(255,255,255,.34)');
  g.addColorStop(0.35, 'rgba(255,255,255,.16)');
  g.addColorStop(0.7, 'rgba(255,255,255,.045)');
  g.addColorStop(1, 'rgba(255,255,255,0)');
  ctx.fillStyle = g; ctx.fillRect(0,0,128,128);
  return new THREE.CanvasTexture(c);
}
var haloTex = makeHaloTexture();

/* ---------- pine-needle cluster sprite: the tree body's material ----------
   One soft-edged cluster of real pine structure drawn procedurally:
   a deep shadow mass underneath, dozens of needle strokes radiating
   outward and drooping, yellow-green lit tips. Mostly luminance with a
   sage cast, so the baked vertex tint decides classic pine green vs
   pink mist. Thousands of these overlap into a dense foliage volume —
   near up it reads as branch clusters, never as glowing dots. */
function makePineClusterTexture(){
  var c = document.createElement('canvas'); c.width = c.height = 256;
  var ctx = c.getContext('2d');
  var seed = 987654321;
  function rnd(){ seed = (seed * 16807) % 2147483647; return seed / 2147483647; }
  ctx.lineCap = 'round';
  /* faint deep heart so overlapping clusters keep cluster-shadow depth */
  var heart = ctx.createRadialGradient(128,104,6,128,104,86);
  heart.addColorStop(0,'rgba(8,20,12,0.55)');
  heart.addColorStop(0.7,'rgba(8,20,12,0.22)');
  heart.addColorStop(1,'rgba(8,20,12,0)');
  ctx.fillStyle = heart;
  ctx.beginPath(); ctx.arc(128,104,86,0,Math.PI*2); ctx.fill();
  /* seven drooping fronds fanning from the top centre; each frond is a
     stem with needle strokes angled toward its tip, longest mid-frond,
     dark at the base and yellow-green at the lit tips. The serrated
     feather silhouette is what reads at tree distance. */
  for (var f=0; f<7; f++){
    var fan = (f - 3) / 3;                       /* -1 .. 1 */
    var bx = 128 + fan * 26 + (rnd()-0.5)*10;
    var by = 58 + Math.abs(fan) * 16;
    var tipX = 128 + fan * 104 + (rnd()-0.5)*16;
    var tipY = 196 + (1 - Math.abs(fan)) * 34 + rnd()*14;
    var midX = (bx + tipX) / 2 + fan * 10;
    var midY = (by + tipY) / 2 - 12;
    function stemAt(u){
      var a = (1-u)*(1-u), b = 2*(1-u)*u, d = u*u;
      return [a*bx + b*midX + d*tipX, a*by + b*midY + d*tipY];
    }
    /* stem */
    ctx.strokeStyle = 'rgba(24,48,30,0.9)';
    ctx.lineWidth = 4.5;
    ctx.beginPath(); ctx.moveTo(bx,by); ctx.quadraticCurveTo(midX,midY,tipX,tipY); ctx.stroke();
    /* needles */
    var steps = 26;
    for (var i2=0; i2<steps; i2++){
      var u = i2 / (steps - 1);
      var pt = stemAt(u);
      var pt2 = stemAt(Math.min(1, u + 0.04));
      var tang = Math.atan2(pt2[1]-pt[1], pt2[0]-pt[0]);
      var nLen = (16 + 44 * Math.sin(Math.PI * Math.min(1, u*1.12))) * (0.82 + rnd()*0.36);
      for (var side=-1; side<=1; side+=2){
        var na = tang + side * (0.72 + rnd()*0.3);
        var nx = pt[0] + Math.cos(na) * nLen;
        var ny = pt[1] + Math.sin(na) * nLen + nLen * 0.34;   /* droop */
        var lit = u * 0.65 + rnd() * 0.35;
        var col = lit < 0.38 ? 'rgba(20,46,28,' : (lit < 0.72 ? 'rgba(42,114,50,' : 'rgba(136,184,74,');
        ctx.strokeStyle = col + (0.72 + rnd()*0.28).toFixed(2) + ')';
        ctx.lineWidth = 2.6 + rnd()*2.0;
        ctx.beginPath();
        ctx.moveTo(pt[0], pt[1]);
        ctx.quadraticCurveTo(pt[0] + Math.cos(na)*nLen*0.55, pt[1] + Math.sin(na)*nLen*0.55 + nLen*0.1, nx, ny);
        ctx.stroke();
        if (lit > 0.74){
          ctx.strokeStyle = 'rgba(208,232,130,' + (0.6 + rnd()*0.4).toFixed(2) + ')';
          ctx.lineWidth = 1.8 + rnd()*1.4;
          ctx.beginPath();
          ctx.moveTo(nx - (nx-pt[0])*0.34, ny - (ny-pt[1])*0.34);
          ctx.lineTo(nx, ny);
          ctx.stroke();
        }
      }
    }
  }
  return new THREE.CanvasTexture(c);
}
var pineTex = makePineClusterTexture();

/* ---------- four-point star flare sprite ---------- */
function makeCrossTexture(){
  var c = document.createElement('canvas'); c.width = c.height = 128;
  var ctx = c.getContext('2d');
  ctx.translate(64,64);
  var core = ctx.createRadialGradient(0,0,0, 0,0,20);
  core.addColorStop(0,'rgba(255,255,255,1)'); core.addColorStop(0.5,'rgba(255,255,255,.55)'); core.addColorStop(1,'rgba(255,255,255,0)');
  ctx.fillStyle = core; ctx.fillRect(-20,-20,40,40);
  for (var r=0;r<2;r++){
    var lg = ctx.createLinearGradient(-62,0,62,0);
    lg.addColorStop(0,'rgba(255,255,255,0)'); lg.addColorStop(0.5,'rgba(255,255,255,.95)'); lg.addColorStop(1,'rgba(255,255,255,0)');
    ctx.fillStyle = lg;
    ctx.beginPath();
    ctx.moveTo(-62,0); ctx.lineTo(0,-4.5); ctx.lineTo(62,0); ctx.lineTo(0,4.5); ctx.closePath(); ctx.fill();
    ctx.rotate(Math.PI/2);
  }
  return new THREE.CanvasTexture(c);
}
var crossTex = makeCrossTexture();

/* ---------- glossy light-ball sprite (ball with highlight) ---------- */
function makeBallTexture(){
  var c = document.createElement('canvas'); c.width = c.height = 128;
  var ctx = c.getContext('2d');
  var body = ctx.createRadialGradient(46,42,4, 64,64,58);
  body.addColorStop(0,'rgba(255,255,255,.95)'); body.addColorStop(0.35,'rgba(255,255,255,.5)');
  body.addColorStop(0.8,'rgba(255,255,255,.16)'); body.addColorStop(1,'rgba(255,255,255,0)');
  ctx.fillStyle = body;
  ctx.beginPath(); ctx.arc(64,64,58,0,Math.PI*2); ctx.fill();
  var hl = ctx.createRadialGradient(44,38,0, 44,38,15);
  hl.addColorStop(0,'rgba(255,255,255,1)'); hl.addColorStop(1,'rgba(255,255,255,0)');
  ctx.fillStyle = hl;
  ctx.beginPath(); ctx.arc(44,38,15,0,Math.PI*2); ctx.fill();
  return new THREE.CanvasTexture(c);
}
var ballTex = makeBallTexture();

/* ================= tree shape sampling ================= */
var TREE_H = 13.5, TREE_BASE_Y = -5.6, GROUND_Y = TREE_BASE_Y - 0.25;
var LAYERS = 9;
/* real pine silhouette: stacked feathery branch tiers. Within each tier the
   radius is widest at the tier's base and pinches sharply toward its top,
   so a visible notch (凹口) opens between tiers — a jagged, fluffy conifer
   outline, NOT a smooth cone and NOT ice-cream scoops. The swirl lives
   only in the white ribbon, never in the tree body itself. */
function treeRadiusAt(t){
  var env = 5.6 * Math.pow(1 - t, 0.9) + 0.12;
  var u = (t * LAYERS) % 1;
  var saw = 0.58 + 0.56 * Math.pow(1 - u, 1.55);
  var r = env * saw;
  /* heavy skirt: the lowest tiers flare wider so the tree sits on a
     thick, weighty base instead of a thin cone foot */
  if (t < 0.20) r *= 1 + (0.20 - t) / 0.20 * 0.16;
  if (t > 0.88){
    var w = (t - 0.88) / 0.12;
    r *= 1 - 0.5 * (w * w * (3 - 2 * w));
  }
  return r;
}
function tipLeanAt(t){
  if (t <= 0.84) return 0;
  var u = (t - 0.84) / 0.16;
  return 0.14 * (u * u * (3 - 2 * u));
}
function sampleTreePoint(surfaceBias){
  /* pick a branch tier, then a position along one feathery branch:
     branches reach outward and droop at the tips, needles jitter in
     every direction, and tip grains spill past the branch ends as fluff */
  var l = Math.floor(Math.pow(Math.random(), 0.92) * LAYERS);
  var v = Math.pow(Math.random(), 0.8);
  var t = (l + v * 0.92) / LAYERS;
  var yBase = TREE_BASE_Y + 1.15 + t * (TREE_H - 1.15);
  var maxR = treeRadiusAt(t);
  var ang = Math.random() * Math.PI * 2;
  var s = surfaceBias + (1 - surfaceBias) * Math.pow(Math.random(), 0.65);
  var rad = maxR * s;
  /* branch THICKNESS: every branch is a volume, not a thin shell — grains
     spread radially and vertically around the branch axis */
  rad += (Math.random() - 0.5) * 0.63 * (0.4 + 0.6 * s);
  /* branch droop: the further along the branch, the lower it hangs;
     the skirt tiers hang lowest of all */
  var y = yBase - 0.52 * s * s * (0.7 + 0.3 * Math.sin(l * 2.3)) + (Math.random() - 0.5) * 0.39;
  if (t < 0.20) y -= (0.20 - t) * 1.15 * s * s;
  /* needle jitter: fine radial fuzz so branches read as pine needles */
  var jx = (Math.random()-0.5)*0.34, jy = (Math.random()-0.5)*0.30, jz = (Math.random()-0.5)*0.34;
  var px = Math.cos(ang) * rad + jx, pz = Math.sin(ang) * rad + jz;
  y += jy;
  /* fluff overflow: surface grains escape past the branch tips unevenly */
  if (surfaceBias > 0.5){
    var fl = Math.random();
    var spill = 1 + fl * fl * 0.15;
    px *= spill; pz *= spill;
    y += (Math.random() - 0.5) * 0.11 - fl * 0.04;
  }
  var lean = tipLeanAt(t);
  return [px + lean, y, pz];
}
var GALAXY_CY = 0.6;
/* the nebula form is a spiral galaxy with real volume, not an arc:
   a bright flattened core bulge, three spiral arms with genuine
   width (grains spread across the arm, wider further out), a diffuse
   disc filling the lanes between arms at lower density, and a sparse
   halo. The disc is tilted ~32 degrees from face-on (y compressed,
   real z depth) and carries vertical thickness that thins with
   radius, so from the default view it reads as a galaxy disc. */
function sampleScatterPoint(forceArm){
  var roll = forceArm ? 0.3 : Math.random();
  var sr, th, thick;
  var gauss = Math.random() + Math.random() + Math.random() - 1.5;
  if (roll < 0.68){
    /* spiral arm star: three arms, tangential width grows with radius */
    var arm = Math.floor(Math.random() * 3);
    sr = 0.7 + Math.pow(Math.random(), 0.8) * 7.3;
    var armWidth = 0.30 + sr * 0.070;
    th = arm * 2.0944 + sr * 0.5 + gauss * armWidth / Math.max(1.2, sr);
    thick = 0.30 + 0.75 * Math.exp(-sr * 0.4);
  } else if (roll < 0.80){
    /* diffuse disc between the arms: same disc, no arm preference,
       kept dim by the lane shading in NEBULA_GLSL */
    sr = 0.9 + Math.pow(Math.random(), 0.65) * 7.0;
    th = Math.random() * Math.PI * 2;
    thick = 0.22 + 0.5 * Math.exp(-sr * 0.35);
  } else if (roll < 0.92){
    /* core bulge: dense flattened ellipsoid, the bright heart */
    sr = Math.pow(Math.random(), 1.7) * 2.3;
    th = Math.random() * Math.PI * 2;
    thick = 1.15 * (1 - sr / 3.0);
  } else {
    /* outer halo: sparse, wide, dim */
    sr = 5.2 + Math.random() * 3.8;
    th = Math.random() * Math.PI * 2;
    thick = 1.1;
  }
  var dx = Math.cos(th) * sr, dy = Math.sin(th) * sr;
  return [dx, GALAXY_CY + dy * 0.74, dy * 0.46 + (Math.random() - 0.5) * thick];
}
/* third form: the heart — every particle owns a slot on or inside the
   classic parametric heart outline (heartXY, hoisted: clear top
   notch, clear bottom point). The form is large and raised into the
   upper-middle of the frame; 70% of grains sit on the rim so the
   outline is drawn first, the rest fill the volume inside it. Photo
   bubbles deal themselves around the same outline. */
var HEART_SCALE = 0.30, HEART_CY = 1.9;
function sampleHeartPoint(){
  var hp = heartXY(Math.random() * Math.PI * 2);
  var hs = Math.random() < 0.70 ? 0.94 + Math.random() * 0.06
                               : Math.sqrt(Math.random()) * 0.92;
  return [hp[0] * HEART_SCALE * hs, hp[1] * HEART_SCALE * hs + HEART_CY,
          (Math.random() - 0.5) * 0.7 * (1 - hs * 0.45)];
}

/* shared vertex chunk: morph tree<->nebula<->heart, OK burst.
   The swirl flow rotates each particle around the Y axis at a speed set by
   its height band, so the bands slowly circulate instead of sitting still. */
var SWIRL_GLSL = [
  '  vec3 scatP = aScatter;',
  '  float galA = uTime * 0.035;',
  '  float galC = cos(galA), galS = sin(galA);',
  '  scatP.xy = vec2(0.0, 0.6) + mat2(galC, -galS, galS, galC) * (scatP.xy - vec2(0.0, 0.6));',
  '  vec3 p = mix(position, scatP, uMorph);',
  '  p = mix(p, aHeart, uHeart);',
  '  float bandT = clamp((position.y - (-5.6)) / 13.5, 0.0, 1.0);',
  '  float swA = uTime * mix(0.10, 0.035, bandT) * (1.0 - uMorph) * (1.0 - uHeart);',
  '  float swC = cos(swA), swS = sin(swA);',
  '  p.xz = mat2(swC, -swS, swS, swC) * p.xz;',
  '  p += normalize(p - vec3(0.0,0.2,0.0) + vec3(0.001)) * uBurst * (0.7 + 0.3*sin(aPhase*2.0));',
  '  p.x += sin(uTime*0.7 + aPhase)*0.05;',
  '  p.z += cos(uTime*0.6 + aPhase)*0.05;',
  '  p.y += sin(uTime*0.9 + aPhase*1.7)*0.04;'
].join('\n');

/* shared growth/shimmer chunk (intro only; steady state is neutral):
   uGrow sweeps the tree's height band — grains above the growth front stay
   dark, the front itself glows warm as each branch tier "lights up", and a
   slow per-grain hue shimmer (hsh) keeps the spectrum colours drifting like
   aurora reflections instead of sitting flat. uHeadY/uHeadBoost give the
   brief brightening where the ribbon's light point is currently passing. */
var NEBULA_GLSL = [
  '  float nebR = length(aScatter.xy - vec2(0.0, 0.6));',
  '  float nebAng = atan(aScatter.y - 0.6, aScatter.x);',
  '  float lane = 0.22 + 0.78 * pow(0.5 + 0.5 * cos(3.0 * (nebAng - nebR * 0.5)), 1.8);',
  '  vec3 nebColC = mix(vec3(1.35, 1.12, 0.78), vec3(0.72, 0.52, 0.30), clamp(nebR / 8.5, 0.0, 1.0));',
  '  vec3 nebColP = mix(vec3(1.30, 0.98, 1.05), vec3(0.78, 0.55, 0.72), clamp(nebR / 8.5, 0.0, 1.0));',
  '  vec3 nebColS = mix(vec3(1.22, 1.27, 1.38), vec3(0.52, 0.64, 0.88), clamp(nebR / 8.5, 0.0, 1.0));',
  '  vec3 nebCol = mix(mix(nebColC, nebColP, uTheme), nebColS, uSilver);',
  '  float nebDepth = clamp(0.78 + aScatter.z * 0.13, 0.45, 1.15);',
  '  float nebDim = mix(1.0, lane, smoothstep(1.6, 3.2, nebR));',
  '  vColor = mix(vColor, nebCol * nebDepth * nebDim * (0.55 + 0.7 * fract(aPhase * 0.37)) * uNebulaDim, uMorph * 0.82);'
].join('\n');
var GROW_GLSL = [
  '  float gVis = 1.0 - smoothstep(uGrow, uGrow + 0.055, bandT);',
  '  float gFront = exp(-abs(bandT - uGrow) * 20.0) * (1.0 - smoothstep(0.97, 1.0, uGrow));',
  '  float hBoost = exp(-abs(position.y - uHeadY) * 1.15) * uHeadBoost;',
  '  vec3 hsh = vec3(sin(uTime*0.55 + aPhase*2.3), sin(uTime*0.55 + aPhase*2.3 + 2.094), sin(uTime*0.55 + aPhase*2.3 + 4.188));'
].join('\n');

/* ================= tree layer 1 of 4: the deep-green pine body =================
   The classic theme is built as four stacked layers so the tree reads
   dense and layered, never a sparse mist: (1) this deep-green pine body —
   cloud-like branch tiers with real volume; (2) gold dust over its surface
   (the spark layer below); (3) multicolour light points nested in the
   branches (the glitter/bulb glow layers); (4) crystal tips on the branch
   ends (its own toggleable layer). Every grain bakes BOTH theme colours —
   aColor = classic, aColorAlt = the old pink-mist spectrum — and the
   shader mixes by uTheme, so theme switching is instant and lossless. */
var MAIN_COUNT = COARSE ? 5200 : 7800;
var mainTree = new Float32Array(MAIN_COUNT*3), mainScatter = new Float32Array(MAIN_COUNT*3);
var mainColor = new Float32Array(MAIN_COUNT*3), mainColorAlt = new Float32Array(MAIN_COUNT*3),
    mainSize = new Float32Array(MAIN_COUNT), mainPhase = new Float32Array(MAIN_COUNT),
    mainAlpha = new Float32Array(MAIN_COUNT);
var C_GOLD = new THREE.Color(0xD4A24A), C_GOLD2 = new THREE.Color(0xffe9a8),
    C_WARM = new THREE.Color(0xfff3d6),
    C_PINK = new THREE.Color(0xff8fbf), C_PINK2 = new THREE.Color(0xffc7e0),
    C_WHITE = new THREE.Color(0xfff6f0), C_ROSE = new THREE.Color(0xffa8cf),
    C_HOT = new THREE.Color(0xffffff),
    C_VIOLET = new THREE.Color(0xbf9fff), C_MINT = new THREE.Color(0xb9f2cd),
    C_NEBULA = new THREE.Color(0x8a7aff), C_DEEPBLUE = new THREE.Color(0x6a86ff);
/* the full iridescent spectrum: six vivid hues laid over the tree in height
   bands x angular sectors, so pink / violet / blue / green / gold / orange
   zones interleave and mixed-sparkle like crushed diamond — pink is now
   one voice in the spectrum, no longer the soloist */
var SPEC_COLS = [0xF6C6DA, 0xF2A9C6, 0xFBF3F6, 0xFBDCE9, 0xE88BB4, 0xF9DCE8].map(function(h){ return new THREE.Color(h); });
/* classic palette: pine greens for the body, warm golds for the dust,
   red/blue/green/gold for the nested light points */
var GREEN_COLS = [0x14532D, 0x1A6B3C, 0x0F4023, 0x1F7A44, 0x123F27, 0x2A8A4E].map(function(h){ return new THREE.Color(h); });
var GOLD_COLS = [0xD4A24A, 0xF0C75E, 0xFFE9A8, 0xC98F3A].map(function(h){ return new THREE.Color(h); });
var LIGHT_COLS = [0xF0C75E, 0xD4A24A, 0xFFE9A8, 0xC0272D, 0x1A6B3C].map(function(h){ return new THREE.Color(h); });
var tmpC = new THREE.Color(), tmpAlt = new THREE.Color();
for (var i=0;i<MAIN_COUNT;i++){
  var inner = Math.random() < 0.60;
  var p = sampleTreePoint(inner ? 0.04 : 0.88);
  /* core fill: a share of the inner grains is pulled toward the axis so
     the trunk region and the tree's heart read solid, never see-through */
  if (inner && Math.random() < 0.30){ p[0] *= 0.42; p[2] *= 0.42; }
  mainTree[i*3]=p[0]; mainTree[i*3+1]=p[1]; mainTree[i*3+2]=p[2];
  var s = sampleScatterPoint();
  mainScatter[i*3]=s[0]; mainScatter[i*3+1]=s[1]; mainScatter[i*3+2]=s[2];
  /* radial fraction of this grain inside the tree volume (0 = axis, 1 = rim) */
  var tt = Math.max(0, Math.min(1, (p[1] - (TREE_BASE_Y + 1.15)) / (TREE_H - 1.15)));
  var dxz = p[0] - tipLeanAt(tt), dzz = p[2];
  var frac = Math.sqrt(dxz*dxz + dzz*dzz) / Math.max(0.2, treeRadiusAt(tt));
  /* spectrum zoning: height band x angular sector picks one of the six
     vivid hues; neighbours bleed into each other so zones read as aurora
     facets, and saturation is pushed well past the old pastel range */
  var angA = Math.atan2(dzz, dxz);
  var sector = Math.floor((angA + Math.PI) / (Math.PI * 2) * 4) % 4;
  var zone = (Math.floor(tt * 3) * 2 + sector + (Math.random() < 0.3 ? 1 : 0)) % 6;
  var bright;
  if (frac < 0.34){
    /* core: the zone hue pulled halfway toward white-hot — a coloured
       heart, still bright enough to feed the bloom from within */
    tmpC.copy(SPEC_COLS[zone]).lerp(C_HOT, 0.55);
    bright = 0.95 + Math.random()*0.35;
  } else if (frac < 0.72){
    tmpC.copy(SPEC_COLS[zone]);
    if (Math.random() < 0.2) tmpC.lerp(SPEC_COLS[(zone + 1) % 6], 0.55);
    bright = 0.98 + Math.random()*0.42;
  } else {
    /* rim: the complementary zone hue, brightness falling away to feather out */
    tmpC.copy(SPEC_COLS[(zone + 2) % 6]);
    bright = (0.88 + Math.random()*0.35) * Math.max(0.22, 1 - (frac - 0.72) * 1.9);
  }
  /* per-tier light/shade: each branch tier is lit on its lower edge and
     falls darker toward its upper edge, and the notch band right under
     each tier top drops into a deeper shadow — the stacked tiers read as
     separate layers at a glance instead of one smooth glowing mass */
  var tu = (tt * LAYERS) % 1;
  var tierShade = 1.16 - 0.34 * tu;
  if (tu > 0.78) tierShade *= 1 - (tu - 0.78) * 1.8;
  /* pink tiers shade harder so the branch layers read through the dust */
  var pinkTierShade = 1.28 - 0.58 * tu;
  if (tu > 0.78) pinkTierShade *= 1 - (tu - 0.78) * 2.6;
  bright *= pinkTierShade;
  if (inner) bright *= 1.02;
  tmpAlt.copy(tmpC).multiplyScalar(bright);
  mainColorAlt[i*3]=tmpAlt.r; mainColorAlt[i*3+1]=tmpAlt.g; mainColorAlt[i*3+2]=tmpAlt.b;
  /* classic: deep pine green, darker in the heart, emerald-lit at the rim,
     tier shading kept so the stacked branches stay readable */
  tmpC.copy(GREEN_COLS[Math.floor(Math.random()*GREEN_COLS.length)]);
  if (frac < 0.34) tmpC.lerp(new THREE.Color(0x0B2E1A), 0.45);
  else if (frac >= 0.72) tmpC.lerp(new THREE.Color(0x7FB069), 0.30);
  var gBright = (1.25 + Math.random()*0.55) * tierShade;
  if (frac >= 0.72) gBright *= Math.max(0.35, 1 - (frac - 0.72) * 1.6);
  tmpC.multiplyScalar(gBright);
  mainColor[i*3]=tmpC.r; mainColor[i*3+1]=tmpC.g; mainColor[i*3+2]=tmpC.b;
  /* cluster sizes in three tiers: large heart clusters, mid branch
     clusters, small drooping tip clusters */
  var szr = Math.random();
  if (frac < 0.34) mainSize[i] = 13 + Math.random()*5;
  else if (frac < 0.72) mainSize[i] = szr < 0.6 ? 9.5 + Math.random()*3.2 : 12.5 + Math.random()*4;
  else mainSize[i] = 6.8 + Math.random()*2.8;
  mainAlpha[i] = frac < 0.34 ? 0.72 : (frac < 0.72 ? 0.9 : 0.94);
  mainPhase[i] = Math.random()*Math.PI*2;
}
var mainGeo = new THREE.BufferGeometry();
mainGeo.setAttribute('position', new THREE.BufferAttribute(mainTree,3));
mainGeo.setAttribute('aScatter', new THREE.BufferAttribute(mainScatter,3));
mainGeo.setAttribute('aColor', new THREE.BufferAttribute(mainColor,3));
mainGeo.setAttribute('aColorAlt', new THREE.BufferAttribute(mainColorAlt,3));
mainGeo.setAttribute('aSize', new THREE.BufferAttribute(mainSize,1));
mainGeo.setAttribute('aPhase', new THREE.BufferAttribute(mainPhase,1));
mainGeo.setAttribute('aAlpha', new THREE.BufferAttribute(mainAlpha,1));
var mainHeartPts = new Float32Array(MAIN_COUNT*3);
for (var wi=0; wi<MAIN_COUNT; wi++){ var wp0 = sampleHeartPoint(); mainHeartPts[wi*3]=wp0[0]; mainHeartPts[wi*3+1]=wp0[1]; mainHeartPts[wi*3+2]=wp0[2]; }
mainGeo.setAttribute('aHeart', new THREE.BufferAttribute(mainHeartPts,3));
var mainUniforms = { uTime:{value:0}, uMorph:{value:0}, uTexPine:{value:pineTex}, uTexDust:{value:dustTex}, uDim:{value:1}, uBurst:{value:0}, uBreathe:{value:1}, uHeart:{value:0}, uGrow:{value:-0.05}, uHeadY:{value:-999}, uHeadBoost:{value:0}, uTheme:{value:0}, uNebulaDim:{value:1}, uSilver:{value:0} };
var mainMat = new THREE.ShaderMaterial({
  uniforms: mainUniforms,
  transparent: true, depthWrite:false, blending: THREE.NormalBlending,
  vertexShader: [
    'attribute vec3 aScatter; attribute vec3 aHeart; attribute vec3 aColor; attribute vec3 aColorAlt; attribute float aSize; attribute float aPhase; attribute float aAlpha;',
    'uniform float uTime; uniform float uMorph; uniform float uBurst; uniform float uBreathe; uniform float uHeart; uniform float uGrow; uniform float uHeadY; uniform float uHeadBoost; uniform float uTheme; uniform float uNebulaDim; uniform float uSilver;',
    'varying vec3 vColor; varying float vTw; varying float vAlpha; varying float vRot; varying float vDust;',
    'void main(){',
    SWIRL_GLSL,
    GROW_GLSL,
    '  float glintSp = 3.0 + fract(aPhase*0.37)*5.0;',
    '  float glint = pow(max(sin(uTime*glintSp + aPhase*13.7), 0.0), 10.0);',
    '  vTw = (0.94 + 0.06*sin(uTime*1.3 + aPhase*3.1) + uTheme*glint*0.85) * gVis;',
    '  vAlpha = aAlpha * gVis * mix(1.0, 0.45, uTheme);',
    '  vRot = (fract(aPhase * 0.159) - 0.5) * 1.15;',
    '  vDust = clamp(max(max(uMorph, uHeart), uTheme), 0.0, 1.0);',
    '  vColor = mix(aColor, aColorAlt, uTheme) * (1.0 + hBoost * 0.35) + vec3(1.0, 0.88, 0.66) * gFront * 0.45;',
    NEBULA_GLSL,
    '  vec4 mv = modelViewMatrix * vec4(p,1.0);',
    '  float formMix = clamp(max(uMorph, uHeart), 0.0, 1.0);',
    '  float sz = mix(aSize, aSize * 0.2, formMix) * mix(1.0, 0.26, uTheme * (1.0 - formMix));',
    '  gl_PointSize = max(1.2, sz * (30.0 / -mv.z));',
    '  gl_Position = projectionMatrix * mv;',
    '}'
  ].join('\n'),
  fragmentShader: [
    'uniform sampler2D uTexPine; uniform sampler2D uTexDust; uniform float uDim;',
    'varying vec3 vColor; varying float vTw; varying float vAlpha; varying float vRot; varying float vDust;',
    'void main(){',
    '  vec2 pc = gl_PointCoord - 0.5;',
    '  float rc = cos(vRot), rs = sin(vRot);',
    '  vec2 rpc = mat2(rc, -rs, rs, rc) * pc + 0.5;',
    '  vec4 pine = texture2D(uTexPine, rpc);',
    '  vec4 dust = texture2D(uTexDust, gl_PointCoord);',
    '  vec3 pineCol = pine.rgb * vColor * 1.0;',
    '  vec3 col = mix(pineCol, vColor, vDust);',
    '  float alpha = mix(pine.a * vAlpha, dust.a * 0.9, vDust) * vTw;',
    '  gl_FragColor = vec4(col * uDim * 0.45, alpha * clamp(uDim, 0.0, 1.0));',
    '}'
  ].join('\n')
});
var mainPoints = new THREE.Points(mainGeo, mainMat);
mainPoints.frustumCulled = false;
mainPoints.renderOrder = 2;
treeGroup.add(mainPoints);

/* ---------- bloom halo layer: the SAME dust geometry drawn again with a
   ~4.5x sprite and a wide faint halo texture. Bright areas bleed outward
   and stain their neighbours — the strong-bloom fusion of the reference
   trees, done with sprites since there is no post-processing pipeline.
   Shares the geometry, so it adds no particles and no CPU work. ---------- */
var mainHaloUniforms = { uTime:{value:0}, uMorph:{value:0}, uTex:{value:haloTex}, uDim:{value:0.3}, uBurst:{value:0}, uBreathe:{value:1}, uHeart:{value:0}, uGrow:{value:-0.05}, uHeadY:{value:-999}, uHeadBoost:{value:0}, uTheme:{value:0}, uNebulaDim:{value:1}, uSilver:{value:0} };
var mainHaloMat = new THREE.ShaderMaterial({
  uniforms: mainHaloUniforms,
  transparent: true, depthWrite:false, blending: THREE.AdditiveBlending,
  vertexShader: [
    'attribute vec3 aScatter; attribute vec3 aHeart; attribute vec3 aColor; attribute vec3 aColorAlt; attribute float aSize; attribute float aPhase;',
    'uniform float uTime; uniform float uMorph; uniform float uBurst; uniform float uBreathe; uniform float uHeart; uniform float uGrow; uniform float uHeadY; uniform float uHeadBoost; uniform float uTheme; uniform float uNebulaDim; uniform float uSilver;',
    'varying vec3 vColor; varying float vTw;',
    'void main(){',
    SWIRL_GLSL,
    GROW_GLSL,
    '  float twS = 1.4 + fract(aPhase*0.37)*2.2;',
    '  vTw = (0.72 + 0.28*sin(uTime*twS + aPhase*3.1)) * uBreathe * gVis;',
    '  vColor = mix(aColor, aColorAlt, uTheme) * (1.0 + 0.16 * hsh) * (1.0 + hBoost * 0.7) + vec3(1.0, 0.88, 0.66) * gFront * 0.55;',
        NEBULA_GLSL,
    '  vec4 mv = modelViewMatrix * vec4(p,1.0);',
    '  gl_PointSize = max(2.0, aSize * 0.85 * vTw * (30.0 / -mv.z));',
    '  gl_Position = projectionMatrix * mv;',
    '}'
  ].join('\n'),
  fragmentShader: [
    'uniform sampler2D uTex; uniform float uDim;',
    'varying vec3 vColor; varying float vTw;',
    'void main(){',
    '  vec4 t = texture2D(uTex, gl_PointCoord);',
    '  gl_FragColor = vec4(vColor * uDim, 1.0) * t * vTw;',
    '}'
  ].join('\n')
});
var mainHalo = new THREE.Points(mainGeo, mainHaloMat);
mainHalo.frustumCulled = false;
mainHalo.renderOrder = 3;
treeGroup.add(mainHalo);

/* tree reflection: the same green body mirrored under the ground disc at
   low brightness (shared geometry — no new particles), switchable */
var reflectionMat = mainMat.clone();
reflectionMat.depthTest = false; /* mirrored grains draw over the water as light */
/* water mirror: the whole tree — body, sparkle fill and light bands —
   flipped under the surface with a vertical squash, so the reflection
   breathes and turns with the tree above it */
var reflGroup = new THREE.Group();
reflGroup.scale.y = -0.82;
reflGroup.position.y = GROUND_Y * 1.82;
treeGroup.add(reflGroup);
var reflectionPoints = new THREE.Points(mainGeo, reflectionMat);
reflectionPoints.frustumCulled = false;
reflectionPoints.renderOrder = 1;
reflGroup.add(reflectionPoints);
var RIBBON_REFL = [];
var reflectDisc = new THREE.Mesh(
  new THREE.CircleGeometry(4.8, 48),
  new THREE.MeshBasicMaterial({ color:0x0B2018, transparent:true, opacity:0.05, depthWrite:false })
);
reflectDisc.rotation.x = -Math.PI/2;
reflectDisc.position.y = GROUND_Y - 0.04;
treeGroup.add(reflectDisc);

/* ================= tree layer 2 of 4: gold dust over the green =================
   Fine gold glitter laid over the branch surface — the贵气覆面. In the
   pink-mist theme the same grains carry the old spectrum glitter. */
var SPARK_COUNT = COARSE ? 5200 : 7000;
var sparkTree = new Float32Array(SPARK_COUNT*3), sparkScatter = new Float32Array(SPARK_COUNT*3);
var sparkColor = new Float32Array(SPARK_COUNT*3), sparkColorAlt = new Float32Array(SPARK_COUNT*3),
    sparkSize = new Float32Array(SPARK_COUNT), sparkPhase = new Float32Array(SPARK_COUNT);
var C_RED = new THREE.Color(0xe5482e), C_ICE = new THREE.Color(0xbfe3ff);
for (var j=0;j<SPARK_COUNT;j++){
  var pp;
  if (j < SPARK_COUNT*0.45){
    /* bright glitter concentrated on the branch tips of each pine tier —
       the tree's sparkle follows the feathery branches, not a helix */
    pp = sampleTreePoint(1.0);
    /* branch-tip glitter: pink/white facets, sparse violet/mint flecks */
    var sr3 = Math.random();
    if (sr3 < 0.04) tmpC.setHex(0xC4A6FF);
    else if (sr3 < 0.08) tmpC.setHex(0xB9F2CD);
    else if (sr3 < 0.24) tmpC.copy(C_WHITE);
    else tmpC.copy(SPEC_COLS[Math.floor(Math.random()*6)]);
    tmpC.multiplyScalar(1.15);
    sparkSize[j] = 1.3 + Math.random()*1.1;
  } else {
    pp = sampleTreePoint(0.88);
    var sr4 = Math.random();
    if (sr4 < 0.04) tmpC.setHex(0xC4A6FF);
    else if (sr4 < 0.08) tmpC.setHex(0xB9F2CD);
    else if (sr4 < 0.22) tmpC.copy(C_WHITE);
    else tmpC.copy(SPEC_COLS[Math.floor(Math.random()*6)]);
    sparkSize[j] = 0.9 + Math.random()*1.1;
  }
  tmpC.multiplyScalar(0.85 + Math.random()*0.45);
  sparkTree[j*3]=pp[0]; sparkTree[j*3+1]=pp[1]; sparkTree[j*3+2]=pp[2];
  var ss2 = sampleScatterPoint();
  sparkScatter[j*3]=ss2[0]; sparkScatter[j*3+1]=ss2[1]; sparkScatter[j*3+2]=ss2[2];
  sparkColorAlt[j*3]=tmpC.r; sparkColorAlt[j*3+1]=tmpC.g; sparkColorAlt[j*3+2]=tmpC.b;
  /* classic: gold dust, warm-white flecks among the gold */
  if (Math.random() < 0.14) tmpC.copy(C_WARM);
  else tmpC.copy(GOLD_COLS[Math.floor(Math.random()*GOLD_COLS.length)]);
  tmpC.multiplyScalar(0.75 + Math.random()*0.55);
  sparkColor[j*3]=tmpC.r; sparkColor[j*3+1]=tmpC.g; sparkColor[j*3+2]=tmpC.b;
  sparkPhase[j] = Math.random()*Math.PI*2;
}
var sparkGeo = new THREE.BufferGeometry();
sparkGeo.setAttribute('position', new THREE.BufferAttribute(sparkTree,3));
sparkGeo.setAttribute('aScatter', new THREE.BufferAttribute(sparkScatter,3));
sparkGeo.setAttribute('aColor', new THREE.BufferAttribute(sparkColor,3));
sparkGeo.setAttribute('aColorAlt', new THREE.BufferAttribute(sparkColorAlt,3));
sparkGeo.setAttribute('aSize', new THREE.BufferAttribute(sparkSize,1));
sparkGeo.setAttribute('aPhase', new THREE.BufferAttribute(sparkPhase,1));
var sparkHeartPts = new Float32Array(SPARK_COUNT*3);
for (var wi2=0; wi2<SPARK_COUNT; wi2++){ var wp1 = sampleHeartPoint(); sparkHeartPts[wi2*3]=wp1[0]; sparkHeartPts[wi2*3+1]=wp1[1]; sparkHeartPts[wi2*3+2]=wp1[2]; }
sparkGeo.setAttribute('aHeart', new THREE.BufferAttribute(sparkHeartPts,3));
var SPARK_VERT = [
  'attribute vec3 aScatter; attribute vec3 aHeart; attribute vec3 aColor; attribute vec3 aColorAlt; attribute float aSize; attribute float aPhase;',
  'uniform float uTime; uniform float uMorph; uniform float uBurst; uniform float uBreathe; uniform float uHeart; uniform float uGrow; uniform float uHeadY; uniform float uHeadBoost; uniform float uTheme; uniform float uNebulaDim; uniform float uSilver;',
  'varying vec3 vColor; varying float vTw;',
  'void main(){',
  SWIRL_GLSL,
  GROW_GLSL,
  '  float glintSp2 = 3.2 + fract(aPhase*0.41)*5.2;',
  '  float glint2 = pow(max(sin(uTime*glintSp2 + aPhase*17.3), 0.0), 12.0);',
  '  vTw = (0.7 + 0.3*sin(uTime*2.4 + aPhase*3.1) + uTheme*glint2*0.95) * uBreathe * gVis;',
  '  vColor = mix(aColor, aColorAlt, uTheme) * (1.0 + 0.16 * hsh) * (1.0 + hBoost * 0.7) + vec3(1.0, 0.88, 0.66) * gFront * 0.8;',
        NEBULA_GLSL,
  '  vec4 mv = modelViewMatrix * vec4(p,1.0);',
  '  gl_PointSize = max(0.9, aSize * vTw * (30.0 / -mv.z));',
  '  gl_Position = projectionMatrix * mv;',
  '}'
].join('\n');
var SPARK_FRAG = [
  'uniform sampler2D uTex; uniform float uDim;',
  'varying vec3 vColor; varying float vTw;',
  'void main(){',
  '  vec4 t = texture2D(uTex, gl_PointCoord);',
  '  gl_FragColor = vec4(vColor * uDim * 0.48, 1.0) * t * vTw;',
  '}'
].join('\n');
var sparkUniforms = { uTime:{value:0}, uMorph:{value:0}, uTex:{value:dustTex}, uDim:{value:1}, uBurst:{value:0}, uBreathe:{value:1}, uHeart:{value:0}, uGrow:{value:-0.05}, uHeadY:{value:-999}, uHeadBoost:{value:0}, uTheme:{value:0}, uNebulaDim:{value:1}, uSilver:{value:0} };
var sparkMat = new THREE.ShaderMaterial({
  uniforms: sparkUniforms,
  transparent: true, depthWrite:false, blending: THREE.AdditiveBlending,
  vertexShader: SPARK_VERT, fragmentShader: SPARK_FRAG
});
var sparkPoints = new THREE.Points(sparkGeo, sparkMat);
sparkPoints.frustumCulled = false;
sparkPoints.renderOrder = 4;
treeGroup.add(sparkPoints);
var sparkReflMat = sparkMat.clone();
var sparkReflection = new THREE.Points(sparkGeo, sparkReflMat);
sparkReflection.frustumCulled = false;
sparkReflection.renderOrder = 1;
reflGroup.add(sparkReflection);

/* ================= extra glow layers: inner core / star balls / cross stars ================= */
var extraMats = [];
var glowGeos = [];
function makeGlowLayer(count, tex, twSpeed, twSharp, fillFn){
  var pos = new Float32Array(count*3), scat = new Float32Array(count*3), hrt = new Float32Array(count*3);
  var col = new Float32Array(count*3), colAlt = new Float32Array(count*3), siz = new Float32Array(count), pha = new Float32Array(count);
  for (var n=0;n<count;n++){
    var d = fillFn(n);
    pos[n*3]=d.p[0]; pos[n*3+1]=d.p[1]; pos[n*3+2]=d.p[2];
    var sp = sampleScatterPoint();
    scat[n*3]=sp[0]; scat[n*3+1]=sp[1]; scat[n*3+2]=sp[2];
    var wp2 = sampleHeartPoint();
    hrt[n*3]=wp2[0]; hrt[n*3+1]=wp2[1]; hrt[n*3+2]=wp2[2];
    col[n*3]=d.c.r; col[n*3+1]=d.c.g; col[n*3+2]=d.c.b;
    var ca = d.cAlt || d.c;
    colAlt[n*3]=ca.r; colAlt[n*3+1]=ca.g; colAlt[n*3+2]=ca.b;
    siz[n]=d.s; pha[n]=Math.random()*Math.PI*2;
  }
  var g = new THREE.BufferGeometry();
  g.setAttribute('position', new THREE.BufferAttribute(pos,3));
  g.setAttribute('aScatter', new THREE.BufferAttribute(scat,3));
  g.setAttribute('aHeart', new THREE.BufferAttribute(hrt,3));
  g.setAttribute('aColor', new THREE.BufferAttribute(col,3));
  g.setAttribute('aColorAlt', new THREE.BufferAttribute(colAlt,3));
  g.setAttribute('aSize', new THREE.BufferAttribute(siz,1));
  g.setAttribute('aPhase', new THREE.BufferAttribute(pha,1));
  var u = { uTime:{value:0}, uMorph:{value:0}, uTex:{value:tex}, uDim:{value:1}, uBurst:{value:0},
            uTwSpeed:{value:twSpeed}, uTwSharp:{value:twSharp}, uHeart:{value:0},
            uGrow:{value:-0.05}, uHeadY:{value:-999}, uHeadBoost:{value:0}, uTheme:{value:0}, uNebulaDim:{value:1}, uSilver:{value:0} };
  var m = new THREE.ShaderMaterial({
    uniforms: u, transparent:true, depthWrite:false, blending:THREE.AdditiveBlending,
    vertexShader: [
      'attribute vec3 aScatter; attribute vec3 aHeart; attribute vec3 aColor; attribute vec3 aColorAlt; attribute float aSize; attribute float aPhase;',
      'uniform float uTime; uniform float uMorph; uniform float uBurst; uniform float uTwSpeed; uniform float uTwSharp; uniform float uHeart; uniform float uGrow; uniform float uHeadY; uniform float uHeadBoost; uniform float uTheme; uniform float uNebulaDim; uniform float uSilver;',
      'varying vec3 vColor; varying float vTw;',
      'void main(){',
      SWIRL_GLSL,
      GROW_GLSL,
      '  float s = 0.5 + 0.5*sin(uTime*uTwSpeed + aPhase*3.1);',
      '  vTw = mix(0.5, 1.3, pow(s, uTwSharp)) * gVis;',
      '  vColor = mix(aColor, aColorAlt, uTheme) * (1.0 + 0.16 * hsh) * (1.0 + hBoost * 0.6) + vec3(1.0, 0.88, 0.66) * gFront * 0.6;',
        NEBULA_GLSL,
      '  vec4 mv = modelViewMatrix * vec4(p,1.0);',
      '  gl_PointSize = max(1.5, aSize * (30.0 / -mv.z));',
      '  gl_Position = projectionMatrix * mv;',
      '}'
    ].join('\n'),
    fragmentShader: SPARK_FRAG
  });
  var pts = new THREE.Points(g, m);
  pts.frustumCulled = false;
  pts.renderOrder = 4;
  treeGroup.add(pts);
  extraMats.push(u);
  glowGeos.push(g);
  return pts;
}
var tmpC2 = new THREE.Color(), tmpAlt2 = new THREE.Color();
function pickFrom(list){ return list[Math.floor(Math.random()*list.length)]; }

/* inner core glow deep inside the volume: warm gold-green heart in the
   classic theme, rose/blush in pink mist — feeds the centre from within */
makeGlowLayer(Math.round(1500*Q_TREE), dustTex, 1.1, 1.0, function(){
  var p = sampleTreePoint(0.10);
  var r = Math.random();
  if (r < 0.4) tmpAlt2.setHex(0xF6C6DA); else if (r < 0.65) tmpAlt2.setHex(0xFBF3F6);
  else if (r < 0.85) tmpAlt2.setHex(0xFBDCE9); else tmpAlt2.setHex(0xE88BB4);
  tmpAlt2.multiplyScalar(0.3 + Math.random()*0.3);
  if (r < 0.45) tmpC2.setHex(0x1A6B3C); else if (r < 0.75) tmpC2.setHex(0xD4A24A);
  else if (r < 0.9) tmpC2.setHex(0x14532D); else tmpC2.setHex(0xF0C75E);
  tmpC2.multiplyScalar(0.5 + Math.random()*0.45);
  return { p:p, c:tmpC2, cAlt:tmpAlt2, s:1.2 + Math.random()*1.8 };
});
/* tree layer 3a: coloured light bulbs nested on the branch surface —
   red / blue / green / gold, each twinkling out of phase */
makeGlowLayer(Math.round(110*Q_TREE), ballTex, 1.6, 2.0, function(){
  var p = sampleTreePoint(1.0);
  p[0]*=1.04; p[2]*=1.04;
  if (Math.random() < 0.22) tmpAlt2.setHex(0xfff6ec);
  else tmpAlt2.copy(SPEC_COLS[Math.floor(Math.random()*6)]);
  tmpAlt2.multiplyScalar(0.55 + Math.random()*0.35);
  tmpC2.copy(LIGHT_COLS[Math.floor(Math.random()*LIGHT_COLS.length)]);
  tmpC2.multiplyScalar(0.85 + Math.random()*0.5);
  return { p:p, c:tmpC2, cAlt:tmpAlt2, s:4.5 + Math.random()*4 };
});
/* tree layer 3b: thousands of tiny multicolour light points in the branches,
   fast sharply-phased flicker so each colour blinks on its own beat */
makeGlowLayer(Math.round(900*Q_TREE), crossTex, 5.2, 9.0, function(){
  var p;
  if (Math.random() < 0.78){ p = sampleTreePoint(1.0); p[0]*=1.05; p[2]*=1.05; }
  else { var a = Math.random()*Math.PI*2, rr = 5.3 + Math.random()*4.2;
    p = [Math.cos(a)*rr, TREE_BASE_Y + Math.random()*TREE_H, Math.sin(a)*rr]; }
  if (Math.random() < 0.55) tmpAlt2.copy(pickFrom([C_WHITE, C_PINK2, C_WHITE, C_PINK]));
  else tmpAlt2.copy(SPEC_COLS[Math.floor(Math.random()*6)]);
  tmpAlt2.multiplyScalar(0.8 + Math.random()*0.55);
  if (Math.random() < 0.3) tmpC2.copy(pickFrom([C_WARM, C_GOLD2, C_WARM]));
  else tmpC2.copy(LIGHT_COLS[Math.floor(Math.random()*LIGHT_COLS.length)]);
  tmpC2.multiplyScalar(0.95 + Math.random()*0.65);
  return { p:p, c:tmpC2, cAlt:tmpAlt2, s:1.1 + Math.random()*1.9 };
});
/* a dozen larger gold accent flares only — sparse punctuation */
makeGlowLayer(12, crossTex, 1.8, 4.0, function(){
  var p = sampleTreePoint(1.0);
  p[0]*=1.07; p[2]*=1.07;
  tmpAlt2.copy(pickFrom([C_WHITE, C_PINK2, C_PINK]));
  tmpAlt2.multiplyScalar(1.0 + Math.random()*0.35);
  tmpC2.copy(pickFrom([C_WARM, C_GOLD2]));
  tmpC2.multiplyScalar(1.05 + Math.random()*0.35);
  return { p:p, c:tmpC2, cAlt:tmpAlt2, s:7 + Math.random()*5 };
});
/* feather shell: sparse dust spilling past the silhouette, very dim, so the
   outline dissolves fuzzily — emerald/gold in classic, spectrum in pink */
makeGlowLayer(Math.round(1400*Q_TREE), dustTex, 1.3, 1.0, function(){
  var p = sampleTreePoint(1.0);
  var sp = 1.05 + Math.random()*Math.random()*0.19;
  p[0] = p[0]*sp + (Math.random()-0.5)*0.11;
  p[2] = p[2]*sp + (Math.random()-0.5)*0.11;
  p[1] += (Math.random()-0.5)*0.15;
  tmpAlt2.copy(SPEC_COLS[Math.floor(Math.random()*6)]);
  tmpAlt2.multiplyScalar(0.2 + Math.random()*0.22);
  tmpC2.copy(Math.random() < 0.7 ? GREEN_COLS[Math.floor(Math.random()*GREEN_COLS.length)] : GOLD_COLS[0]);
  tmpC2.multiplyScalar(0.22 + Math.random()*0.3);
  return { p:p, c:tmpC2, cAlt:tmpAlt2, s:0.8 + Math.random()*1.3 };
});
/* tree layer 4 of 4: crystal tips — bright icy glints hanging on the very
   ends of the branches, separately switchable in settings */
var crystalPoints = makeGlowLayer(COARSE ? 1200 : 1800, crossTex, 3.8, 6.0, function(){
  var p = sampleTreePoint(1.0);
  p[0]*=1.09; p[2]*=1.09; p[1] -= 0.06;
  var r = Math.random();
  if (r < 0.55) tmpAlt2.setHex(0xfff0f6); else if (r < 0.9) tmpAlt2.setHex(0xffc7e0);
  else if (r < 0.95) tmpAlt2.setHex(0xC4A6FF); else tmpAlt2.setHex(0xB9F2CD);
  tmpAlt2.multiplyScalar(0.9 + Math.random()*0.6);
  if (r < 0.45) tmpC2.setHex(0xFBF3F6); else if (r < 0.75) tmpC2.setHex(0xE9C87E); else tmpC2.setHex(0xF0C75E);
  tmpC2.multiplyScalar(1.0 + Math.random()*0.7);
  return { p:p, c:tmpC2, cAlt:tmpAlt2, s:2.0 + Math.random()*2.2 };
});

/* ---------- rim light: needle-tip glints tracing the silhouette ----------
   Dense bright gold-green points sampled ONLY on two bands, never in the
   tree's interior, so the outline and the tier layering read at a glance
   without lifting the whole body: (a) the outer silhouette shell —
   radius 1.015-1.065x treeRadiusAt(t), tier-internal u in [0, 0.68]
   weighted toward the hem, stopping before the notch shadow band;
   (b) each branch tier's lower hem edge — u in [0, 0.16] concentrated
   at the hem line, radius 1.02-1.075x, hanging just below the hem.
   Tiers are picked with probability proportional to hem circumference
   so screen density stays even from skirt to tip. Colour sits about a
   stop and a half above the foliage surface. Rides makeGlowLayer, so
   it follows the brightness slider (uDim), the intro growth front and
   all three forms exactly like the crystal-tip layer. */
var RIM_COUNT = Math.round(4200 * Q_TREE);
var RIM_TIER_W = [], RIM_TIER_SUM = 0;
for (var rl=0; rl<LAYERS; rl++){
  var rw = treeRadiusAt((rl + 0.04) / LAYERS);
  RIM_TIER_W.push(rw); RIM_TIER_SUM += rw;
}
function pickRimTier(){
  var x = Math.random() * RIM_TIER_SUM;
  for (var k=0; k<LAYERS; k++){ x -= RIM_TIER_W[k]; if (x <= 0) return k; }
  return LAYERS - 1;
}
function sampleRimPoint(hem){
  var l = pickRimTier();
  var u = hem ? 0.16 * Math.pow(Math.random(), 1.6)
              : 0.68 * Math.pow(Math.random(), 1.35);
  var t = (l + u) / LAYERS;
  var ang = Math.random() * Math.PI * 2;
  var rad = treeRadiusAt(t) * (hem ? 1.02 + Math.random() * 0.055
                                   : 1.015 + Math.random() * 0.05);
  var y = TREE_BASE_Y + 1.15 + t * (TREE_H - 1.15)
        - 0.52 * (0.7 + 0.3 * Math.sin(l * 2.3)) + (Math.random() - 0.5) * 0.16;
  if (hem) y -= 0.04 + Math.random() * 0.16;
  if (t < 0.20) y -= (0.20 - t) * 1.15;
  return [Math.cos(ang) * rad + tipLeanAt(t), y, Math.sin(ang) * rad];
}
makeGlowLayer(RIM_COUNT, dustTex, 1.6, 1.6, function(n){
  var hem = n >= RIM_COUNT * 0.55;
  var p = sampleRimPoint(hem);
  var r = Math.random();
  if (r < 0.62) tmpC2.setHex(0xA8D95E);
  else if (r < 0.85) tmpC2.setHex(0x7FC94F);
  else tmpC2.setHex(0xF0C75E);
  tmpC2.multiplyScalar(1.55 + Math.random() * 0.75);
  if (r < 0.62) tmpAlt2.setHex(0xFFD9E8);
  else if (r < 0.85) tmpAlt2.setHex(0xF6C6DA);
  else tmpAlt2.setHex(0xFBF3F6);
  tmpAlt2.multiplyScalar(1.15 + Math.random() * 0.5);
  return { p:p, c:tmpC2, cAlt:tmpAlt2,
           s: hem ? 1.3 + Math.random() * 1.15 : 1.15 + Math.random() * 1.05 };
});

/* ---------- volume fog: two layers of big, faint grains inside the tiers.
   Classic reads as deep green-gold mist; pink mist keeps its blue-violet
   nebula. Kept far below the surface highlights so layers stay readable. */
makeGlowLayer(Math.round(500*Q_TREE), haloTex, 0.55, 1.0, function(){
  var p = sampleTreePoint(0.35);
  var r = Math.random();
  if (r < 0.4) tmpAlt2.setHex(0x7a4a66); else if (r < 0.7) tmpAlt2.setHex(0x5f3a5e);
  else tmpAlt2.setHex(0x8a5570);
  tmpAlt2.multiplyScalar(0.10 + Math.random()*0.12);
  if (r < 0.55) tmpC2.setHex(0x14532D); else if (r < 0.82) tmpC2.setHex(0x8a6a1e); else tmpC2.setHex(0x1A6B3C);
  tmpC2.multiplyScalar(0.16 + Math.random()*0.16);
  return { p:p, c:tmpC2, cAlt:tmpAlt2, s:7 + Math.random()*6.5 };
});
makeGlowLayer(Math.round(700*Q_TREE), dustTex, 0.8, 1.0, function(){
  var p = sampleTreePoint(0.62);
  var r = Math.random();
  if (r < 0.4) tmpAlt2.setHex(0xF6C6DA); else if (r < 0.7) tmpAlt2.setHex(0xFBDCE9);
  else tmpAlt2.setHex(0xFBF3F6);
  tmpAlt2.multiplyScalar(0.13 + Math.random()*0.15);
  if (r < 0.5) tmpC2.setHex(0x1A6B3C); else if (r < 0.8) tmpC2.setHex(0xD4A24A); else tmpC2.setHex(0x14532D);
  tmpC2.multiplyScalar(0.16 + Math.random()*0.18);
  return { p:p, c:tmpC2, cAlt:tmpAlt2, s:3.2 + Math.random()*3.2 };
});


/* ================= pink-theme body: fine glitter dust =================
   The pink tree's own flesh — 15,000 desktop / 9,500 coarse powder-fine
   grains (aSize 0.55-2.6, about 1-4 px at home distance) filling the
   same layered pine silhouette (tier notches, drooping hems, fluff
   spill) the classic theme builds from needle clusters. Additive
   blending fuses them into one glowing fleece: near-white-hot at the
   heart, pink through the body, feathered at the rim. Pink + white
   carry the tree; violet and mint are iridescent flecks only, 4% each.
   Every grain glints on its own frequency and phase (crushed-diamond
   sparkle, never a whole-layer pulse). Pink theme only — the classic
   theme never draws this layer. Morphs with the tree into the galaxy
   and heart forms exactly like the other layers. */
var PINK_DUST_COUNT = COARSE ? 9500 : 15000;
var PINK_DUST_COLS = [0xF6C6DA, 0xF2A9C6, 0xFBDCE9, 0xE88BB4, 0xF9DCE8].map(function(h){ return new THREE.Color(h); });
var pdPos = new Float32Array(PINK_DUST_COUNT*3), pdScat = new Float32Array(PINK_DUST_COUNT*3),
    pdHrt = new Float32Array(PINK_DUST_COUNT*3), pdCol = new Float32Array(PINK_DUST_COUNT*3),
    pdColAlt = new Float32Array(PINK_DUST_COUNT*3),
    pdSize = new Float32Array(PINK_DUST_COUNT), pdPhase = new Float32Array(PINK_DUST_COUNT);
for (var pdi=0; pdi<PINK_DUST_COUNT; pdi++){
  var pdRoll = Math.random();
  var pdP = sampleTreePoint(pdRoll < 0.35 ? 0.06 : (pdRoll < 0.85 ? 0.88 : 1.0));
  if (pdRoll < 0.35 && Math.random() < 0.18){ pdP[0] *= 0.45; pdP[2] *= 0.45; }
  pdPos[pdi*3]=pdP[0]; pdPos[pdi*3+1]=pdP[1]; pdPos[pdi*3+2]=pdP[2];
  var pdS = sampleScatterPoint();
  pdScat[pdi*3]=pdS[0]; pdScat[pdi*3+1]=pdS[1]; pdScat[pdi*3+2]=pdS[2];
  var pdH = sampleHeartPoint();
  pdHrt[pdi*3]=pdH[0]; pdHrt[pdi*3+1]=pdH[1]; pdHrt[pdi*3+2]=pdH[2];
  var pdT = Math.max(0, Math.min(1, (pdP[1] - (TREE_BASE_Y + 1.15)) / (TREE_H - 1.15)));
  var pdDx = pdP[0] - tipLeanAt(pdT);
  var pdFrac = Math.sqrt(pdDx*pdDx + pdP[2]*pdP[2]) / Math.max(0.2, treeRadiusAt(pdT));
  var pdTu = (pdT * LAYERS) % 1;
  var pdShade = 1.3 - 0.6 * pdTu;
  if (pdTu > 0.78) pdShade *= 1 - (pdTu - 0.78) * 2.6;
  var pdAccent = Math.random(), pdBright;
  if (pdAccent < 0.04) tmpC.setHex(0xC4A6FF);
  else if (pdAccent < 0.08) tmpC.setHex(0xB9F2CD);
  else if (pdFrac < 0.34) tmpC.copy(PINK_DUST_COLS[pdi % PINK_DUST_COLS.length]).lerp(C_HOT, 0.58);
  else if (pdFrac < 0.72) tmpC.copy(PINK_DUST_COLS[Math.floor(Math.random()*PINK_DUST_COLS.length)]);
  else tmpC.setHex(Math.random() < 0.6 ? 0xF2A9C6 : 0xE88BB4);
  if (pdFrac < 0.34) pdBright = 0.95 + Math.random()*0.35;
  else if (pdFrac < 0.72) pdBright = 1.05 + Math.random()*0.45;
  else pdBright = (0.95 + Math.random()*0.4) * Math.max(0.38, 1 - (pdFrac - 0.78) * 1.5);
  tmpC.multiplyScalar(pdBright * pdShade);
  pdCol[pdi*3]=tmpC.r; pdCol[pdi*3+1]=tmpC.g; pdCol[pdi*3+2]=tmpC.b;
  pdColAlt[pdi*3]=tmpC.r; pdColAlt[pdi*3+1]=tmpC.g; pdColAlt[pdi*3+2]=tmpC.b;
  pdSize[pdi] = (Math.random() < 0.15 ? 1.6 + Math.random()*1.0 : 0.55 + Math.random()*0.95)
              * (pdFrac >= 0.72 ? 0.85 : 1);
  pdPhase[pdi] = Math.random()*Math.PI*2;
}
var pdGeo = new THREE.BufferGeometry();
pdGeo.setAttribute('position', new THREE.BufferAttribute(pdPos,3));
pdGeo.setAttribute('aScatter', new THREE.BufferAttribute(pdScat,3));
pdGeo.setAttribute('aHeart', new THREE.BufferAttribute(pdHrt,3));
pdGeo.setAttribute('aColor', new THREE.BufferAttribute(pdCol,3));
pdGeo.setAttribute('aColorAlt', new THREE.BufferAttribute(pdColAlt,3));
pdGeo.setAttribute('aSize', new THREE.BufferAttribute(pdSize,1));
pdGeo.setAttribute('aPhase', new THREE.BufferAttribute(pdPhase,1));
var pinkDustUniforms = { uTime:{value:0}, uMorph:{value:0}, uTex:{value:dustTex}, uDim:{value:1},
  uBurst:{value:0}, uBreathe:{value:1}, uHeart:{value:0}, uGrow:{value:-0.05},
  uHeadY:{value:-999}, uHeadBoost:{value:0}, uTheme:{value:1}, uNebulaDim:{value:1}, uSilver:{value:0} };
var pinkDustPoints = new THREE.Points(pdGeo, new THREE.ShaderMaterial({
  uniforms: pinkDustUniforms,
  transparent: true, depthWrite:false, blending:THREE.AdditiveBlending,
  vertexShader: [
    'attribute vec3 aScatter; attribute vec3 aHeart; attribute vec3 aColor; attribute vec3 aColorAlt; attribute float aSize; attribute float aPhase;',
    'uniform float uTime; uniform float uMorph; uniform float uBurst; uniform float uBreathe; uniform float uHeart; uniform float uGrow; uniform float uHeadY; uniform float uHeadBoost; uniform float uTheme; uniform float uNebulaDim; uniform float uSilver;',
    'varying vec3 vColor; varying float vTw;',
    'void main(){',
    SWIRL_GLSL,
    GROW_GLSL,
    '  float glintSp = 3.0 + fract(aPhase*0.37)*5.5;',
    '  float glint = pow(max(sin(uTime*glintSp + aPhase*13.7), 0.0), 10.0);',
    '  vTw = (0.62 + 0.18*sin(uTime*1.7 + aPhase*3.1) + glint*0.9) * uBreathe * gVis;',
    '  vColor = aColor * (1.0 + hBoost * 0.7) + vec3(1.0, 0.82, 0.9) * gFront * 0.5;',
    NEBULA_GLSL,
    '  vec4 mv = modelViewMatrix * vec4(p,1.0);',
    '  gl_PointSize = max(0.9, aSize * (0.85 + 0.3*glint) * (30.0 / -mv.z));',
    '  gl_Position = projectionMatrix * mv;',
    '}'
  ].join('\n'),
  fragmentShader: [
    'uniform sampler2D uTex; uniform float uDim;',
    'varying vec3 vColor; varying float vTw;',
    'void main(){',
    '  vec4 t = texture2D(uTex, gl_PointCoord);',
    '  gl_FragColor = vec4(vColor * uDim * 0.52, 1.0) * t * vTw;',
    '}'
  ].join('\n')
}));
pinkDustPoints.frustumCulled = false;
pinkDustPoints.renderOrder = 4;
pinkDustPoints.visible = false;
treeGroup.add(pinkDustPoints);
extraMats.push(pinkDustUniforms);

/* ---------- galaxy disc: a flat spiral star-river the tree sits in ----------
   Thousands of dust grains laid out in three spiral arms (galaxy seen from
   above), rotating slowly and continuously. The disc is NOT there at load:
   it is the product of the opening explosion. A shader morph (uBurst)
   starts every grain at the disc centre, sprays it outward on an arc with
   a spiral twist, and lets it settle ("gravity") into its disc slot — the
   same particle budget, no extra explosion system. Colours are the full
   spectrum (gold still leads, joined by pink / violet / blue / green),
   the disc is wider and brighter than the old gold pool for sheer scale. */
var GALAXY_COUNT = Math.round(6500*Q_DISC);
var galPos = new Float32Array(GALAXY_COUNT*3), galCol = new Float32Array(GALAXY_COUNT*3), galColAlt = new Float32Array(GALAXY_COUNT*3),
    galSeed = new Float32Array(GALAXY_COUNT), galSize = new Float32Array(GALAXY_COUNT);
for (var gi=0; gi<GALAXY_COUNT; gi++){
  var roll = Math.random(), gr2, gAng;
  if (roll < 0.68){
    var arm = Math.random() < 0.5 ? 0 : 1;
    gr2 = 0.8 + Math.pow(Math.random(), 0.74) * 11.6;
    gAng = arm * Math.PI + gr2 * 0.5 + (Math.random()+Math.random()-1) * (0.34 / (0.6 + gr2 * 0.2));
  } else if (roll < 0.88){
    gr2 = Math.pow(Math.random(), 1.7) * 2.6;
    gAng = Math.random() * Math.PI * 2;
  } else {
    gr2 = 7.5 + Math.random() * 5.6;
    gAng = Math.random() * Math.PI * 2;
  }
  galPos[gi*3]   = Math.cos(gAng) * gr2;
  galPos[gi*3+1] = GROUND_Y + 0.03 + Math.random()*0.07;
  galPos[gi*3+2] = Math.sin(gAng) * gr2;
  var gpick2 = Math.random();
  if (gpick2 < 0.5) tmpC2.setHex(0xF6C6DA); else if (gpick2 < 0.78) tmpC2.setHex(0xFBF3F6);
  else if (gpick2 < 0.93) tmpC2.setHex(0xF2A9C6); else tmpC2.setHex(0xC4A6FF);
  tmpC2.multiplyScalar((gr2 < 2.4 ? 0.7 : 0.34) + Math.random()*0.26);
  galColAlt[gi*3]=tmpC2.r; galColAlt[gi*3+1]=tmpC2.g; galColAlt[gi*3+2]=tmpC2.b;
  /* classic disc: warm gold river, brightness held well under the tree */
  var gc2 = Math.random();
  if (gc2 < 0.55) tmpC2.setHex(0xD4A24A); else if (gc2 < 0.78) tmpC2.setHex(0xF0C75E);
  else if (gc2 < 0.9) tmpC2.setHex(0xFFE9A8); else if (gc2 < 0.96) tmpC2.setHex(0x1A6B3C); else tmpC2.setHex(0xC0272D);
  tmpC2.multiplyScalar((gr2 < 2.4 ? 0.9 : 0.45) + Math.random()*0.32);
  galCol[gi*3]=tmpC2.r; galCol[gi*3+1]=tmpC2.g; galCol[gi*3+2]=tmpC2.b;
  galSeed[gi] = Math.random();
  galSize[gi] = Math.random() > 0.97 ? 1.7 + Math.random()*0.6 : 0.7 + Math.random()*0.9;
}
var galGeo = new THREE.BufferGeometry();
galGeo.setAttribute('position', new THREE.BufferAttribute(galPos,3));
galGeo.setAttribute('aColor', new THREE.BufferAttribute(galCol,3));
galGeo.setAttribute('aColorAlt', new THREE.BufferAttribute(galColAlt,3));
galGeo.setAttribute('aSeed', new THREE.BufferAttribute(galSeed,1));
galGeo.setAttribute('aSize', new THREE.BufferAttribute(galSize,1));
var galUniforms = { uTime:{value:0}, uTex:{value:dustTex}, uBurst:{value:0}, uTheme:{value:0} };
var galaxyGroup = new THREE.Group();
var galaxyDisc = new THREE.Points(galGeo, new THREE.ShaderMaterial({
  uniforms: galUniforms,
  transparent: true, depthWrite:false, blending: THREE.AdditiveBlending,
  vertexShader: [
    'attribute vec3 aColor; attribute vec3 aColorAlt; attribute float aSeed; attribute float aSize;',
    'uniform float uTime; uniform float uBurst; uniform float uTheme;',
    'varying vec3 vColor; varying float vTw;',
    'void main(){',
    '  float delay = aSeed * 0.38;',
    '  float lp = clamp((uBurst - delay) / (1.0 - delay), 0.0, 1.0);',
    '  float e = 1.0 - pow(1.0 - lp, 3.0);',
    '  float rad = length(position.xz);',
    '  float twA = (1.0 - e) * (1.2 + aSeed * 1.7);',
    '  float twC = cos(twA), twS = sin(twA);',
    '  vec3 p = position;',
    '  p.xz = mat2(twC, -twS, twS, twC) * p.xz;',
    '  p.xz *= e * (1.0 + 0.20 * sin(e * 3.14159));',
    '  p.y = mix(-5.5, position.y, e) + sin(e * 3.14159) * (0.8 + aSeed * 1.8) * min(rad / 6.0, 1.0);',
    '  float fade = smoothstep(0.0, 0.10, lp);',
    '  vec3 hsh = vec3(sin(uTime*0.5 + aSeed*39.0), sin(uTime*0.5 + aSeed*39.0 + 2.094), sin(uTime*0.5 + aSeed*39.0 + 4.188));',
    '  vColor = mix(aColor, aColorAlt, uTheme) * (1.0 + 0.14 * hsh);',
    '  vTw = (0.72 + 0.28 * sin(uTime * (1.5 + fract(aSeed*7.0)*2.0) + aSeed*40.0)) * fade * (1.0 - smoothstep(9.0, 13.5, rad) * 0.72);',
    '  vec4 mv = modelViewMatrix * vec4(p, 1.0);',
    '  gl_PointSize = max(0.9, aSize * (0.55 + 0.45 * e) * (30.0 / -mv.z));',
    '  gl_Position = projectionMatrix * mv;',
    '}'
  ].join('\n'),
  fragmentShader: [
    'uniform sampler2D uTex;',
    'varying vec3 vColor; varying float vTw;',
    'void main(){',
    '  vec4 t = texture2D(uTex, gl_PointCoord);',
    '  gl_FragColor = vec4(vColor * 0.24, 1.0) * t * vTw;',
    '}'
  ].join('\n')
}));
galaxyDisc.frustumCulled = false;
galaxyDisc.renderOrder = 1;
galaxyGroup.add(galaxyDisc);
scene.add(galaxyGroup);

/* ---------- warm dust ring swirling at the base ---------- */
var DUST_COUNT = Math.round(200*Q_DISC);
var dustPos = new Float32Array(DUST_COUNT*3), dustCol = new Float32Array(DUST_COUNT*3),
    dustColAlt = new Float32Array(DUST_COUNT*3), dustPha = new Float32Array(DUST_COUNT);
for (var di=0; di<DUST_COUNT; di++){
  var da = Math.random()*Math.PI*2, dr = 4.4 + Math.random()*5.2;
  dustPos[di*3] = Math.cos(da)*dr;
  dustPos[di*3+1] = GROUND_Y + 0.15 + Math.random()*1.1;
  dustPos[di*3+2] = Math.sin(da)*dr;
  tmpC2.copy(Math.random()<0.75 ? C_GOLD2 : C_WARM).multiplyScalar(0.55 + Math.random()*0.5);
  dustCol[di*3]=tmpC2.r; dustCol[di*3+1]=tmpC2.g; dustCol[di*3+2]=tmpC2.b;
  tmpC2.setHex(Math.random()<0.7 ? 0xF6C6DA : 0xFBF3F6).multiplyScalar(0.5 + Math.random()*0.45);
  dustColAlt[di*3]=tmpC2.r; dustColAlt[di*3+1]=tmpC2.g; dustColAlt[di*3+2]=tmpC2.b;
  dustPha[di] = Math.random()*Math.PI*2;
}
var dustGeo = new THREE.BufferGeometry();
dustGeo.setAttribute('position', new THREE.BufferAttribute(dustPos,3));
var dustColAttr = new THREE.BufferAttribute(dustCol,3);
var dustColAltAttr = new THREE.BufferAttribute(dustColAlt,3);
dustGeo.setAttribute('color', dustColAltAttr);
var dustRing = new THREE.Points(dustGeo, new THREE.PointsMaterial({
  map:softTex, size:0.22, vertexColors:true, transparent:true, opacity:0.3,
  depthWrite:false, blending:THREE.AdditiveBlending, sizeAttenuation:true
}));
dustRing.frustumCulled = false;
treeGroup.add(dustRing);

/* ================= spiral light ribbons + halo rings ================= */
var ribbonGroup = new THREE.Group();
treeGroup.add(ribbonGroup);

function helixCurve(phase, rOff){
  var pts = [];
  var turns = 4.2, steps = 240;
  for (var i=0;i<=steps;i++){
    var t = i/steps;
    var y = TREE_BASE_Y + 1.25 + t*(TREE_H-1.4);
    var r = treeRadiusAt(t) + 0.34 + rOff;
    var a = phase + t * Math.PI * 2 * turns;
    pts.push(new THREE.Vector3(Math.cos(a)*r + tipLeanAt(t), y, Math.sin(a)*r));
  }
  return new THREE.CatmullRomCurve3(pts);
}
/* THE ribbon — light dust, never a solid tube. In the reference video the
   band is quite literally light grains dragged along a spiral, so it is
   built the same way here: ~4.6k tiny grains scattered across a band face
   that follows the very helix the intro light flies (helixCurve phase 0,
   hugging the tree surface), the band wide at the base and narrowing
   toward the tip. Soft-falloff dust texture + additive blending, warm
   white blushing pink, only about one step brighter than the tree's own
   surface — never a hard pure-white solid. Being transparent light dust
   it occludes nothing: tree grains shine straight through it. Each grain
   twinkles gently, drifts a hair along the path direction, and a slow
   brightness wave travels up the band so the whole ribbon feels like it
   is flowing. A second pass over the SAME geometry with the wide halo
   texture at very low opacity is the only under-glow. The intro reveal
   is a shader uniform (uProgress): grains past the wrap front stay dark,
   so the band still "wraps" onto the tree progressively. */
var RIBBON_COUNT = Math.round(2200 * Q_TREE);
var ribCurve = helixCurve(0, 0.24);
var ribPos = new Float32Array(RIBBON_COUNT*3);
var ribCol = new Float32Array(RIBBON_COUNT*3);
var ribColAlt = new Float32Array(RIBBON_COUNT*3);
var ribSize = new Float32Array(RIBBON_COUNT);
var ribPhase = new Float32Array(RIBBON_COUNT);
var ribU = new Float32Array(RIBBON_COUNT);
var ribTan = new Float32Array(RIBBON_COUNT*3);
var ribC = new THREE.Color();
for (var ri=0; ri<RIBBON_COUNT; ri++){
  var ru = Math.pow(Math.random(), 0.92);
  var rp = ribCurve.getPointAt(ru);
  var rt = ribCurve.getTangentAt(ru);
  /* band face axes: roughly radial-out and roughly across, both kept
     perpendicular to the path direction */
  var ax1 = new THREE.Vector3(rp.x, 0, rp.z);
  if (ax1.lengthSq() < 0.0001) ax1.set(1, 0, 0);
  ax1.normalize();
  ax1.addScaledVector(rt, -ax1.dot(rt)).normalize();
  var ax2 = new THREE.Vector3().crossVectors(rt, ax1).normalize();
  var bandW = 0.42 * (1 - ru) + 0.16 * ru;   /* one fine spiral string, wide low, narrow high */
  var across = (Math.random() + Math.random() - 1) * bandW * 0.5;
  var lift = (Math.random() + Math.random() - 1) * bandW * 0.16;
  ribPos[ri*3]   = rp.x + ax1.x*across + ax2.x*lift;
  ribPos[ri*3+1] = rp.y + ax1.y*across + ax2.y*lift;
  ribPos[ri*3+2] = rp.z + ax1.z*across + ax2.z*lift;
  ribTan[ri*3]=rt.x; ribTan[ri*3+1]=rt.y; ribTan[ri*3+2]=rt.z;
  var rpick = Math.random();
  if (rpick < 0.45) ribC.setHex(0xFBF3F6); else if (rpick < 0.75) ribC.setHex(0xF6C6DA);
  else if (rpick < 0.9) ribC.setHex(0xFBDCE9); else ribC.setHex(0xF2A9C6);
  ribC.multiplyScalar(1.5 + Math.random()*0.4);
  ribColAlt[ri*3]=ribC.r; ribColAlt[ri*3+1]=ribC.g; ribColAlt[ri*3+2]=ribC.b;
  if (rpick < 0.5) ribC.setHex(0xF0C75E); else if (rpick < 0.8) ribC.setHex(0xD4A24A); else ribC.setHex(0xFFE9A8);
  ribC.multiplyScalar(1.0 + Math.random()*0.35);
  ribCol[ri*3]=ribC.r; ribCol[ri*3+1]=ribC.g; ribCol[ri*3+2]=ribC.b;
  ribSize[ri] = 2.1 + Math.random()*1.2;
  ribPhase[ri] = Math.random()*Math.PI*2;
  ribU[ri] = ru;
}
var ribGeo = new THREE.BufferGeometry();
ribGeo.setAttribute('position', new THREE.BufferAttribute(ribPos,3));
ribGeo.setAttribute('aColor', new THREE.BufferAttribute(ribCol,3));
ribGeo.setAttribute('aColorAlt', new THREE.BufferAttribute(ribColAlt,3));
ribGeo.setAttribute('aSize', new THREE.BufferAttribute(ribSize,1));
ribGeo.setAttribute('aPhase', new THREE.BufferAttribute(ribPhase,1));
ribGeo.setAttribute('aU', new THREE.BufferAttribute(ribU,1));
ribGeo.setAttribute('aTan', new THREE.BufferAttribute(ribTan,3));
var RIBBON_VERT = [
  'attribute vec3 aColor; attribute vec3 aColorAlt; attribute float aSize; attribute float aPhase; attribute float aU; attribute vec3 aTan;',
  'uniform float uTime; uniform float uProgress; uniform float uSizeMul; uniform float uTheme; uniform float uIgnite;',
  'varying vec3 vColor; varying float vA;',
  'void main(){',
  '  vec3 p = position + aTan * (0.09 * sin(uTime*0.5 + aPhase));',
  '  float tw = 0.78 + 0.22 * sin(uTime*(1.1 + fract(aPhase*0.37)*1.5) + aPhase*3.1);',
  '  float wave = 0.84 + 0.16 * sin(aU*44.0 - uTime*1.7);',
  '  float vis = 1.0 - smoothstep(uProgress - 0.05, uProgress, aU);',
  '  float lit = 1.0 - smoothstep(uIgnite - 0.02, uIgnite + 0.015, aU);',
  '  float head = exp(-abs(aU - uIgnite) * 26.0) * step(0.001, uIgnite) * (1.0 - step(0.999, uIgnite));',
  '  vA = tw * wave * vis * mix(0.14, 1.0, lit) * (1.0 + head * 1.6) * mix(1.0, 1.3, uTheme);',
  '  vColor = mix(aColor, aColorAlt, uTheme);',
  '  vec4 mv = modelViewMatrix * vec4(p,1.0);',
  '  gl_PointSize = max(0.9, aSize * uSizeMul * (0.8 + 0.2*tw) * (30.0 / -mv.z));',
  '  gl_Position = projectionMatrix * mv;',
  '}'
].join('\n');
var RIBBON_FRAG = [
  'uniform sampler2D uTex; uniform float uDim;',
  'varying vec3 vColor; varying float vA;',
  'void main(){',
  '  vec4 t = texture2D(uTex, gl_PointCoord);',
  '  gl_FragColor = vec4(vColor * uDim * 0.8, 1.0) * t * vA;',
  '}'
].join('\n');
var ribbonUniforms = { uTime:{value:0}, uTex:{value:dustTex}, uDim:{value:1}, uProgress:{value:0}, uSizeMul:{value:1}, uTheme:{value:0}, uIgnite:{value:0} };
var ribbonMat = new THREE.ShaderMaterial({
  uniforms: ribbonUniforms,
  transparent: true, depthWrite:false, blending: THREE.AdditiveBlending,
  vertexShader: RIBBON_VERT, fragmentShader: RIBBON_FRAG
});
var ribbonPoints = new THREE.Points(ribGeo, ribbonMat);
ribbonPoints.frustumCulled = false;
ribbonPoints.renderOrder = 5;
ribbonGroup.add(ribbonPoints);
/* the one permitted second layer: same grains, ~3.4x sprite, wide halo
   texture, opacity held very low — a breath of glow around the band */
var ribbonHaloUniforms = { uTime:{value:0}, uTex:{value:haloTex}, uDim:{value:0.16}, uProgress:{value:0}, uSizeMul:{value:3.4}, uTheme:{value:0}, uIgnite:{value:0} };
var ribbonHaloMat = new THREE.ShaderMaterial({
  uniforms: ribbonHaloUniforms,
  transparent: true, depthWrite:false, blending: THREE.AdditiveBlending,
  vertexShader: RIBBON_VERT, fragmentShader: RIBBON_FRAG
});
var ribbonHalo = new THREE.Points(ribGeo, ribbonHaloMat);
ribbonHalo.frustumCulled = false;
ribbonHalo.renderOrder = 4;
ribbonGroup.add(ribbonHalo);
var ribReflMat = ribbonMat.clone();
var ribReflection = new THREE.Points(ribGeo, ribReflMat);
ribReflection.frustumCulled = false;
ribReflection.renderOrder = 1;
reflGroup.add(ribReflection);
var ribHaloReflMat = ribbonHaloMat.clone();
var ribHaloReflection = new THREE.Points(ribGeo, ribHaloReflMat);
ribHaloReflection.frustumCulled = false;
ribHaloReflection.renderOrder = 1;
reflGroup.add(ribHaloReflection);
var RIBBON_ALL = [
  { u: ribbonUniforms, dimK: 1 },
  { u: ribbonHaloUniforms, dimK: 0.055 }
];
var ribbonProgVal = 0;
function setRibbonProgress(pr){
  ribbonProgVal = Math.max(0, Math.min(1, pr));
  var v = ribbonProgVal * 1.06;
  RIBBON_ALL.forEach(function(rec){ rec.u.uProgress.value = v; });
}
var stringIgniteVal = 0;
function setStringIgnite(v){
  var iv = Math.max(0, Math.min(1, v)) * 1.04;
  stringIgniteVal = iv;
  RIBBON_ALL.forEach(function(rec){ rec.u.uIgnite.value = iv; });
}
setRibbonProgress(0);

/* ---------- treetop: a sparkling heart gathered from stardust ----------
   Both themes wear the heart — the gold five-point star is gone. The
   parametric curve gives an accurate heart (top notch, bottom point);
   grains sit dense on the outline with a filled interior, in three
   size tiers, breathing with a slow pulse. A sparse stardust ring
   rings it. This is the tree's single first focus and the last thing
   lit in the entrance. */
var heartGroup = new THREE.Group();
var HEART_COUNT = Math.round(950*Q_TREE);
var heartPos = new Float32Array(HEART_COUNT*3), heartCol = new Float32Array(HEART_COUNT*3),
    heartColAlt = new Float32Array(HEART_COUNT*3),
    heartSize = new Float32Array(HEART_COUNT), heartPhase = new Float32Array(HEART_COUNT);
function heartXY(u){
  var x = 16*Math.pow(Math.sin(u),3);
  var y = 13*Math.cos(u) - 5*Math.cos(2*u) - 2*Math.cos(3*u) - Math.cos(4*u);
  return [x, y];
}
function starPoint(u, out){
  /* five-point star outline: radius alternates outer/inner at the ten
     vertices, one vertex pointing straight up */
  var seg = Math.floor(u * 10) % 10;
  var f = (u * 10) - Math.floor(u * 10);
  var a0 = seg * Math.PI / 5 + Math.PI / 2, a1 = (seg + 1) * Math.PI / 5 + Math.PI / 2;
  var r0 = (seg % 2 === 0) ? 1.18 : 0.52, r1 = ((seg + 1) % 2 === 0) ? 1.18 : 0.52;
  out[0] = Math.cos(a0) * r0 + (Math.cos(a1) * r1 - Math.cos(a0) * r0) * f;
  out[1] = Math.sin(a0) * r0 + (Math.sin(a1) * r1 - Math.sin(a0) * r0) * f;
  return out;
}
var starTmp = [0, 0];
for (var hi=0; hi<HEART_COUNT; hi++){
  var hu = Math.random()*Math.PI*2;
  var onOutline = Math.random() < 0.66;
  var hs = onOutline ? 0.90 + Math.random()*0.10 : Math.sqrt(Math.random())*0.92;
  starPoint(hu / (Math.PI*2), starTmp);
  heartPos[hi*3]   = starTmp[0] * hs;
  heartPos[hi*3+1] = starTmp[1] * hs;
  heartPos[hi*3+2] = (Math.random()-0.5) * 0.20 * (1 - hs*0.5);
  var hr = Math.random();
  if (hr < 0.5) tmpC2.setHex(0xEAF6FF);
  else if (hr < 0.8) tmpC2.setHex(0xBFE0FF);
  else tmpC2.setHex(0xFFE9A8);
  tmpC2.multiplyScalar(1.55 + Math.random()*0.7);
  heartCol[hi*3]=tmpC2.r; heartCol[hi*3+1]=tmpC2.g; heartCol[hi*3+2]=tmpC2.b;
  heartColAlt[hi*3]=tmpC2.r; heartColAlt[hi*3+1]=tmpC2.g; heartColAlt[hi*3+2]=tmpC2.b;
  var tier = Math.random();
  heartSize[hi] = tier < 0.5 ? 1.6 + Math.random()*0.8 : (tier < 0.85 ? 2.6 + Math.random()*1.0 : 4.1 + Math.random()*1.4);
  heartPhase[hi] = Math.random()*Math.PI*2;
}
var heartGeo = new THREE.BufferGeometry();
heartGeo.setAttribute('position', new THREE.BufferAttribute(heartPos,3));
heartGeo.setAttribute('aColor', new THREE.BufferAttribute(heartCol,3));
heartGeo.setAttribute('aColorAlt', new THREE.BufferAttribute(heartColAlt,3));
heartGeo.setAttribute('aSize', new THREE.BufferAttribute(heartSize,1));
heartGeo.setAttribute('aPhase', new THREE.BufferAttribute(heartPhase,1));
var heartUniforms = { uTime:{value:0}, uTex:{value:dustTex}, uFlash:{value:0}, uTheme:{value:0} };
var heartMat = new THREE.ShaderMaterial({
  uniforms: heartUniforms, transparent:true, depthWrite:false, blending:THREE.AdditiveBlending,
  vertexShader: [
    'attribute vec3 aColor; attribute vec3 aColorAlt; attribute float aSize; attribute float aPhase;',
    'uniform float uTime; uniform float uFlash; uniform float uTheme;',
    'varying vec3 vColor; varying float vTw;',
    'void main(){',
    '  vColor = mix(aColor, aColorAlt, uTheme);',
    '  vTw = (0.72 + 0.28*sin(uTime*5.2 + aPhase*5.3)) * (1.0 + uFlash*1.7);',
    '  vec3 p = position;',
    '  p.x += sin(uTime*1.3 + aPhase)*0.018;',
    '  p.y += cos(uTime*1.1 + aPhase*1.7)*0.018;',
    '  vec4 mv = modelViewMatrix * vec4(p,1.0);',
    '  gl_PointSize = max(1.0, aSize * vTw * (30.0 / -mv.z));',
    '  gl_Position = projectionMatrix * mv;',
    '}'
  ].join('\n'),
  fragmentShader: [
    'uniform sampler2D uTex;',
    'varying vec3 vColor; varying float vTw;',
    'void main(){',
    '  vec4 t = texture2D(uTex, gl_PointCoord);',
    '  gl_FragColor = vec4(vColor * 0.95, 1.0) * t * vTw;',
    '}'
  ].join('\n')
});
var heartPoints = new THREE.Points(heartGeo, heartMat);
heartPoints.frustumCulled = false;
heartPoints.renderOrder = 6;
heartGroup.add(heartPoints);
var heartGlow = new THREE.Sprite(new THREE.SpriteMaterial({
  map: makeSprite('rgba(255,224,160,1)','rgba(212,162,74,.5)'),
  color:0xF0C75E, transparent:true, opacity:0.5, depthWrite:false, blending:THREE.AdditiveBlending
}));
heartGlow.scale.set(2.7,2.7,1);
heartGroup.add(heartGlow);
/* the topper star carries a four-point flare so it reads as a STAR
   from across the room, not a blob of light */
var topperCross = new THREE.Sprite(new THREE.SpriteMaterial({
  map: crossTex, color:0xEAF6FF, transparent:true, opacity:0.85,
  depthWrite:false, blending:THREE.AdditiveBlending
}));
topperCross.scale.set(3.1, 3.1, 1);
heartGroup.add(topperCross);
/* sparse stardust ring slowly ringing the heart */
var HEART_RING_N = 90;
var heartRingPos = new Float32Array(HEART_RING_N*3);
for (var hri=0; hri<HEART_RING_N; hri++){
  var hra = hri / HEART_RING_N * Math.PI * 2;
  var hrr = 1.42 + (Math.random()-0.5)*0.12;
  heartRingPos[hri*3] = Math.cos(hra)*hrr;
  heartRingPos[hri*3+1] = Math.sin(hra)*hrr*0.86;
  heartRingPos[hri*3+2] = Math.sin(hra)*hrr*0.3;
}
var heartRingGeo = new THREE.BufferGeometry();
heartRingGeo.setAttribute('position', new THREE.BufferAttribute(heartRingPos,3));
var heartDustRing = new THREE.Points(heartRingGeo, new THREE.PointsMaterial({
  map:dustTex, color:0xF0C75E, size:0.07, transparent:true, opacity:0.45,
  depthWrite:false, blending:THREE.AdditiveBlending, sizeAttenuation:true
}));
heartDustRing.frustumCulled = false;
heartDustRing.renderOrder = 6;
heartGroup.add(heartDustRing);
heartGroup.position.set(tipLeanAt(1), TREE_BASE_Y + TREE_H + 0.62, 0);
heartGroup.scale.setScalar(0.001);
treeGroup.add(heartGroup);

/* ---------- the treetop planet: during the intro the ornament first
   condenses as a glowing planet (a bright ball wrapped in a blue-violet
   halo), then gathers itself into the pink heart — the planet-to-topper
   beat from the nebula video. Intro-only: it hands over to the heart and
   is never seen in the steady state. ---------- */
var planetGroup = new THREE.Group();
var planetHalo = new THREE.Sprite(new THREE.SpriteMaterial({
  map: makeSprite('rgba(170,160,255,1)','rgba(110,90,230,.5)'),
  color:0x8a7aff, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
planetHalo.scale.set(4.4,4.4,1);
planetGroup.add(planetHalo);
var planetCore = new THREE.Sprite(new THREE.SpriteMaterial({
  map: ballTex, color:0xdfe4ff, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
planetCore.scale.set(1.6,1.6,1);
planetGroup.add(planetCore);
planetGroup.position.copy(heartGroup.position);
planetGroup.visible = false;
treeGroup.add(planetGroup);

/* the blue heart of the spiral galaxy, swelling in as the arms form */
var nebulaCore = new THREE.Sprite(new THREE.SpriteMaterial({
  map: makeSprite('rgba(255,240,205,1)','rgba(212,162,74,.5)'),
  color:0xF0C75E, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
nebulaCore.position.set(0, GALAXY_CY, -0.6);
nebulaCore.scale.set(4.6, 4.6, 1);
treeGroup.add(nebulaCore);

/* ---------- faint warm heart-glow at the disc centre, under the tree ---------- */
var glowTex = makeSprite('rgba(255,195,175,.9)','rgba(255,120,175,.4)');
var ground = new THREE.Mesh(
  new THREE.CircleGeometry(7.3, 48),
  new THREE.MeshBasicMaterial({ map:glowTex, transparent:true, opacity:0.16, depthWrite:false, blending:THREE.AdditiveBlending })
);
ground.rotation.x = -Math.PI/2; ground.position.y = GROUND_Y - 0.02;
treeGroup.add(ground);
/* slow ripple rings breathing out from the tree base on the water */
var rippleRings = [];
for (var rrk=0; rrk<3; rrk++){
  var rring = makeIntroRing(0x9fd0ff);
  rring.rotation.x = -Math.PI/2;
  rring.position.set(0, GROUND_Y + 0.05, 0);
  rring.userData.ph = rrk / 3;
  treeGroup.add(rring);
  rippleRings.push(rring);
}

/* ================= intro sequence objects: gift box + flying light ================= */
/* ① a small gift box at the bottom centre; its lid swings open… */
var giftGroup = new THREE.Group();
var giftBody = new THREE.Mesh(
  new THREE.BoxGeometry(1.05, 0.78, 1.05),
  new THREE.MeshStandardMaterial({ color:0xa62b52, roughness:0.55, metalness:0.1 })
);
giftGroup.add(giftBody);
var giftBandMat = new THREE.MeshStandardMaterial({ color:0xf2c14e, roughness:0.35, metalness:0.55, emissive:0x694d10 });
var giftBand1 = new THREE.Mesh(new THREE.BoxGeometry(1.08, 0.8, 0.24), giftBandMat);
giftGroup.add(giftBand1);
var giftBand2 = new THREE.Mesh(new THREE.BoxGeometry(0.24, 0.8, 1.08), giftBandMat);
giftGroup.add(giftBand2);
var lidPivot = new THREE.Group();
lidPivot.position.set(0, 0.39, -0.58);
var lidMesh = new THREE.Mesh(
  new THREE.BoxGeometry(1.22, 0.2, 1.22),
  new THREE.MeshStandardMaterial({ color:0xc23a68, roughness:0.5, metalness:0.1 })
);
lidMesh.position.set(0, 0.1, 0.58);
lidPivot.add(lidMesh);
var lidBand = new THREE.Mesh(new THREE.BoxGeometry(0.26, 0.22, 1.24), giftBandMat);
lidBand.position.set(0, 0.1, 0.58);
lidPivot.add(lidBand);
giftGroup.add(lidPivot);
var giftGlow = new THREE.Sprite(new THREE.SpriteMaterial({
  map: makeSprite('rgba(255,240,200,1)','rgba(255,180,220,.55)'),
  color:0xffe9b8, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
giftGlow.scale.set(2.6,2.6,1);
giftGlow.position.y = 0.75;
giftGroup.add(giftGlow);
giftGroup.position.set(0, GROUND_Y + 0.42, 1.15);
giftGroup.scale.setScalar(0.001);
scene.add(giftGroup);

/* ② the light that flies out, spiralling up with a spark trail */
/* flight path: in from the upper-left sky, a swoop to the waterline,
   then the drawing helix itself (band 1's curve, a little outside the
   surface), ending exactly at the topper seat */
var flyCurvePts = [
  new THREE.Vector3(-17, 8.5, -4),
  new THREE.Vector3(-10.5, 3.4, 0.5),
  new THREE.Vector3(-4.5, GROUND_Y + 1.7, 3.6),
  new THREE.Vector3(-1.2, GROUND_Y + 0.9, 4.6)
];
var flyHelix = helixCurve(0, 0.62).getPoints(160);
for (var fp=0; fp<flyHelix.length; fp++) flyCurvePts.push(flyHelix[fp]);
flyCurvePts.push(new THREE.Vector3(tipLeanAt(1) * 0.6, TREE_BASE_Y + TREE_H + 0.3, 0.8));
flyCurvePts.push(new THREE.Vector3(tipLeanAt(1), TREE_BASE_Y + TREE_H + 0.62, 0));
var flyCurve = new THREE.CatmullRomCurve3(flyCurvePts);
/* arc-length fraction where the entry swoop ends and the drawing
   helix begins — drawing progress is measured from here, because
   during the swoop the star is falling from the sky and its height
   says nothing about how much tree has been drawn */
var FLY_USTART = 0;
(function(){
  var target = flyHelix[0], best = 1e18;
  for (var us=0; us<=400; us++){
    var pp = flyCurve.getPointAt(us/400);
    var dd = pp.distanceToSquared(target);
    if (dd < best){ best = dd; FLY_USTART = us/400; }
  }
})();
/* the drawing star: a hot core, a four-point flare and a soft halo —
   the star whose light trail draws this tree */
var drawStar = new THREE.Group();
var drawStarHalo = new THREE.Sprite(new THREE.SpriteMaterial({
  map: makeSprite('rgba(190,220,255,1)','rgba(120,160,255,.5)'),
  color:0xaac8ff, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
drawStarHalo.scale.set(3.4, 3.4, 1);
drawStar.add(drawStarHalo);
var drawStarCross = new THREE.Sprite(new THREE.SpriteMaterial({
  map: crossTex, color:0xeaf6ff, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
drawStarCross.scale.set(2.3, 2.3, 1);
drawStar.add(drawStarCross);
var drawStarCore = new THREE.Sprite(new THREE.SpriteMaterial({
  map: ballTex, color:0xffffff, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
drawStarCore.scale.set(0.95, 0.95, 1);
drawStar.add(drawStarCore);
drawStar.visible = false;
scene.add(drawStar);
var TRAIL_N = 300;
var trailPos = new Float32Array(TRAIL_N*3);
for (var ti=0; ti<TRAIL_N; ti++){
  var tp = flyCurve.getPointAt(ti/(TRAIL_N-1));
  trailPos[ti*3]=tp.x; trailPos[ti*3+1]=tp.y; trailPos[ti*3+2]=tp.z;
}
var trailGeo = new THREE.BufferGeometry();
trailGeo.setAttribute('position', new THREE.BufferAttribute(trailPos,3));
trailGeo.setDrawRange(0, 0);
var trailPts = new THREE.Points(trailGeo, new THREE.PointsMaterial({
  map:dustTex, color:0xffe2a8, size:0.5, transparent:true, opacity:0.95,
  depthWrite:false, blending:THREE.AdditiveBlending, sizeAttenuation:true
}));
trailPts.frustumCulled = false;
scene.add(trailPts);
var trailSpark = new THREE.Points(trailGeo, new THREE.PointsMaterial({
  map:crossTex, color:0xfff6ec, size:0.85, transparent:true, opacity:0.8,
  depthWrite:false, blending:THREE.AdditiveBlending, sizeAttenuation:true
}));
trailSpark.frustumCulled = false;
scene.add(trailSpark);

/* ================= cinematic intro objects =================
   The gift box and the treetop planet belonged to the old opening; the new
   six-shot opening (deep-space point -> galaxy explosion -> fragment dive
   -> bottom-up growth -> ribbon -> heart ignites at the tip) does not use
   them, so they stay hidden for the whole show. */
giftGroup.visible = false;
planetGroup.visible = false;
trailPts.visible = false;
trailSpark.visible = false;

/* the deep-space light point that pulses twice, then bursts (shot 1-1) */
var coreSprite = new THREE.Sprite(new THREE.SpriteMaterial({
  map: ballTex, color:0xffffff, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
coreSprite.position.set(0, GROUND_Y + 0.35, 0);
coreSprite.scale.set(0.6, 0.6, 1);
scene.add(coreSprite);
/* the burst flash (shot 1-2, one beat only) */
var flashSprite = new THREE.Sprite(new THREE.SpriteMaterial({
  map: makeSprite('rgba(255,250,235,1)','rgba(255,205,130,.55)'),
  color:0xfff3d0, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
flashSprite.position.set(0, GROUND_Y + 0.35, 0);
scene.add(flashSprite);
/* expanding light rings: explosion shockwave + base impact + heart sprinkle */
function makeIntroRing(color){
  var m = new THREE.Mesh(
    new THREE.RingGeometry(0.93, 1.0, 72),
    new THREE.MeshBasicMaterial({ color:color, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending, side:THREE.DoubleSide })
  );
  m.visible = false;
  m.frustumCulled = false;
  return m;
}
var shockRing = makeIntroRing(0xffe9b8);
shockRing.rotation.x = -Math.PI/2;
shockRing.position.set(0, GROUND_Y + 0.09, 0);
scene.add(shockRing);
var baseRing = makeIntroRing(0xffd9a0);
baseRing.rotation.x = -Math.PI/2;
baseRing.position.set(0, GROUND_Y + 0.09, 0);
scene.add(baseRing);
var heartRing = makeIntroRing(0xffb9d9);
heartRing.position.copy(heartGroup.position);
treeGroup.add(heartRing);
/* the fragment: the brightest shard flung out of the explosion, with a
   meteor tail. The camera follows it from the burst until it dives into
   the tree's base and becomes the energy the tree grows from. */
var fragSprite = new THREE.Sprite(new THREE.SpriteMaterial({
  map: ballTex, color:0xfff2d8, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
fragSprite.scale.set(1.15, 1.15, 1);
scene.add(fragSprite);
var fragHalo = new THREE.Sprite(new THREE.SpriteMaterial({
  map: makeSprite('rgba(255,215,150,1)','rgba(255,150,190,.5)'),
  color:0xffc98a, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
fragHalo.scale.set(3.4, 3.4, 1);
scene.add(fragHalo);
var FRAG_TRAIL_N = 26;
var fragTrailPos = new Float32Array(FRAG_TRAIL_N*3);
var fragTrailCol = new Float32Array(FRAG_TRAIL_N*3);
for (var ft=0; ft<FRAG_TRAIL_N; ft++){
  var fb = Math.pow(1 - ft/(FRAG_TRAIL_N-1), 1.6) * 0.95;
  fragTrailCol[ft*3]=fb; fragTrailCol[ft*3+1]=fb*0.78; fragTrailCol[ft*3+2]=fb*0.52;
  fragTrailPos[ft*3+1] = GROUND_Y + 0.35;
}
var fragTrailGeo = new THREE.BufferGeometry();
fragTrailGeo.setAttribute('position', new THREE.BufferAttribute(fragTrailPos,3));
fragTrailGeo.setAttribute('color', new THREE.BufferAttribute(fragTrailCol,3));
var fragTrail = new THREE.Points(fragTrailGeo, new THREE.PointsMaterial({
  map:dustTex, size:0.55, vertexColors:true, transparent:true, opacity:0,
  depthWrite:false, blending:THREE.AdditiveBlending, sizeAttenuation:true
}));
fragTrail.frustumCulled = false;
scene.add(fragTrail);
var fragHist = [];
for (var fh=0; fh<FRAG_TRAIL_N; fh++) fragHist.push(new THREE.Vector3(0, GROUND_Y + 0.35, 0));

/* ---------- warm backdrop glow ---------- */
var backdropGlow = new THREE.Sprite(new THREE.SpriteMaterial({
  map: makeSprite('rgba(255,160,195,.9)','rgba(165,75,145,.45)'),
  color:0xffb36a, transparent:true, opacity:0.05, depthWrite:false, blending:THREE.AdditiveBlending
}));
backdropGlow.scale.set(36,36,1);
backdropGlow.position.set(0, 2.5, -9);
scene.add(backdropGlow);

/* ---------- tree backlight halo: one warm-gold radial glow directly
   behind the tree body, lifting the deep-green silhouette off the dark
   background. Diameter 17.5 x 19 world units centred at (0, 1.0, -6.5)
   — just wider than the tree, so the spill past the outline stays
   small; peak opacity ~0.085, fading out with the tree form itself. */
var treeBackGlow = new THREE.Sprite(new THREE.SpriteMaterial({
  map: makeSprite('rgba(255,214,140,1)','rgba(255,170,80,.5)'),
  color:0xE9B96A, transparent:true, opacity:0, depthWrite:false, blending:THREE.AdditiveBlending
}));
treeBackGlow.scale.set(17.5, 19, 1);
treeBackGlow.position.set(0, 1.0, -6.5);
scene.add(treeBackGlow);

/* ---------- background starfield ---------- */
var STAR_COUNT = Math.round(1600*Q_BG);
var starPos = new Float32Array(STAR_COUNT*3), starCol = new Float32Array(STAR_COUNT*3),
    starColAlt = new Float32Array(STAR_COUNT*3);
for (var st=0; st<STAR_COUNT; st++){
  var sth = Math.random()*Math.PI*2, sph = Math.acos(2*Math.random()-1), srd = 42 + Math.random()*30;
  starPos[st*3] = srd*Math.sin(sph)*Math.cos(sth);
  starPos[st*3+1] = Math.abs(srd*Math.cos(sph))*0.75 - 4;
  starPos[st*3+2] = srd*Math.sin(sph)*Math.sin(sth) - 14;
  tmpC2.copy(pickFrom([C_WARM, C_PINK2, C_GOLD2, C_WARM, C_NEBULA])).multiplyScalar(0.35 + Math.random()*0.5);
  starCol[st*3]=tmpC2.r; starCol[st*3+1]=tmpC2.g; starCol[st*3+2]=tmpC2.b;
  tmpC2.setHex(pickFrom([0xFBF3F6, 0xF6C6DA, 0xFBF3F6, 0xF2A9C6, 0xC4A6FF])).multiplyScalar(0.32 + Math.random()*0.45);
  starColAlt[st*3]=tmpC2.r; starColAlt[st*3+1]=tmpC2.g; starColAlt[st*3+2]=tmpC2.b;
}
var starGeo = new THREE.BufferGeometry();
starGeo.setAttribute('position', new THREE.BufferAttribute(starPos,3));
var starColAttr = new THREE.BufferAttribute(starCol,3);
var starColAltAttr = new THREE.BufferAttribute(starColAlt,3);
starGeo.setAttribute('color', starColAltAttr);
var starfield = new THREE.Points(starGeo, new THREE.PointsMaterial({
  map:softTex, size:0.42, vertexColors:true, transparent:true, opacity:0.32,
  depthWrite:false, blending:THREE.AdditiveBlending, sizeAttenuation:true
}));
starfield.frustumCulled = false;
scene.add(starfield);

/* ---------- dreamy bokeh blobs drifting in the background ---------- */
var bokehSprites = [];
var BOKEH_COUNT = Math.round(20*Q_BG);
for (var bk=0; bk<BOKEH_COUNT; bk++){
  var bCol = pickFrom([0xffa8cf, 0xffd98a, 0xfff3d6, 0xffc7e0]);
  var bSpr = new THREE.Sprite(new THREE.SpriteMaterial({
    map: softTex, transparent:true, depthWrite:false, blending:THREE.AdditiveBlending,
    color: pickFrom([0xffa8cf, 0xfbdce9, 0xf2a9c6, 0xc4a6ff]),
    opacity: 0.008 + Math.random()*0.018
  }));
  var bScale = 3 + Math.random()*6;
  bSpr.scale.set(bScale, bScale, 1);
  bSpr.position.set((Math.random()-0.5)*34, -4 + Math.random()*15, -7 - Math.random()*10);
  bSpr.userData = { bx: bSpr.position.x, by: bSpr.position.y, ph: Math.random()*6.28,
    classic: bCol, pink: bSpr.material.color.getHex(),
    silver: pickFrom([0xbfd9f2, 0xdcebf8, 0xa8c6e4, 0xe8f2fc]) };
  scene.add(bSpr);
  bokehSprites.push(bSpr);
}

/* ---------- distant nebula clouds: a few huge, extremely faint blue-violet
   mist blobs far behind the tree — deep-space depth, kept near-invisible
   so they tint the black rather than decorate it. They ride the same slow
   drift as the bokeh sprites. ---------- */
for (var nb=0; nb<4; nb++){
  var nCol = pickFrom([0x6a5a3a, 0x7a5a62, 0x5a6a4a, 0x8a6a4a]);
  var nSpr = new THREE.Sprite(new THREE.SpriteMaterial({
    map: softTex, transparent:true, depthWrite:false, blending:THREE.AdditiveBlending,
    color: pickFrom([0x4a2a52, 0x5e3358, 0x3d2547, 0x6a3a5e]),
    opacity: 0.016 + Math.random()*0.014
  }));
  var nScale = 16 + Math.random()*14;
  nSpr.scale.set(nScale, nScale*0.7, 1);
  nSpr.position.set((Math.random()-0.5)*44, -2 + Math.random()*18, -13 - Math.random()*9);
  nSpr.userData = { bx: nSpr.position.x, by: nSpr.position.y, ph: Math.random()*6.28,
    classic: nCol, pink: nSpr.material.color.getHex(),
    silver: pickFrom([0x22344e, 0x1c2c44, 0x273a56, 0x1a283e]) };
  scene.add(nSpr);
  bokehSprites.push(nSpr);
}

/* ---------- fan stardust: a wide sector of gold/green grains fanning out
   on the ground behind the tree, switchable in settings ---------- */
var FAN_COUNT = COARSE ? 340 : 600;
var fanPos = new Float32Array(FAN_COUNT*3), fanCol = new Float32Array(FAN_COUNT*3),
    fanColAlt = new Float32Array(FAN_COUNT*3);
for (var fi2=0; fi2<FAN_COUNT; fi2++){
  var fa = (Math.random()*2 - 1) * 1.05;
  var fr = 5.2 + Math.pow(Math.random(), 0.8) * 8.6;
  fanPos[fi2*3]   = Math.sin(fa) * fr;
  fanPos[fi2*3+1] = GROUND_Y + 0.06 + Math.random()*0.55;
  fanPos[fi2*3+2] = -Math.cos(fa) * fr * 0.72 - 1.4;
  var fp2 = Math.random();
  if (fp2 < 0.6) tmpC2.setHex(0xD4A24A); else if (fp2 < 0.85) tmpC2.setHex(0x1A6B3C); else tmpC2.setHex(0xFFE9A8);
  tmpC2.multiplyScalar(0.26 + Math.random()*0.36);
  fanCol[fi2*3]=tmpC2.r; fanCol[fi2*3+1]=tmpC2.g; fanCol[fi2*3+2]=tmpC2.b;
  tmpC2.setHex(fp2 < 0.6 ? 0xF2A9C6 : (fp2 < 0.85 ? 0xC4A6FF : 0xFBF3F6)).multiplyScalar(0.2 + Math.random()*0.3);
  fanColAlt[fi2*3]=tmpC2.r; fanColAlt[fi2*3+1]=tmpC2.g; fanColAlt[fi2*3+2]=tmpC2.b;
}
var fanGeo = new THREE.BufferGeometry();
fanGeo.setAttribute('position', new THREE.BufferAttribute(fanPos,3));
var fanColAttr = new THREE.BufferAttribute(fanCol,3);
var fanColAltAttr = new THREE.BufferAttribute(fanColAlt,3);
fanGeo.setAttribute('color', fanColAltAttr);
var fanPoints = new THREE.Points(fanGeo, new THREE.PointsMaterial({
  map:softTex, size:0.2, vertexColors:true, transparent:true, opacity:0.45,
  depthWrite:false, blending:THREE.AdditiveBlending, sizeAttenuation:true
}));
fanPoints.frustumCulled = false;
scene.add(fanPoints);

/* ---------- snowfall: far layer + near layer ---------- */
function makeSnowLayer(count, size, opacity, spread, speed){
  var pos = new Float32Array(count*3), phase = new Float32Array(count);
  for (var sn=0; sn<count; sn++){
    pos[sn*3]=(Math.random()-0.5)*spread; pos[sn*3+1]=Math.random()*22-6; pos[sn*3+2]=(Math.random()-0.5)*spread*0.85;
    phase[sn]=Math.random()*Math.PI*2;
  }
  var geo = new THREE.BufferGeometry();
  geo.setAttribute('position', new THREE.BufferAttribute(pos,3));
  var pts = new THREE.Points(geo, new THREE.PointsMaterial({
    map:softTex, color:0xffffff, size:size, transparent:true, opacity:opacity,
    depthWrite:false, blending:THREE.AdditiveBlending, sizeAttenuation:true
  }));
  pts.frustumCulled = false;
  scene.add(pts);
  return { geo: geo, phase: phase, count: count, speed: speed };
}
var snowFar = makeSnowLayer(Math.round(1150*Q_BG), 0.13, 0.55, 46, 0.5);
var snowNear = makeSnowLayer(Math.round(520*Q_BG), 0.3, 0.9, 30, 1.05);

/* ---------- occasional shooting star: a light grain with a short trail ----------
   Low frequency and kept in the far background so it never steals the scene. */
var METEOR_N = 14;
var meteorPos = new Float32Array(METEOR_N*3);
var meteorGeo = new THREE.BufferGeometry();
meteorGeo.setAttribute('position', new THREE.BufferAttribute(meteorPos,3));
var meteorMat = new THREE.PointsMaterial({
  map:softTex, color:0xffe9b8, size:0.55, transparent:true, opacity:0,
  depthWrite:false, blending:THREE.AdditiveBlending, sizeAttenuation:true
});
var meteor = new THREE.Points(meteorGeo, meteorMat);
meteor.frustumCulled = false;
scene.add(meteor);
var meteorState = { active:false, t0:0, dur:1.3, nextAt:6 + Math.random()*5,
  sx:0, sy:0, dx:0, dy:0 };
function updateMeteor(t){
  if (!meteorState.active){
    if (t < meteorState.nextAt){ meteorMat.opacity = 0; return; }
    meteorState.active = true;
    meteorState.t0 = t;
    meteorState.dur = 1.1 + Math.random()*0.5;
    var fromLeft = Math.random() < 0.5;
    meteorState.sx = (fromLeft ? -1 : 1) * (6 + Math.random()*6);
    meteorState.sy = 7.5 + Math.random()*4.5;
    var sp = 15 + Math.random()*5;
    meteorState.dx = (fromLeft ? 1 : -1) * sp;
    meteorState.dy = -sp * 0.42;
  }
  var pr = (t - meteorState.t0) / meteorState.dur;
  if (pr >= 1){
    meteorState.active = false;
    meteorState.nextAt = t + 7 + Math.random()*7;
    meteorMat.opacity = 0;
    return;
  }
  var hx = meteorState.sx + meteorState.dx * pr;
  var hy = meteorState.sy + meteorState.dy * pr;
  for (var mi=0; mi<METEOR_N; mi++){
    var back = mi * 0.045;
    meteorPos[mi*3]   = hx - meteorState.dx * back;
    meteorPos[mi*3+1] = hy - meteorState.dy * back;
    meteorPos[mi*3+2] = -5 - mi*0.05;
  }
  meteorGeo.attributes.position.needsUpdate = true;
  meteorMat.opacity = Math.sin(Math.min(pr,1) * Math.PI) * 0.85;
  meteorMat.size = 0.55 - pr * 0.2;
}

/* ================= deep-space scene layer =================
   The tree stands in deep space now, not on a cartoon hillside: a
   blue-violet gradient sky with nebula gas clouds, a dense starfield,
   aurora curtains melting into the gas, feathered atmospheric ridges
   dissolving at the horizon, a distant ringed planet, and a dark
   mirror ground catching starlight and the pool of tree-light.
   Built from a handful of large shader planes — no particle budget
   spent. The layer hangs off the scene root, NOT worldGroup, so
   hand/drag rotation turns the tree inside a still sky; it never
   joins the morph and stays up in all three forms. Overall
   brightness is held under a third of the subject and below the
   bloom threshold. Shared by all three themes unchanged. */
var sceneLayer = new THREE.Group();
scene.add(sceneLayer);

/* ---------- sky + aurora curtains (one big shader plane) ---------- */
var auroraUniforms = { uTime:{value:0}, uCurtain3:{value: COARSE ? 0 : 1} };
var skyPlane = new THREE.Mesh(
  new THREE.PlaneGeometry(230, 100),
  new THREE.ShaderMaterial({
    uniforms: auroraUniforms, depthWrite:true, fog:false,
    vertexShader: [
      'varying vec2 vW;',
      'void main(){',
      '  vec4 wp = modelMatrix * vec4(position, 1.0);',
      '  vW = wp.xy;',
      '  gl_Position = projectionMatrix * viewMatrix * wp;',
      '}'
    ].join('\n'),
    fragmentShader: [
      'uniform float uTime; uniform float uCurtain3;',
      'varying vec2 vW;',
      'float hash1(float n){ return fract(sin(n) * 43758.5453); }',
      'float noise1(float x){',
      '  float i = floor(x), f = fract(x);',
      '  f = f * f * (3.0 - 2.0 * f);',
      '  return mix(hash1(i), hash1(i + 1.0), f);',
      '}',
      'float hash2(vec2 p){ return fract(sin(dot(p, vec2(127.1, 311.7))) * 43758.5453); }',
      /* one aurora curtain: a wavy bright lower border, vertical rays
         streaming upward and dissolving, soft scatter below the border */
      'vec3 curtain(float x, float y, float base, float amp, float freq,',
      '             float speed, float phase, float gain){',
      '  float wave = base',
      '    + sin(x * freq + uTime * speed + phase) * amp',
      '    + sin(x * freq * 2.7 - uTime * speed * 1.6 + phase * 1.7) * amp * 0.38',
      '    + sin(x * 0.021 + uTime * 0.045 + phase) * 1.15;',
      '  float d = y - wave;',
      '  float prof = d >= 0.0 ? exp(-abs(d - 1.7) * 0.34) : exp(d * 1.5) * 0.5;',
      '  float border = exp(-abs(d) * 1.7);',
      '  float rays = noise1(x * 1.30 + uTime * 0.07 + phase * 10.0) * 0.62',
      '             + noise1(x * 4.10 - uTime * 0.11 + phase * 4.0) * 0.38;',
      '  float ray = 0.28 + 1.18 * rays + 0.09 * sin(x * 21.0 + rays * 9.0);',
      '  float breathe = 0.82 + 0.28 * sin(uTime * 0.21 + phase * 2.0);',
      '  float inten = (prof * 0.9 + border * 0.15) * ray * breathe * gain;',
      '  vec3 col = mix(vec3(0.85, 0.45, 0.95), vec3(0.45, 0.35, 0.95), smoothstep(0.0, 3.4, d));',
      '  col = mix(col, vec3(0.30, 0.55, 0.95), smoothstep(2.8, 8.0, d));',
      '  col = mix(col, vec3(0.95, 0.55, 0.80), smoothstep(0.0, -1.2, d) * 0.6);',
      '  return col * inten;',
      '}',
      'float noise2(vec2 p){',
      '  vec2 i = floor(p), f = fract(p);',
      '  f = f * f * (3.0 - 2.0 * f);',
      '  return mix(mix(hash2(i), hash2(i + vec2(1, 0)), f.x),',
      '             mix(hash2(i + vec2(0, 1)), hash2(i + vec2(1, 1)), f.x), f.y);',
      '}',
      'float fbm(vec2 p){',
      '  float v = 0.0, a = 0.55;',
      '  for (int i = 0; i < 4; i++){ v += a * noise2(p); p = p * 2.03 + vec2(17.3, 9.1); a *= 0.5; }',
      '  return v;',
      '}',
      'float starLayer(vec2 p, float dens, float tOff){',
      '  vec2 cell = floor(p);',
      '  float sh = hash2(cell);',
      '  vec2 sp = vec2(hash2(cell + 7.0), hash2(cell + 13.0)) * 0.8 + 0.1;',
      '  float sd = length(fract(p) - sp);',
      '  return smoothstep(0.09, 0.0, sd) * step(dens, sh)',
      '       * (0.55 + 0.45 * sin(uTime * 1.7 + sh * 60.0 + tOff));',
      '}',
      'void main(){',
      '  float x = vW.x, y = vW.y;',
      '  float t = clamp((y + 9.0) / 48.0, 0.0, 1.0);',
      /* deep blue-violet space gradient, horizon glow low */
      '  vec3 col = mix(vec3(0.016, 0.020, 0.052), vec3(0.004, 0.005, 0.022), pow(t, 0.65));',
      '  col += vec3(0.030, 0.016, 0.052) * exp(-abs(y + 2.0) * 0.11);',
      '  col += vec3(0.020, 0.010, 0.042) * exp(-abs(y - 2.5) * 0.13);',
      /* nebula gas clouds: slow fbm, violet and teal, fused with aurora */
      '  vec2 np = vec2(x * 0.016 + uTime * 0.0016, y * 0.030 - uTime * 0.0007);',
      '  float gas = fbm(np + 0.65 * fbm(np * 1.7 + vec2(3.1, 7.7)));',
      '  float gasMask = smoothstep(0.42, 0.90, gas) * smoothstep(-6.0, 6.0, y);',
      '  vec3 gasCol = mix(vec3(0.32, 0.12, 0.50), vec3(0.10, 0.22, 0.48),',
      '                    clamp(fbm(np * 0.8 + vec2(9.4, 2.2)) * 1.5 - 0.25, 0.0, 1.0));',
      '  col += gasCol * gasMask * 0.42;',
      '  col += vec3(0.44, 0.18, 0.52) * pow(gasMask, 3.0) * 0.10;',
      /* dense two-layer shader starfield over the whole sky */
      '  float starFade = smoothstep(-4.0, 3.0, y);',
      '  col += vec3(0.78, 0.86, 1.0) * starLayer(vW * 2.6, 0.82, 0.0) * 0.20 * starFade;',
      '  col += vec3(0.92, 0.90, 1.0) * starLayer(vW * 5.3 + 31.7, 0.90, 2.0) * 0.13 * starFade;',
      '  col += vec3(1.0, 0.88, 0.78) * starLayer(vW * 1.35 + 57.3, 0.965, 4.0) * 0.30 * starFade;',
      /* aurora curtains, dimmer now, melting into the nebula gas */
      '  col += curtain(x, y, 14.5, 2.6, 0.15, 0.13, 0.0, 0.085);',
      '  col += curtain(x, y, 19.5, 3.0, 0.11, 0.10, 2.1, 0.058);',
      '  col += curtain(x, y, 25.0, 3.4, 0.085, 0.07, 4.4, 0.038 * uCurtain3);',
      /* distant ridges dissolved in atmosphere: feathered tops, no
         outline, value steps only — haze, not cartoon mountains */
      '  float ridge1 = -3.4 + noise1(x * 0.045 + 8.0) * 2.6 + noise1(x * 0.13) * 0.9;',
      '  float haze1 = exp(-abs(y - ridge1) * 0.55) * 0.05;',
      '  col += vec3(0.30, 0.42, 0.62) * haze1;',
      '  col = mix(col, vec3(0.020, 0.034, 0.072), smoothstep(ridge1 + 1.6, ridge1 - 2.2, y) * 0.82);',
      '  float ridge2 = -5.6 + noise1(x * 0.07 + 23.0) * 1.7 + noise1(x * 0.19 + 4.0) * 0.55;',
      '  col += vec3(0.24, 0.34, 0.54) * exp(-abs(y - ridge2) * 0.7) * 0.035;',
      '  col = mix(col, vec3(0.010, 0.018, 0.042), smoothstep(ridge2 + 1.3, ridge2 - 1.9, y) * 0.88);',
      /* horizon light band where sky meets the mirror ground */
      '  col += vec3(0.10, 0.13, 0.26) * exp(-abs(y + 6.4) * 0.85) * 0.40;',
      '  gl_FragColor = vec4(col, 1.0);',
      '}'
    ].join('\n')
  })
);
skyPlane.position.set(0, 10, -44);
skyPlane.frustumCulled = false;
sceneLayer.add(skyPlane);

/* ---------- a distant ringed planet, kept to a corner ---------- */
var moonMesh = new THREE.Mesh(
  new THREE.PlaneGeometry(8.5, 8.5),
  new THREE.ShaderMaterial({
    transparent:true, depthWrite:false, fog:false,
    vertexShader: [
      'varying vec2 vP;',
      'void main(){ vP = position.xy / 4.25;',
      '  gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.0); }'
    ].join('\n'),
    fragmentShader: [
      'varying vec2 vP;',
      'void main(){',
      '  vec2 c = vec2(-0.04, 0.07);',
      '  float R = 0.33;',
      '  vec2 pc = vP - c;',
      '  float d = length(pc);',
      /* banded gas giant: sphere shading, soft terminator, rim light */
      '  float nz = sqrt(max(0.0, 1.0 - (d / R) * (d / R)));',
      '  vec3 nrm = normalize(vec3(pc / R, nz + 0.001));',
      '  float diff = clamp(dot(nrm, normalize(vec3(-0.55, 0.38, 0.74))), 0.0, 1.0);',
      '  float band = 0.5 + 0.5 * sin(pc.y * 34.0 + sin(pc.x * 7.0) * 1.4);',
      '  vec3 pCol = mix(vec3(0.30, 0.28, 0.55), vec3(0.52, 0.48, 0.72), band);',
      '  pCol = mix(pCol, vec3(0.20, 0.30, 0.52), smoothstep(0.10, 0.30, abs(pc.y)) * 0.6);',
      '  pCol *= 0.14 + 0.52 * pow(diff, 1.3);',
      '  pCol += vec3(0.30, 0.40, 0.85) * pow(1.0 - nz, 2.6) * 0.20;',
      '  float pA = smoothstep(R, R - 0.012, d);',
      /* pale tilted ring, striped, front half crossing the planet */
      '  float ca = cos(-0.30), sa = sin(-0.30);',
      '  vec2 q = mat2(ca, -sa, sa, ca) * pc;',
      '  float e = length(vec2(q.x, q.y / 0.30));',
      '  float ringBand = smoothstep(0.46, 0.54, e) * smoothstep(0.92, 0.78, e);',
      '  float stripes = 0.62 + 0.38 * sin(e * 68.0);',
      '  float ringA = ringBand * stripes * 0.42;',
      '  vec3 ringCol = vec3(0.62, 0.64, 0.82) * (0.35 + 0.4 * diff);',
      '  vec3 col = pCol * pA;',
      '  float a = pA;',
      '  float behind = step(0.0, q.y);',
      '  col += ringCol * ringA * behind * (1.0 - a);',
      '  a += ringA * behind * (1.0 - a);',
      '  float frontA = ringA * (1.0 - behind);',
      '  col = ringCol * frontA + col * (1.0 - frontA);',
      '  a = frontA + a * (1.0 - frontA);',
      '  float glow = exp(-d * 2.1) * 0.05;',
      '  col += vec3(0.42, 0.44, 0.80) * glow;',
      '  a += glow;',
      '  gl_FragColor = vec4(col / max(a, 0.001), min(a, 1.0));',
      '}'
    ].join('\n')
  })
);
moonMesh.position.set(20, 20, -42.5);
moonMesh.frustumCulled = false;
sceneLayer.add(moonMesh);

/* distant ridges live in the sky shader now: feathered atmospheric
   value steps with no outline — the old hard-edged silhouette strips
   and pine treeline read as cartoon cardboard and are gone */

/* ---------- mirror ground: near-black reflective plane, stretched
   starlight streaks, aurora sheen at the horizon, and the pool of
   tree-light under the skirt ---------- */
var snowUniforms = {
  uTime:{value:0},
  uPoolColor:{value:new THREE.Color(0.85, 0.52, 0.55)}
};
var snowPlane = new THREE.Mesh(
  new THREE.PlaneGeometry(240, 86),
  new THREE.ShaderMaterial({
    uniforms: snowUniforms, fog:false,
    vertexShader: [
      'varying vec2 vW;',
      'void main(){',
      '  vec4 wp = modelMatrix * vec4(position, 1.0);',
      '  vW = wp.xz;',
      '  gl_Position = projectionMatrix * viewMatrix * wp;',
      '}'
    ].join('\n'),
    fragmentShader: [
      'uniform float uTime; uniform vec3 uPoolColor;',
      'varying vec2 vW;',
      'float hash2(vec2 p){ return fract(sin(dot(p, vec2(127.1, 311.7))) * 43758.5453); }',
      'float noise2(vec2 p){',
      '  vec2 i = floor(p), f = fract(p);',
      '  f = f * f * (3.0 - 2.0 * f);',
      '  return mix(mix(hash2(i), hash2(i + vec2(1, 0)), f.x),',
      '             mix(hash2(i + vec2(0, 1)), hash2(i + vec2(1, 1)), f.x), f.y);',
      '}',
      'void main(){',
      '  float r = length(vW);',
      '  float depth = clamp(-vW.y / 46.0, 0.0, 1.0);',
      '  vec3 col = mix(vec3(0.012, 0.016, 0.038), vec3(0.020, 0.026, 0.060), pow(depth, 0.7));',
      /* mirror streaks: noise stretched along the view axis */
      '  float streak = noise2(vec2(vW.x * 2.4, vW.y * 0.16 + uTime * 0.015));',
      '  streak *= noise2(vec2(vW.x * 6.5 + 40.0, vW.y * 0.30));',
      '  col += vec3(0.45, 0.55, 0.85) * pow(streak, 3.0) * 0.06 * exp(-r * 0.028);',
      /* aurora sheen reflected near the horizon */
      '  float sheen = noise2(vec2(vW.x * 0.22 + uTime * 0.01, vW.y * 0.05));',
      '  col += mix(vec3(0.10, 0.10, 0.32), vec3(0.16, 0.07, 0.30), sheen)',
      '       * smoothstep(14.0, 42.0, -vW.y) * 0.16;',
      /* the pool of tree-light on the mirror */
      '  col += uPoolColor * (exp(-r * r / 40.0) * 0.15 + exp(-r * r / 9.0) * 0.13);',
      '  col += uPoolColor * pow(streak, 2.0) * exp(-r * r / 60.0) * 0.10;',
      /* reflected star glints, each on its own beat */
      '  vec2 cell = floor(vW * vec2(9.0, 3.2));',
      '  float gh = hash2(cell);',
      '  vec2 gp = vec2(hash2(cell + 3.0), hash2(cell + 9.0)) * 0.8 + 0.1;',
      '  float gd = length((fract(vW * vec2(9.0, 3.2)) - gp) * vec2(1.0, 0.45));',
      '  float glint = smoothstep(0.09, 0.0, gd) * step(0.93, gh)',
      '              * pow(0.5 + 0.5 * sin(uTime * 2.2 + gh * 90.0), 6.0)',
      '              * exp(-r * 0.034);',
      '  col += vec3(0.78, 0.87, 1.0) * glint * 0.30;',
      '  col *= 1.0 - 0.28 * smoothstep(16.0, 58.0, abs(vW.x));',
      /* horizon light band, meeting the sky shader band */
      '  col += vec3(0.10, 0.13, 0.26) * exp(-abs(-vW.y - 44.0) * 0.10) * 0.22;',
      '  col = mix(col, vec3(0.014, 0.020, 0.048), smoothstep(30.0, 56.0, -vW.y));',
      '  gl_FragColor = vec4(col, 1.0);',
      '}'
    ].join('\n')
  })
);
snowPlane.rotation.x = -Math.PI / 2;
snowPlane.position.set(0, GROUND_Y - 0.08, -20);
snowPlane.frustumCulled = false;
sceneLayer.add(snowPlane);

/* ================= silver-stardust recolour registry =================
   The silver theme rides the pink dust body (same fleece, same glint
   behaviour, uTheme = 1) with every baked pink alt-colour buffer
   rewritten to silver-white / ice-blue: luminance carries the tier
   shading, a cool tint replaces the pink, violet and mint flecks keep
   a little of their hue as cold-blue accents. Originals are kept, so
   switching back to pink restores them exactly. */
function silverizeArray(src, keep){
  var out = new Float32Array(src.length);
  for (var i = 0; i < src.length; i += 3){
    var r = src[i], g = src[i + 1], b = src[i + 2];
    var L = 0.299 * r + 0.587 * g + 0.114 * b;
    var k = keep;
    if (b > r * 1.05) k = Math.max(k, 0.45);       /* violet fleck -> cold blue */
    else if (g > r * 1.05) k = Math.max(k, 0.35);  /* mint fleck -> pale cyan */
    out[i]     = (L * 0.80 * (1 - k) + r * k) * 1.00;
    out[i + 1] = (L * 0.95 * (1 - k) + g * k) * 1.05;
    out[i + 2] = (L * 1.26 * (1 - k) + b * k) * 1.12;
  }
  return out;
}
var SILVER_REG = [];
function regSilver(geo, attrName, keep){
  var a = geo.getAttribute(attrName);
  if (!a) return;
  SILVER_REG.push({ attr:a, orig:new Float32Array(a.array),
                    sil:silverizeArray(a.array, keep) });
}
regSilver(mainGeo, 'aColorAlt', 0.10);
regSilver(sparkGeo, 'aColorAlt', 0.10);
glowGeos.forEach(function(g){ regSilver(g, 'aColorAlt', 0.10); });
regSilver(pdGeo, 'aColor', 0.08);
regSilver(pdGeo, 'aColorAlt', 0.08);
regSilver(galGeo, 'aColorAlt', 0.12);
regSilver(ribGeo, 'aColorAlt', 0.05);
regSilver(heartGeo, 'aColorAlt', 0.45); /* treetop heart stays silver-pink */
var altMode = 'pink';
function setAltMode(m){
  if (m === altMode) return;
  altMode = m;
  SILVER_REG.forEach(function(rec){
    rec.attr.array.set(m === 'silver' ? rec.sil : rec.orig);
    rec.attr.needsUpdate = true;
  });
}
var starColSilverAttr = new THREE.BufferAttribute(silverizeArray(starColAlt, 0.15), 3);
var fanColSilverAttr = new THREE.BufferAttribute(silverizeArray(fanColAlt, 0.15), 3);
var dustColSilverAttr = new THREE.BufferAttribute(silverizeArray(dustColAlt, 0.12), 3);

/* ================= tree decorations: bows / gifts / bells =================
   Solid, physical ornaments — the first thing the eye lands on. Big satin
   bows with torus loops, folded centres and notched ribbon tails; metal
   bells with a rim, hanging loop and a specular highlight; gift boxes
   with lids, ribbon crosses and a bow on top. Decorations belong to
   the tree form only: leaving it, they fade out in place; returning,
   they re-land in the entrance order. On weak devices decorations
   thin out before the tree body ever does. */
var decoGroup = new THREE.Group();
treeGroup.add(decoGroup);
var DECO_BOWS = 0; /* star-track tree: no bows — bells, gifts, flakes, light points only */
var DECO_GIFTS = COARSE ? 8 : 10;
var DECO_BELLS = COARSE ? 6 : 8;
var DECO_BEADS = COARSE ? 90 : 150;
var decoItems = [];
function decoAnchors(treePos){
  return { tree: treePos, phase: Math.random()*Math.PI*2 };
}
function anchorAt(t, ang, out){
  var r = (treeRadiusAt(t) + 0.46) * (out || 1);
  var y = TREE_BASE_Y + 1.15 + t * (TREE_H - 1.15) - 0.34;
  return new THREE.Vector3(Math.cos(ang)*r + tipLeanAt(t), y, Math.sin(ang)*r);
}
/* push an anchor radially in/out at its own height (the tree axis
   leans, so the offset is measured from the leaned axis) */
function pushRadial(v, t, delta){
  var ax = tipLeanAt(t);
  var dx = v.x - ax, dz = v.z;
  var rl = Math.sqrt(dx*dx + dz*dz) || 1;
  var k = (rl + delta) / rl;
  v.x = ax + dx * k; v.z = dz * k;
  return v;
}
function treeSurfaceAnchor(minT, maxT){
  for (var tries=0; tries<8; tries++){
    var p = sampleTreePoint(1.0);
    var tt = (p[1] - (TREE_BASE_Y + 1.15)) / (TREE_H - 1.15);
    if (tt >= minT && tt <= maxT){
      return new THREE.Vector3(p[0]*1.07, p[1], p[2]*1.07);
    }
  }
  return new THREE.Vector3(p[0]*1.07, p[1], p[2]*1.07);
}
/* --- big red satin bows: flattened torus loops with a darker folded
   centre, a pinched knot, notched ribbon tails and a satin highlight
   streak on each loop. Deliberately large and asymmetric — the tree's
   first-glance anchor. --- */
var bowMat = new THREE.MeshPhysicalMaterial({ color:0xC0272D, roughness:0.58, metalness:0.0, sheen:0.45, sheenColor:new THREE.Color(0xd97a88), clearcoat:0.0, emissive:0x4a0a10, emissiveIntensity:0.3, side:THREE.DoubleSide });
var bowDarkMat = new THREE.MeshPhysicalMaterial({ color:0x7e1a20, roughness:0.52, metalness:0.0, sheen:0.5, sheenColor:new THREE.Color(0xc25a66), emissive:0x38070b, emissiveIntensity:0.5, side:THREE.DoubleSide });
var bowHiMat = new THREE.MeshStandardMaterial({ color:0xd97a88, roughness:0.45, metalness:0.0, emissive:0x7e2a36, emissiveIntensity:0.35 });
var bowLoopGeo = new THREE.TorusGeometry(0.21, 0.105, 12, 26);
var bowFoldGeo = new THREE.TorusGeometry(0.13, 0.055, 10, 22);
var bowKnotGeo = new THREE.SphereGeometry(0.1, 12, 10);
var bowHiGeo = new THREE.TorusGeometry(0.19, 0.02, 8, 24, 2.0);
var bowTailGeo = (function(){
  var sh = new THREE.Shape();
  sh.moveTo(-0.09, 0); sh.lineTo(0.09, 0); sh.lineTo(0.115, -0.5);
  sh.lineTo(0, -0.4); sh.lineTo(-0.115, -0.5); sh.closePath();
  return new THREE.ExtrudeGeometry(sh, { depth:0.035, bevelEnabled:true, bevelThickness:0.014, bevelSize:0.014, bevelSegments:1 });
})();
/* decorations render through InstancedMesh: one instanced draw per
   part kind (bow loops, bell bodies, gift lids...), with each item's
   entrance/sway transform composed into its instance matrices every
   frame. The item objects below are plain transform proxies. */
var bowKnotWrapGeo = new THREE.TorusGeometry(0.085, 0.028, 8, 18);
var BOW_PARTS = [];
[-1, 1].forEach(function(side){
  BOW_PARTS.push({ geo:bowLoopGeo, mat:bowMat, pos:[side*0.30,0.09,0], rot:[0,side*-0.3,side*0.3], scale:[1.35,0.82,0.62] });
  BOW_PARTS.push({ geo:bowFoldGeo, mat:bowDarkMat, pos:[side*0.30,0.09,0.045], rot:[0,side*-0.3,side*0.3], scale:[1.3,0.8,0.5] });
  BOW_PARTS.push({ geo:bowHiGeo, mat:bowHiMat, pos:[side*0.29,0.1,0.115], rot:[0,0,side>0?0.5:Math.PI-2.5], scale:[1.3,0.75,1] });
  BOW_PARTS.push({ geo:bowTailGeo, mat:bowMat, pos:[side*0.12,-0.09,-0.03], rot:[0.1,0,side*-0.36], scale:[1,1,1] });
  BOW_PARTS.push({ geo:bowTailGeo, mat:bowDarkMat, pos:[side*0.13,-0.1,0.005], rot:[0,0,side*-0.36], scale:[0.45,0.92,0.6] });
});
BOW_PARTS.push({ geo:bowKnotGeo, mat:bowMat, pos:[0,0,0], rot:[0,0,0], scale:[1.15,0.95,0.85] });
BOW_PARTS.push({ geo:bowKnotWrapGeo, mat:bowDarkMat, pos:[0,0,0], rot:[0,Math.PI/2,0], scale:[1,1,1] });
/* hand-placed, asymmetric: [height t, angle, scale] */
var BOW_SPOTS = [
  [0.16, 0.5, 1.28], [0.34, 2.6, 1.1], [0.47, -0.7, 1.2], [0.60, 1.7, 1.02],
  [0.72, -2.2, 0.95], [0.26, -2.9, 1.14], [0.82, 0.9, 0.85]
];
for (var bi=0; bi<DECO_BOWS; bi++){
  var spot = BOW_SPOTS[bi % BOW_SPOTS.length];
  var bow = new THREE.Object3D();
  bow.scale.setScalar(spot[2]);
  var bAnchor = decoAnchors(anchorAt(spot[0], spot[1], 1.06));
  bow.position.copy(bAnchor.tree);
  decoGroup.add(bow);
  decoItems.push({ obj:bow, a:bAnchor, kind:'bow' });
}
/* --- gift boxes: red / green / gold, lid + ribbon cross + bow on top;
   six hung on the branches, the rest piled under the skirt --- */
var giftPalette = [
  { body:0x14532D, band:0xD4A24A }, { body:0xD4A24A, band:0xC0272D },
  { body:0xF3E6C8, band:0xD4A24A }, { body:0x1A6B3C, band:0xF0C75E },
  { body:0xC0272D, band:0xF0C75E }, { body:0x14532D, band:0xFFE9A8 }
];
var giftPalettePink = [
  { body:0xF6C6DA, band:0xFFF7FA }, { body:0xFBF3F6, band:0xE88BB4 },
  { body:0xE88BB4, band:0xFBF3F6 }, { body:0xF2A9C6, band:0xFFF7FA },
  { body:0xFFF0F6, band:0xF2A9C6 }, { body:0xE9A8C8, band:0xFBF3F6 }
];
/* star-track (ice) palette: warm wrapping against the cold bands —
   wine red / deep green / warm red / cream with gold ribbons; exactly
   one cool keeper (deep purple + silver) for contrast */
var giftPaletteSilver = [
  { body:0x7A1F2B, band:0xD4A24A }, { body:0x14532D, band:0xF0C75E },
  { body:0x3A2358, band:0xC9D4E2 }, { body:0xB03A2E, band:0xFFE9A8 },
  { body:0x1E5B3A, band:0xD4A24A }, { body:0xE9D8B4, band:0x7A1F2B }
];
var giftBoxGeo = new THREE.BoxGeometry(0.46, 0.4, 0.46);
var giftLidGeo = new THREE.BoxGeometry(0.52, 0.11, 0.52);
var giftBandGeoA = new THREE.BoxGeometry(0.48, 0.53, 0.13);
var giftBandGeoB = new THREE.BoxGeometry(0.13, 0.53, 0.48);
var giftLoopGeo = new THREE.TorusGeometry(0.085, 0.04, 8, 16);
/* gift body/band colours ride instanceColor, so one material serves
   every palette entry and theme switching just rewrites the colours */
var giftBodyMatInst = new THREE.MeshStandardMaterial({ color:0xffffff, roughness:0.86, metalness:0.0, emissive:0x140a06, emissiveIntensity:0.35 });
var giftBandMatInst = new THREE.MeshPhysicalMaterial({ color:0xffffff, roughness:0.3, metalness:0.35, sheen:0.6, sheenColor:new THREE.Color(0xFFE9A8), emissive:0x2a1c08, emissiveIntensity:0.35 });
var GIFT_PARTS = [
  { geo:giftBoxGeo, mat:'body', pos:[0,0,0], rot:[0,0,0], scale:[1,1,1] },
  { geo:giftLidGeo, mat:'body', pos:[0,0.25,0], rot:[0,0,0], scale:[1,1,1] },
  { geo:giftBandGeoA, mat:'band', pos:[0,0.05,0], rot:[0,0,0], scale:[1,1,1] },
  { geo:giftBandGeoB, mat:'band', pos:[0,0.05,0], rot:[0,0,0], scale:[1,1,1] },
  { geo:giftLoopGeo, mat:'band', pos:[-0.1,0.38,0], rot:[0,0,-0.4], scale:[1.2,0.75,0.6] },
  { geo:giftLoopGeo, mat:'band', pos:[0.1,0.38,0], rot:[0,0,0.4], scale:[1.2,0.75,0.6] },
  { geo:bowKnotGeo, mat:'band', pos:[0,0.36,0], rot:[0,0,0], scale:[0.85,0.6,0.85] }
];
var GIFT_TREE_SPOTS = [0.14, 0.28, 0.44, 0.60, 0.74, 0.86]; /* heights only: the angle rides the drawing helix */
var GIFT_GROUND_SPOTS = [[0.2,4.5,1.45],[2.9,4.6,1.2],[-0.5,4.4,1.35],[3.6,4.3,1.1],[-2.6,4.5,1.25]];
var giftGroundN = 0; /* every gift hangs on the spiral */
for (var gi2=0; gi2<DECO_GIFTS; gi2++){
  var gift = new THREE.Object3D();
  var gAnchor, gHang = false, gTop = null;
  if (gi2 < DECO_GIFTS - giftGroundN){
    var gs2 = GIFT_TREE_SPOTS[gi2 % GIFT_TREE_SPOTS.length];
    gAnchor = decoAnchors(anchorAt(gs2, gs2 * 26.39 + 2.3, 1.05));
    /* three depth layers: 0 rides the band surface, 1 dangles
       0.40 out on a gold thread (larger), 2 nests inside the bands
       (smaller) — never one shared shell */
    var gLayer = gi2 % 3;
    if (gLayer === 1){ gTop = gAnchor.tree.clone(); pushRadial(gAnchor.tree, gs2, 0.40); gHang = true; }
    else if (gLayer === 2){ pushRadial(gAnchor.tree, gs2, -0.20); }
    gift.scale.setScalar((0.78 + (gi2 % 3) * 0.10) * (gLayer === 1 ? 1.12 : (gLayer === 2 ? 0.85 : 1)));
  } else {
    var gg = GIFT_GROUND_SPOTS[(gi2 - (DECO_GIFTS - giftGroundN)) % GIFT_GROUND_SPOTS.length];
    gAnchor = decoAnchors(
      new THREE.Vector3(Math.cos(gg[0])*gg[1], GROUND_Y + 0.38, Math.sin(gg[0])*gg[1]));
    gift.scale.setScalar(gg[2]);
  }
  gift.position.copy(gAnchor.tree);
  gift.rotation.y = gi2 * 0.9;
  decoGroup.add(gift);
  decoItems.push({ obj:gift, a:gAnchor, kind:'gift', palette:gi2 % giftPalette.length, hang:gHang, hangTop:gTop });
}
/* --- gold bells: lathe body, rim ring, hanging loop, clapper and a
   bright specular dot so the metal reads as metal; gentle sway --- */
var bellProfile = [];
[[0.0,0.0],[0.13,0.01],[0.16,0.07],[0.145,0.17],[0.105,0.27],[0.065,0.32],[0.055,0.36]].forEach(function(pt){ bellProfile.push(new THREE.Vector2(pt[0], pt[1])); });
var bellGeo = new THREE.LatheGeometry(bellProfile, 18);
var bellMat = new THREE.MeshStandardMaterial({ color:0xF0C75E, roughness:0.17, metalness:0.92, emissive:0x7a520c, emissiveIntensity:0.42 });
var bellClapGeo = new THREE.SphereGeometry(0.052, 10, 8);
var bellClapMat = new THREE.MeshStandardMaterial({ color:0x6a7a4a, roughness:0.3, metalness:0.85 });
var bellRimGeo = new THREE.TorusGeometry(0.145, 0.022, 8, 22);
var bellLoopGeo = new THREE.TorusGeometry(0.055, 0.016, 8, 18);
var bellHiGeo = new THREE.SphereGeometry(0.032, 8, 6);
var bellHiMat = new THREE.MeshBasicMaterial({ color:0xfff8e0 });
var BELL_PARTS = [
  { geo:bellGeo, mat:bellMat, pos:[0,-0.38,0], rot:[0,0,0], scale:[1,1,1] },
  { geo:bellRimGeo, mat:bellMat, pos:[0,-0.355,0], rot:[Math.PI/2,0,0], scale:[1,1,1] },
  { geo:bellLoopGeo, mat:bellMat, pos:[0,0.03,0], rot:[0,0,0], scale:[1,1,1] },
  { geo:bellClapGeo, mat:bellClapMat, pos:[0,-0.4,0], rot:[0,0,0], scale:[1,1,1] },
  { geo:bellHiGeo, mat:bellHiMat, pos:[-0.08,-0.17,0.105], rot:[0,0,0], scale:[0.85,2.1,0.4] },
  { geo:bellRimGeo, mat:bellClapMat, pos:[0,-0.3,0], rot:[Math.PI/2,0,0], scale:[0.88,0.88,0.88] },
  { geo:bowKnotGeo, mat:bowMat, pos:[0,-0.02,0], rot:[0,0,0], scale:[0.55,0.45,0.45] }
];
var BELL_SPOTS = [0.10, 0.22, 0.34, 0.47, 0.58, 0.70, 0.80, 0.88]; /* heights only: the angle rides the drawing helix */
for (var bei=0; bei<DECO_BELLS; bei++){
  var bell = new THREE.Object3D();
  var bs3 = BELL_SPOTS[bei % BELL_SPOTS.length];
  var beAnchor = decoAnchors(anchorAt(bs3, bs3 * 26.39 + 0.55, 1.08));
  /* same three depth layers as the gifts */
  var bLayer = bei % 3, bHang = false, bTop = null;
  if (bLayer === 1){ bTop = beAnchor.tree.clone(); pushRadial(beAnchor.tree, bs3, 0.42); bHang = true; }
  else if (bLayer === 2){ pushRadial(beAnchor.tree, bs3, -0.20); }
  bell.scale.setScalar(1.02 * (bLayer === 1 ? 1.18 : (bLayer === 2 ? 0.8 : 1)));
  bell.position.copy(beAnchor.tree);
  decoGroup.add(bell);
  decoItems.push({ obj:bell, a:beAnchor, kind:'bell', hang:bHang, hangTop:bTop });
}
/* rank within kind, for the decoration-count slider */
(function(){
  var seen = {};
  decoItems.forEach(function(it){ seen[it.kind] = (seen[it.kind] || 0) + 1; it.rank = seen[it.kind]; });
  decoItems.forEach(function(it){
    it.kindTotal = seen[it.kind];
    it.kindIndex = it.rank - 1;
    it.baseScale = it.obj.scale.x;
    it.cur = it.a.tree.clone();
    /* act 2 choreography: bows arc in, then bells drop, then gifts
       float up — one kind at a time, staggered within the kind */
    if (it.kind === 'bow'){ it.enterAt = 6.0 + it.kindIndex * 0.17; it.enterDur = 0.95; }
    else if (it.kind === 'bell'){ it.enterAt = 7.7 + it.kindIndex * 0.13; it.enterDur = 0.85; }
    else { it.enterAt = 9.15 + it.kindIndex * 0.12; it.enterDur = 0.8; }
    /* star-track tree: every decoration surfaces in spiral order —
       bottom loop first, top loop last — whatever its kind */
    it.enterAt = 6.2 + clamp01((it.a.tree.y - (TREE_BASE_Y + 1.15)) / (TREE_H - 1.15)) * 3.3;
    it.enterDur = 0.75;
  });
})();
/* hanging-layer ornaments dangle from their branch point on a fine
   gold thread: one line per hanging item, endpoints refreshed every
   frame from the item's live position */
var hangItems = decoItems.filter(function(it){ return it.hang; });
var hangLinePos = new Float32Array(hangItems.length * 6);
var hangLineGeo = new THREE.BufferGeometry();
hangLineGeo.setAttribute('position', new THREE.BufferAttribute(hangLinePos, 3));
var hangLineMat = new THREE.LineBasicMaterial({ color:0xE8C37A, transparent:true, opacity:0 });
var hangLines = new THREE.LineSegments(hangLineGeo, hangLineMat);
hangLines.frustumCulled = false;
hangLines.renderOrder = 7;
decoGroup.add(hangLines);
hangItems.forEach(function(it, i){ it.lineIdx = i; });
/* build one InstancedMesh per decoration part kind and keep the
   instance matrices in step with the item proxies (entrance arcs,
   sway, form fade and the count slider all flow through obj scale /
   position / rotation / visible, exactly as the old groups did) */
var decoInstMeshes = [], giftBodyInst = [], giftBandInst = [];
function buildDecoInstances(kind, parts){
  var items = decoItems.filter(function(it){ return it.kind === kind; });
  if (!items.length) return;
  parts.forEach(function(part){
    var mat = part.mat === 'body' ? giftBodyMatInst
            : (part.mat === 'band' ? giftBandMatInst : part.mat);
    var im = new THREE.InstancedMesh(part.geo, mat, items.length);
    im.frustumCulled = false;
    im.instanceMatrix.setUsage(THREE.DynamicDrawUsage);
    var pm = new THREE.Matrix4().compose(
      new THREE.Vector3(part.pos[0], part.pos[1], part.pos[2]),
      new THREE.Quaternion().setFromEuler(new THREE.Euler(part.rot[0], part.rot[1], part.rot[2])),
      new THREE.Vector3(part.scale[0], part.scale[1], part.scale[2]));
    decoGroup.add(im);
    decoInstMeshes.push({ mesh:im, items:items, partM:pm });
    if (part.mat === 'body') giftBodyInst.push(im);
    if (part.mat === 'band') giftBandInst.push(im);
  });
}
buildDecoInstances('bow', BOW_PARTS);
buildDecoInstances('gift', GIFT_PARTS);
buildDecoInstances('bell', BELL_PARTS);
var decoM = new THREE.Matrix4(), decoQ = new THREE.Quaternion(),
    decoS = new THREE.Vector3(), decoIM = new THREE.Matrix4();
function syncDecoInstances(){
  decoInstMeshes.forEach(function(rec){
    rec.items.forEach(function(it, idx){
      var sc = it.obj.visible ? it.obj.scale.x : 0;
      decoQ.setFromEuler(it.obj.rotation);
      decoS.setScalar(Math.max(sc, 0.0001));
      decoM.compose(it.obj.position, decoQ, decoS);
      decoIM.multiplyMatrices(decoM, rec.partM);
      rec.mesh.setMatrixAt(idx, decoIM);
    });
    rec.mesh.instanceMatrix.needsUpdate = true;
  });
}
function updateGiftInstanceColors(themeName){
  var pal = themeName === 'pink' ? giftPalettePink
          : (themeName === 'silver' ? giftPaletteSilver : giftPalette);
  var gifts = decoItems.filter(function(it){ return it.kind === 'gift'; });
  gifts.forEach(function(it, idx){
    giftBodyInst.forEach(function(im){ im.setColorAt(idx, tmpC.setHex(pal[it.palette].body)); });
    giftBandInst.forEach(function(im){ im.setColorAt(idx, tmpC.setHex(pal[it.palette].band)); });
  });
  giftBodyInst.concat(giftBandInst).forEach(function(im){
    if (im.instanceColor) im.instanceColor.needsUpdate = true;
  });
}
syncDecoInstances();

/* ---------- star-track accents: red / gold light points and small
   snowflakes hanging along the helix. Created AFTER the silver
   registry on purpose: these keep their warm colours in the ice
   theme as sparse punctuation. ---------- */
makeGlowLayer(130, ballTex, 1.6, 2.0, function(){
  var ft2 = Math.random();
  var fa2 = ft2 * 26.39 + (Math.random() - 0.5) * 1.3;
  var fr2 = treeRadiusAt(ft2) + 0.38 + (Math.random() - 0.5) * 0.3;
  var pp2 = [Math.cos(fa2) * fr2 + tipLeanAt(ft2),
             TREE_BASE_Y + 1.25 + ft2 * (TREE_H - 1.4),
             Math.sin(fa2) * fr2];
  if (Math.random() < 0.52) tmpC2.setHex(pickFrom([0xF0C75E, 0xFFE9A8, 0xFFC46B]));
  else tmpC2.setHex(pickFrom([0xE5482E, 0xC0272D, 0xFF7A4D]));
  tmpC2.multiplyScalar(1.0 + Math.random() * 0.55);
  return { p: pp2, c: tmpC2, cAlt: tmpC2, s: 3.2 + Math.random() * 2.6 };
});
function makeFlakeTexture(){
  var fc = document.createElement('canvas'); fc.width = fc.height = 128;
  var fx = fc.getContext('2d');
  fx.strokeStyle = 'rgba(255,255,255,0.95)';
  fx.lineCap = 'round';
  fx.translate(64, 64);
  for (var fa3=0; fa3<6; fa3++){
    fx.save(); fx.rotate(fa3 * Math.PI / 3);
    fx.lineWidth = 5;
    fx.beginPath(); fx.moveTo(0, 0); fx.lineTo(0, -46); fx.stroke();
    fx.lineWidth = 3.5;
    fx.beginPath(); fx.moveTo(0, -26); fx.lineTo(-11, -37); fx.stroke();
    fx.beginPath(); fx.moveTo(0, -26); fx.lineTo(11, -37); fx.stroke();
    fx.beginPath(); fx.moveTo(0, -36); fx.lineTo(-8, -45); fx.stroke();
    fx.beginPath(); fx.moveTo(0, -36); fx.lineTo(8, -45); fx.stroke();
    fx.restore();
  }
  return new THREE.CanvasTexture(fc);
}
var FLAKE_N = 26;
var flakePos = new Float32Array(FLAKE_N * 3);
for (var fli=0; fli<FLAKE_N; fli++){
  var flt = 0.06 + (fli / FLAKE_N) * 0.9 + (Math.random() - 0.5) * 0.03;
  var fla = flt * 26.39 + 1.4 + (Math.random() - 0.5) * 0.9;
  var flr = treeRadiusAt(flt) + 0.52;
  flakePos[fli*3]   = Math.cos(fla) * flr + tipLeanAt(flt);
  flakePos[fli*3+1] = TREE_BASE_Y + 1.25 + flt * (TREE_H - 1.4);
  flakePos[fli*3+2] = Math.sin(fla) * flr;
}
var flakeGeo = new THREE.BufferGeometry();
flakeGeo.setAttribute('position', new THREE.BufferAttribute(flakePos, 3));
var flakeMat = new THREE.PointsMaterial({
  map: makeFlakeTexture(), color: 0xEAF6FF, size: 0.55, transparent: true, opacity: 0,
  depthWrite: false, blending: THREE.AdditiveBlending, sizeAttenuation: true
});
var flakePoints = new THREE.Points(flakeGeo, flakeMat);
flakePoints.frustumCulled = false;
flakePoints.renderOrder = 6;
treeGroup.add(flakePoints);

/* --- the bead string: pink theme only. Classic keeps exactly one
   spiral — the fine gold particle ribbon — so the beads fade out there. --- */
var beadPos = new Float32Array(DECO_BEADS*3), beadPhase = new Float32Array(DECO_BEADS), beadU = new Float32Array(DECO_BEADS);
for (var si=0; si<DECO_BEADS; si++){
  var st2 = si / (DECO_BEADS - 1);
  var sy = TREE_BASE_Y + 1.3 + st2 * (TREE_H - 1.6);
  /* star-track: the string is the WARM GOLD lamp-bead spiral — an
     independent 5.5-turn helix (bands run 4.2) sitting INSIDE the
     ice bands at +0.20, threading the gaps between them: warm inner
     layer, ice bands middle, big ornaments outer */
  var sr2 = treeRadiusAt(st2) + 0.20;
  var sa = 2.3 + st2 * Math.PI * 2 * 5.5;
  beadPos[si*3] = Math.cos(sa)*sr2 + tipLeanAt(st2); beadPos[si*3+1] = sy; beadPos[si*3+2] = Math.sin(sa)*sr2;
  beadPhase[si] = Math.random()*Math.PI*2;
  beadU[si] = st2;
}
var beadMesh = new THREE.InstancedMesh(
  new THREE.SphereGeometry(0.075, 12, 10),
  new THREE.MeshBasicMaterial({ color:0xFFE3EE, transparent:true, opacity:0,
    depthWrite:false, blending:THREE.AdditiveBlending }),
  DECO_BEADS);
beadMesh.frustumCulled = false;
beadMesh.instanceMatrix.setUsage(THREE.DynamicDrawUsage);
beadMesh.visible = false;
decoGroup.add(beadMesh);
/* per-bead warm amber variation (the theme code keeps the material
   colour a neutral multiplier so these carry the warmth) */
var beadColTmp = new THREE.Color();
var BEAD_WARM = [0xFFB84D, 0xFFC978, 0xFF9E3D, 0xFFE1A8, 0xFFB84D, 0xFFC978];
for (var bci=0; bci<DECO_BEADS; bci++){
  beadColTmp.setHex(BEAD_WARM[bci % BEAD_WARM.length]);
  beadColTmp.multiplyScalar(0.85 + Math.random()*0.3);
  beadMesh.setColorAt(bci, beadColTmp);
}
if (beadMesh.instanceColor) beadMesh.instanceColor.needsUpdate = true;
var beadM = new THREE.Matrix4(), beadQ = new THREE.Quaternion(),
    beadV = new THREE.Vector3(), beadS = new THREE.Vector3();

var decoTargetV = new THREE.Vector3();
function easeInOut(x){ return x*x*(3-2*x); }
function easeBackSoft(x){ var c = 1.35; return 1 + (c+1)*Math.pow(x-1,3) + c*Math.pow(x-1,2); }
/* 1 in the tree form, easing to 0 as the galaxy or heart takes over —
   decorations and the gold string live and die by this one fade */
function treeFormFade(){
  var wT = Math.max(0, 1 - morphCur - heartCur);
  var f = clamp01((wT - 0.25) / 0.55);
  return f * f * (3 - 2 * f);
}
function updateDecorations(t, dt){
  var decoFade = treeFormFade();
  decoGroup.visible = SETTINGS.deco && decoFade > 0.003;
  if (!decoGroup.visible) return;
  var wT = Math.max(0, 1 - morphCur - heartCur);
  var k = Math.min(1, dt * 3.4);
  for (var di2=0; di2<decoItems.length; di2++){
    var it2 = decoItems[di2], a = it2.a;
    /* tree anchor only: fade out in place, never drift with the morph */
    decoTargetV.copy(a.tree);
    if (it2.kind !== 'gift') decoTargetV.y += Math.sin(t*1.25 + a.phase) * 0.055 * wT;
    it2.cur.lerp(decoTargetV, k);
    /* entrance: eased, arced, overshoot on landing — never linear */
    var e = clamp01((decoClock - it2.enterAt) / it2.enterDur);
    var ox = 0, oy = 0, oz = 0, sc = 1, swing = 0, spinExtra = 0;
    if (e < 1){
      var ee = easeInOut(e);
      var rl = Math.sqrt(it2.cur.x*it2.cur.x + it2.cur.z*it2.cur.z) || 1;
      var rx = it2.cur.x / rl, rz = it2.cur.z / rl;
      if (it2.kind === 'bow'){
        /* arc in from above and outside, settle with a soft overshoot */
        var out = (1 - ee) * 1.5, arc = Math.sin(e * Math.PI) * 0.55;
        ox = rx * out - rz * arc; oz = rz * out + rx * arc;
        oy = (1 - ee) * (1 - ee) * 3.4;
        sc = 0.55 + 0.45 * easeBackSoft(e);
        swing = Math.sin(e * Math.PI) * 0.35;
      } else if (it2.kind === 'bell'){
        /* drop from the branch tip, swing twice, stop */
        oy = (1 - easeOut(e)) * 1.7;
        sc = 0.7 + 0.3 * easeBackSoft(e);
        swing = Math.sin(e * Math.PI * 2.5) * (1 - e) * 0.55;
      } else {
        /* gift floats up and fades in by scale */
        oy = -(1 - ee) * 0.55;
        sc = Math.max(0.001, easeBackSoft(e));
        spinExtra = (1 - ee) * 0.7;
      }
      if (e <= 0) sc = 0.001;
    }
    it2.obj.position.set(it2.cur.x + ox * wT, it2.cur.y + oy * wT, it2.cur.z + oz * wT);
    it2.obj.scale.setScalar(Math.max(0.001, it2.baseScale * sc * decoFade));
    var p = it2.obj.position;
    if (it2.hang){
      /* pendulum sway on the thread, tangential to the trunk */
      var hpl = Math.sqrt(p.x*p.x + p.z*p.z) || 1;
      var hsw = Math.sin(t*1.7 + a.phase) * 0.07 * wT;
      it2.obj.position.x += (-p.z/hpl) * hsw;
      it2.obj.position.z += (p.x/hpl) * hsw;
      if (it2.hangTop){
        /* before its entrance the item is scaled to nothing, so the
           thread collapses to its branch point too — no bare lines
           floating in the sky during the drawing act */
        var li6 = it2.lineIdx * 6;
        hangLinePos[li6]   = it2.hangTop.x;
        hangLinePos[li6+1] = it2.hangTop.y + 0.30;
        hangLinePos[li6+2] = it2.hangTop.z;
        hangLinePos[li6+3] = e <= 0 ? it2.hangTop.x : p.x;
        hangLinePos[li6+4] = e <= 0 ? it2.hangTop.y + 0.30 : p.y + 0.14;
        hangLinePos[li6+5] = e <= 0 ? it2.hangTop.z : p.z;
      }
    }
    if (it2.kind === 'bell'){
      it2.obj.rotation.z = Math.sin(t*2.1 + a.phase) * 0.3 * wT + swing;
      it2.obj.rotation.y = Math.atan2(p.x, p.z) * 0.55;
    } else if (it2.kind === 'bow'){
      it2.obj.rotation.y = Math.atan2(p.x, p.z) * 0.55;
      it2.obj.rotation.z = Math.sin(t*0.9 + a.phase) * 0.06 + swing;
    } else {
      it2.obj.rotation.y += spinExtra * dt * 3;
    }
  }
  hangLineGeo.attributes.position.needsUpdate = true;
  hangLineMat.opacity = decoFade * 0.55 * (decoClock >= 90 ? 1 : clamp01((decoClock - 5.9) / 1.0));
  syncDecoInstances();
  var beadFade = decoFade * ribbonProgVal;
  beadMesh.visible = beadFade > 0.02 && SETTINGS.theme !== 'classic';
  if (beadMesh.visible){
    beadMesh.material.opacity = beadFade * 0.85;
    for (var bdi=0; bdi<DECO_BEADS; bdi++){
      /* shimmer travels DOWN the string (the ice bands' brightness
         wave travels up — opposite phase, so the layers never pulse
         together) */
      var bs4 = 0.5 + 0.5 * Math.sin(t*2.0 + beadU[bdi]*30.0 + beadPhase[bdi]*0.8);
      /* beads light interleaved with the decoration reveal: the
         ignite front rides the decoration clock (6.0-9.6), bottom
         bead first, while bells and gifts surface around it */
      var blit = decoClock >= 90 ? 1 : clamp01((decoClock - (6.0 + beadU[bdi] * 3.6)) / 0.5);
      var bsc = (0.7 + 0.65 * Math.pow(bs4, 3)) * (0.25 + 0.75 * blit);
      beadV.set(beadPos[bdi*3], beadPos[bdi*3+1], beadPos[bdi*3+2]);
      beadS.setScalar(bsc);
      beadM.compose(beadV, beadQ, beadS);
      beadMesh.setMatrixAt(bdi, beadM);
    }
    beadMesh.instanceMatrix.needsUpdate = true;
  }
}

function photoSlotAnchor(i){
  var tt, ang;
  if (i === 0){ tt = 0.34; ang = tt * 26.39 + 0.9; }
  else {
    tt = 0.10 + 0.76 * slotStrat(i);
    ang = tt * 26.39 + 0.9; /* photos hang along the drawing helix */
  }
  tt += (slotRand(i, 1) - 0.5) * 0.07;
  ang += (slotRand(i, 2) - 0.5) * 1.1;
  /* bubbles ride clearly outside the warm bead string (+0.20) so the
     two never overlap on the surface */
  var r = treeRadiusAt(tt) * (1.05 + slotRand(i, 3) * 0.12) + 0.18;
  var y = TREE_BASE_Y + 1.15 + tt * (TREE_H - 1.15) - 0.30 + (slotRand(i, 4) - 0.5) * 0.7;
  return new THREE.Vector3(Math.cos(ang) * r + tipLeanAt(tt), y, Math.sin(ang) * r);
}
/* galaxy: embedded in one of the three arms at a stratified radius
   (never the core), offset across the arm width, own depth */
function photoGalaxyAnchor(i){
  var sr = 2.3 + slotStrat(i) * 4.6 + (slotRand(i, 5) - 0.5) * 0.5;
  var arm = i % 3;
  var th = arm * 2.0944 + sr * 0.5 + (slotRand(i, 6) - 0.5) * 0.36;
  var dx = Math.cos(th) * sr, dy = Math.sin(th) * sr;
  var z = dy * 0.40 + 1.0 + (slotRand(i, 7) - 0.5) * 1.2;
  z = Math.max(-2.5, Math.min(3.2, z));
  return { pos: new THREE.Vector3(dx, GALAXY_CY + dy * 0.74, z), r: sr };
}
/* heart: three quarters ride the outline itself (golden-angle order
   around the curve, jittered), the rest fill sparsely inside */
function photoHeartAnchor(i){
  var onRim = slotRand(i, 8) < 0.74;
  var hu = ((i * 0.61803 + slotRand(i, 9) * 0.35) % 1) * Math.PI * 2;
  var hs = onRim ? 0.97 + slotRand(i, 10) * 0.07
                 : 0.45 + slotRand(i, 10) * 0.35;
  var hp = heartXY(hu);
  return new THREE.Vector3(hp[0] * HEART_SCALE * hs,
                           hp[1] * HEART_SCALE * hs + HEART_CY,
                           1.5 + (slotRand(i, 11) - 0.5) * 0.9);
}

/* photo anchors live in the 3D layer; records created before the
   scene exists get their slots synced here */
function syncPhotoAnchors(){
  photos.forEach(function(rec){
    if (rec.tree) return;
    var gal = photoGalaxyAnchor(rec.slot);
    rec.tree = photoSlotAnchor(rec.slot);
    rec.scat = gal.pos; rec.scatR = gal.r;
    rec.heart = photoHeartAnchor(rec.slot);
    rec.cur = rec.tree.clone();
  });
}
hookSyncPhotos = syncPhotoAnchors;
var controlsEl = document.querySelector('.controls');

var bubbleV = new THREE.Vector3(), bubbleScatV = new THREE.Vector3();
function updateBubbles(t){
  var show = !viewerOpen && (introDone || introTimeCur >= 6.4);
  var n = photos.length;
  var cap = effectivePhotoCount();
  var gf = cap <= 16 ? 1 : Math.max(0.62, Math.pow(16 / cap, 0.4));
  var revealStep = Math.min(0.3, 2.6 / Math.max(1, cap - 1));
  var wS = morphCur, wH = heartCur;
  var wT = Math.max(0, 1 - wS - wH);
  var galA = t * 0.035, galC = Math.cos(galA), galS = Math.sin(galA);
  for (var bi3=0; bi3<n; bi3++){
    var rec = photos[bi3];
    var el = rec.el;
    if (!show || bi3 >= cap || !rec.cur){ el.style.opacity = '0'; el.style.pointerEvents = 'none'; continue; }
    /* act 3: bubbles float in one by one (embedded photos first); the same
       clock drives the compressed replay on return to the tree */
    var revealE = clamp01((decoClock - (11.3 + bi3 * revealStep)) / 0.75);
    if (revealE <= 0){ el.style.opacity = '0'; el.style.pointerEvents = 'none'; continue; }
    /* heart-form anchor: the bubble's own slot on the outline */
    decoTargetV.copy(rec.heart).multiplyScalar(wH);
    /* galaxy anchors ride the arm rotation, keeping their depth */
    var dx = rec.scat.x, dy = rec.scat.y - GALAXY_CY;
    bubbleScatV.set(dx*galC - dy*galS, GALAXY_CY + dx*galS + dy*galC, rec.scat.z);
    decoTargetV.addScaledVector(rec.tree, wT).addScaledVector(bubbleScatV, wS);
    decoTargetV.y += Math.sin(t*0.8 + rec.phase) * (0.06 + 0.16 * wS);
    decoTargetV.x += Math.cos(t*0.55 + rec.phase*1.3) * 0.10 * wS;
    rec.cur.lerp(decoTargetV, 0.055);
    bubbleV.copy(rec.cur);
    treeGroup.localToWorld(bubbleV);
    var distC = camera.position.distanceTo(bubbleV);
    var worldZ = bubbleV.z;
    bubbleV.project(camera);
    if (bubbleV.z > 1 || bubbleV.z < -1){ el.style.opacity = '0'; el.style.pointerEvents = 'none'; continue; }
    var sx = (bubbleV.x * 0.5 + 0.5) * window.innerWidth;
    var sy2 = (-bubbleV.y * 0.5 + 0.5) * window.innerHeight;
    /* keep bubbles clear of the bottom button bar and the guide
       bubble: soft compression near those zones, never a hard jump */
    var vpW = window.innerWidth, vpH = window.innerHeight;
    var btnTop = vpH - controlsEl.offsetHeight - 36;
    if (sy2 > btnTop) sy2 = btnTop + (sy2 - btnTop) * 0.22;
    if (vpW < 760){
      var gbTop = btnTop - 107;
      if (sx > vpW * 0.52 && sy2 > gbTop && sy2 < btnTop)
        sy2 = gbTop - (sy2 - gbTop) * 0.15 - 6;
    } else if (sx > vpW - 295 && sy2 > vpH * 0.34 && sy2 < vpH * 0.62){
      sx = (vpW - 295) - (sx - (vpW - 295)) * 0.2;
    }
    /* depth grading: near bubbles large and bright, far ones small and
       dim behind the foliage — never pasted flat on top */
    var depthF = Math.max(0, Math.min(1, (worldZ + 5) / 10));
    var behind = worldZ < -0.6;
    var vpF = window.innerWidth < 760 ? 1.22 : 1;
    var galSizeF = 1 - wS * 0.18 * Math.min(1, rec.scatR / 8);
    /* tree form caps bubbles strictest so the tree body stays clear */
    var formF = 0.95 * wT + 1.0 * wS + 1.0 * wH;
    var revealSc = 0.55 + 0.45 * easeBackSoft(revealE);
    var sc = rec.size * rec.depthScale * gf * vpF * (15.5 / Math.max(7, distC)) * (0.70 + 0.38 * depthF) * galSizeF * formF * revealSc;
    sc = Math.max(17, Math.min(sc, Math.min(92, window.innerWidth * 0.13)));
    el.style.width = sc + 'px';
    el.style.height = sc + 'px';
    el.style.transform = 'translate(-50%,-50%) translate(' + sx.toFixed(1) + 'px,' + (sy2 + (1 - revealE) * 30).toFixed(1) + 'px)';
    el.style.opacity = ((0.18 + 0.82 * depthF) * revealE).toFixed(2);
    el.style.pointerEvents = behind ? 'none' : 'auto';
    el.style.zIndex = behind ? '1' : '3';
  }
}

/* ================= settings panel / themes / bell music =================
   Every control drives a live value: sliders reach uniforms, draw ranges
   and visibility; toggles reach objects; theme mixes baked dual colours. */
var THEME_UNIFORMS = [mainUniforms, mainHaloUniforms, sparkUniforms, galUniforms,
  ribbonUniforms, ribbonHaloUniforms, heartUniforms].concat(extraMats);

/* ---------- star-track tree: three more interleaved light bands ----------
   The signature of this work is not one ribbon but four ice-blue /
   silver helices weaving around each other, wide at the base and
   narrowing to the tip, with fine stardust between them. Bands 2-4
   ride band 1's shader, reveal front and ignite front (RIBBON_ALL),
   each with its own phase so the helices cross instead of stacking. */
function makeExtraRibbon(phase, rOff, count, sizeMul, cols){
  var curve = helixCurve(phase, rOff);
  var pos = new Float32Array(count*3), colA = new Float32Array(count*3),
      colB = new Float32Array(count*3), siz = new Float32Array(count),
      pha = new Float32Array(count), uu = new Float32Array(count),
      tan = new Float32Array(count*3);
  var cc2 = new THREE.Color();
  for (var i=0;i<count;i++){
    var ru = Math.pow(Math.random(), 0.92);
    var rp = curve.getPointAt(ru);
    var rt = curve.getTangentAt(ru);
    var ax1 = new THREE.Vector3(rp.x, 0, rp.z);
    if (ax1.lengthSq() < 0.0001) ax1.set(1,0,0);
    ax1.normalize();
    ax1.addScaledVector(rt, -ax1.dot(rt));
    if (ax1.lengthSq() < 0.0001) ax1.set(1,0,0);
    ax1.normalize();
    var ax2 = new THREE.Vector3().crossVectors(rt, ax1).normalize();
    var bandW = 0.42 * (1 - ru) + 0.16 * ru;
    var across = (Math.random() + Math.random() - 1) * bandW * 0.5;
    var lift = (Math.random() + Math.random() - 1) * bandW * 0.16;
    pos[i*3]   = rp.x + ax1.x*across + ax2.x*lift;
    pos[i*3+1] = rp.y + ax1.y*across + ax2.y*lift;
    pos[i*3+2] = rp.z + ax1.z*across + ax2.z*lift;
    tan[i*3]=rt.x; tan[i*3+1]=rt.y; tan[i*3+2]=rt.z;
    cc2.setHex(cols[Math.floor(Math.random()*cols.length)]);
    cc2.multiplyScalar(1.35 + Math.random()*0.4);
    colA[i*3]=cc2.r; colA[i*3+1]=cc2.g; colA[i*3+2]=cc2.b;
    colB[i*3]=cc2.r; colB[i*3+1]=cc2.g; colB[i*3+2]=cc2.b;
    siz[i] = (2.0 + Math.random()*1.2) * sizeMul;
    pha[i] = Math.random()*Math.PI*2;
    uu[i] = ru;
  }
  var g2 = new THREE.BufferGeometry();
  g2.setAttribute('position', new THREE.BufferAttribute(pos,3));
  g2.setAttribute('aColor', new THREE.BufferAttribute(colA,3));
  g2.setAttribute('aColorAlt', new THREE.BufferAttribute(colB,3));
  g2.setAttribute('aSize', new THREE.BufferAttribute(siz,1));
  g2.setAttribute('aPhase', new THREE.BufferAttribute(pha,1));
  g2.setAttribute('aU', new THREE.BufferAttribute(uu,1));
  g2.setAttribute('aTan', new THREE.BufferAttribute(tan,3));
  var u2 = { uTime:{value:0}, uTex:{value:dustTex}, uDim:{value:1}, uProgress:{value:0},
             uSizeMul:{value:1}, uTheme:{value:1}, uIgnite:{value:0} };
  var m2 = new THREE.ShaderMaterial({ uniforms: u2, transparent:true, depthWrite:false,
    blending:THREE.AdditiveBlending, vertexShader: RIBBON_VERT, fragmentShader: RIBBON_FRAG });
  var pts2 = new THREE.Points(g2, m2);
  pts2.frustumCulled = false;
  pts2.renderOrder = 5;
  ribbonGroup.add(pts2);
  var rm2 = m2.clone();
  var rp22 = new THREE.Points(g2, rm2);
  rp22.frustumCulled = false; rp22.renderOrder = 1;
  reflGroup.add(rp22);
  RIBBON_REFL.push(rm2.uniforms);
  RIBBON_ALL.push({ u: u2, dimK: 0.92 });
  THEME_UNIFORMS.push(u2);
  return pts2;
}
var ICE_BAND_COLS = [0xEAF6FF, 0xBFE0FF, 0x9FD0FF, 0xD8ECFF, 0x8FC4F5];
makeExtraRibbon(2.1, 0.30, Math.round(1500 * Q_TREE), 0.95, ICE_BAND_COLS);
makeExtraRibbon(4.2, 0.18, Math.round(1500 * Q_TREE), 0.90, ICE_BAND_COLS);
makeExtraRibbon(1.05, 0.42, Math.round(1100 * Q_TREE), 0.85, ICE_BAND_COLS);
function applyTheme3D(name){
  var pink = name === 'pink', silver = name === 'silver', ice = name === 'ice';
  var dustBody = pink || silver || ice; /* silver + ice ride the dust body */
  THEME_UNIFORMS.forEach(function(u){
    if (u.uTheme) u.uTheme.value = dustBody ? 1 : 0;
    if (u.uSilver) u.uSilver.value = (silver || ice) ? 1 : 0;
  });
  setAltMode((silver || ice) ? 'silver' : 'pink');
  /* the landscape layer is shared by all three themes untouched; only
     the snow pool tint and the tree-side lights follow the theme */
  scene.background.setHex(pink ? 0x0D0F1E : (silver ? 0x070D1A : 0x0A141C));
  scene.fog.color.setHex(pink ? 0x0D0F1E : (silver ? 0x070D1A : 0x0A141C));
  if (silver) snowUniforms.uPoolColor.value.setRGB(0.78, 0.72, 0.60);
  else if (pink) snowUniforms.uPoolColor.value.setRGB(0.85, 0.52, 0.55);
  else snowUniforms.uPoolColor.value.setRGB(0.95, 0.66, 0.32);
  ambientLight.color.setHex(pink ? 0x8a6a86 : (silver ? 0xa8bdd4 : 0x9db8a4));
  ambientLight.intensity = pink ? 0.65 : 0.75;
  keyLight.color.setHex(pink ? 0xFFD9E8 : (silver ? 0xEAF2FF : 0xF0C75E));
  rimLight.color.setHex(pink ? 0x8a6aff : (silver ? 0x1F8A70 : 0x1A6B3C));
  rimLight.intensity = pink ? 0.5 : 0.65;
  frontLight.color.setHex(pink ? 0xFFF3F6 : (silver ? 0xF2F7FF : 0xfff1cf));
  pinkLight.color.setHex(pink ? 0xF6C6DA : (silver ? 0xBFD9F2 : 0xE9C87E));
  dirLight.color.setHex(pink ? 0xFFE3EE : (silver ? 0xF2F7FF : 0xfff1d6));
  fillLight.color.setHex(pink ? 0xD8BFD2 : (silver ? 0xcfe0f0 : 0xd8e6da));
  backdropGlow.material.color.setHex(pink ? 0xF2A9C6 : (silver ? 0xB9D2EA : 0xE9C87E));
  treeBackGlow.material.color.setHex(pink ? 0xF2A9C6 : (silver ? 0xB9D2EA : 0xE9B96A));
  heartGlow.material.color.setHex(pink ? 0xF6C6DA : (silver ? 0xF3DCE8 : 0xF0C75E));
  heartDustRing.material.color.setHex(pink ? 0xF6C6DA : (silver ? 0xEAD9E4 : 0xF0C75E));
  reflectDisc.material.color.setHex(pink ? 0x1B1026 : (silver ? 0x101C2A : 0x0B2018));
  ground.material.color.setHex(pink ? 0xF2A9C6 : (silver ? 0xDCEBF8 : 0xF0C75E));
  ground.material.opacity = pink ? 0.05 : (silver ? 0.06 : 0.09);
  nebulaCore.material.color.setHex(pink ? 0xF6C6DA : (silver ? 0xDCEBF8 : 0xF0C75E));
  coreSprite.material.color.setHex(pink ? 0xFFF0F6 : 0xffffff);
  flashSprite.material.color.setHex(pink ? 0xFBDCE9 : (silver ? 0xEAF2FF : 0xfff3d0));
  fragSprite.material.color.setHex(pink ? 0xFFF0F6 : (silver ? 0xF4F9FF : 0xfff2d8));
  fragHalo.material.color.setHex(pink ? 0xF2A9C6 : (silver ? 0xB9D2EA : 0xffc98a));
  /* tree body implementation: dust fleece (additive, dust sprite) for
     pink and silver vs classic pine-needle clusters (normal blending) */
  mainMat.blending = dustBody ? THREE.AdditiveBlending : THREE.NormalBlending;
  mainMat.needsUpdate = true;
  reflectionMat.blending = dustBody ? THREE.AdditiveBlending : THREE.NormalBlending;
  reflectionMat.needsUpdate = true;
  pinkDustPoints.visible = false; /* star-track tree: no fleece body — the bands carry the tree */
  /* decoration palette follows the theme: silver / ice blue / cold gold */
  bowMat.color.setHex(pink ? 0xE79BB8 : (silver ? 0xAFC6DC : 0xC0272D));
  bowMat.emissive.setHex(pink ? 0x5e1f38 : (silver ? 0x24384c : 0x4a0a10));
  bowMat.sheenColor.setHex(pink ? 0xFBDCE9 : (silver ? 0xEAF4FF : 0xd97a88));
  bowDarkMat.color.setHex(pink ? 0xB85C84 : (silver ? 0x6E87A3 : 0x7e1a20));
  bowDarkMat.emissive.setHex(pink ? 0x45162a : (silver ? 0x182838 : 0x38070b));
  bowDarkMat.sheenColor.setHex(pink ? 0xE88BB4 : (silver ? 0xB9D2EA : 0xc25a66));
  bowHiMat.color.setHex(pink ? 0xFBDCE9 : (silver ? 0xEAF4FF : 0xd97a88));
  bowHiMat.emissive.setHex(pink ? 0x8a4a66 : (silver ? 0x3d5a76 : 0x7e2a36));
  bellMat.color.setHex(pink ? 0xF2A9C6 : (silver ? 0xDDE6EE : 0xF0C75E));
  bellMat.emissive.setHex(pink ? 0x6a2438 : (silver ? 0x3a4a5c : 0x7a520c));
  bellClapMat.color.setHex(pink ? 0xC98AA6 : (silver ? 0xC9A86A : 0x6a7a4a));
  beadMesh.material.color.setHex(silver ? 0xE4F0FF : 0xFFE3EE);
  updateGiftInstanceColors(name);
  /* ground/background particle colours swap with the theme */
  starGeo.setAttribute('color', silver ? starColSilverAttr : (pink ? starColAltAttr : starColAttr));
  fanGeo.setAttribute('color', silver ? fanColSilverAttr : (pink ? fanColAltAttr : fanColAttr));
  dustGeo.setAttribute('color', silver ? dustColSilverAttr : (pink ? dustColAltAttr : dustColAttr));
  bokehSprites.forEach(function(sp){
    sp.material.color.setHex(silver ? sp.userData.silver
      : (pink ? sp.userData.pink : sp.userData.classic));
  });
  if (ice){
    /* the star-track palette: deep violet-blue night, ice water pool,
       silver-blue lights with a violet rim */
    scene.background.setHex(0x0A0924);
    scene.fog.color.setHex(0x0A0924);
    snowUniforms.uPoolColor.value.setRGB(0.40, 0.60, 0.98);
    ambientLight.color.setHex(0x8fa3cc); ambientLight.intensity = 0.7;
    keyLight.color.setHex(0xDCEBFF);
    rimLight.color.setHex(0x7A5CFF); rimLight.intensity = 0.55;
    frontLight.color.setHex(0xF2F7FF);
    pinkLight.color.setHex(0x9FB8FF);
    dirLight.color.setHex(0xEAF2FF);
    fillLight.color.setHex(0xC9D4F2);
    backdropGlow.material.color.setHex(0xB9A8FF);
    treeBackGlow.material.color.setHex(0xAFC8FF);
    heartGlow.material.color.setHex(0xDCEBFF);
    heartDustRing.material.color.setHex(0xDCEBFF);
    reflectDisc.material.color.setHex(0x0E1830);
    ground.material.color.setHex(0xBFD9F2);
    ground.material.opacity = 0.05;
    nebulaCore.material.color.setHex(0xDCEBF8);
    bellMat.color.setHex(0xF0C75E); bellMat.emissive.setHex(0x7a520c); bellMat.emissiveIntensity = 0.55;
    bellClapMat.color.setHex(0xC9A86A);
    beadMesh.material.color.setHex(0xFFFFFF);
    updateGiftInstanceColors('silver');
    starGeo.setAttribute('color', starColSilverAttr);
    fanGeo.setAttribute('color', fanColSilverAttr);
    dustGeo.setAttribute('color', dustColSilverAttr);
    bokehSprites.forEach(function(sp){ sp.material.color.setHex(sp.userData.silver); });
  }
}
hookApplyTheme = applyTheme3D;
function applySettings3D(){
  dustDim = SETTINGS.brightness * 0.35;
  renderer.toneMappingExposure = 0.55 * (0.72 + 0.28 * SETTINGS.brightness);
  THEME_UNIFORMS.forEach(function(u){ if (u.uNebulaDim) u.uNebulaDim.value = SETTINGS.nebula * 0.2; });
  softGlowVal = SETTINGS.glow * 0.15;
  if (bloomPass) bloomPass.strength = BLOOM.strength * SETTINGS.glow * 0.05;
  var d = SETTINGS.stardust * 0.3;
  starGeo.setDrawRange(0, 0);
  snowFar.geo.setDrawRange(0, Math.floor(snowFar.count * d));
  snowNear.geo.setDrawRange(0, Math.floor(snowNear.count * d));
  galGeo.setDrawRange(0, Math.floor(GALAXY_COUNT * d));
  fanGeo.setDrawRange(0, Math.floor(FAN_COUNT * d));
  decoItems.forEach(function(it){
    it.obj.visible = it.rank <= Math.max(1, Math.round(it.kindTotal * SETTINGS.decoFrac));
  });
  beadMesh.count = Math.max(1, Math.floor(DECO_BEADS * SETTINGS.decoFrac));
  crystalPoints.visible = SETTINGS.crystal;
  fanPoints.visible = SETTINGS.fan;
  reflectDisc.visible = SETTINGS.reflection;
}
hookApplySettings = applySettings3D;
/* ================= intro: the star-track entrance (~7s, skippable) =================
   A bright star flies in trailing light dust, spirals up from the
   ground and DRAWS the tree: particles deposit along its trail into
   the ice-blue spiral bands while the growth front chases its
   height. At the tip it bursts once and settles as the topper star;
   bells, gifts, snowflakes and red/gold points then surface along
   the spiral, photo bubbles float in, and the Merry Christmas
   script title fades in last. (The original four-act production
   notes follow below, kept as history:)
   Act 1 (0-6.0s, 40%): stardust gathers into the complete tree — pine
     clusters, gold dust, crystal tips and the dark outline of the light
     string. No decorations, no bubbles, no heart yet. The ground galaxy
     disc settles underneath as a quiet overture.
   Act 2 (6.0-11.25s, 35%): decorations land one kind at a time — bows
     arc in, bells drop and swing, gifts float up, then the gold string
     ignites bead by bead along its spiral. Gaps between kinds.
   Act 3 (11.25-13.5s, 15%): photo bubbles float in one by one, the
     embedded photos first.
   Act 4 (13.5-15.0s, 10%): a held beat, then the heart ignites last
     with one pulse; text fades in and the steady slow spin begins.
   Mobile compresses time x0.72, never drops an act. Skippable anytime. */
var introScale = 1; /* the star-track entrance runs ~7s on every device */
var growCur = -0.05, headYCur = -999, headBoostCur = 0;
var heartFlash = 0, heartLit = false, galExtra = 0;
var sideTextEl = document.getElementById('sideText');
var skipBtn = document.getElementById('btnSkip');
skipBtn.classList.add('on');
function clamp01(x){ return Math.max(0, Math.min(1, x)); }
function easeOut(x){ return 1 - Math.pow(1-x, 3); }
function easeBack(x){ var c = 1.35; return 1 + (c+1)*Math.pow(x-1,3) + c*Math.pow(x-1,2); }
var camPosV = new THREE.Vector3(), camLookV = new THREE.Vector3(), tmpV = new THREE.Vector3();
function evalIntroCam(it, starT){
  /* the camera rises with the drawing star, then settles home as the
     decorations land — one continuous move, no cuts */
  var settle = clamp01((it - 4.6) / 1.8);
  settle = settle * settle * (3 - 2 * settle);
  var y = 1.15 + starT * 2.9;
  var ly = 0.4 + starT * 5.6;
  var z = camBaseZ * 1.12;
  camPosV.set(0, y + (2.6 - y) * settle, z + (camBaseZ - z) * settle);
  camLookV.set(0, ly + (2.35 - ly) * settle, 0);
  camera.position.copy(camPosV);
  camera.lookAt(camLookV);
}
function snapCameraHome(){
  camera.position.set(0, 2.6, camBaseZ);
  camera.lookAt(0, 2.35, 0);
}
function finishIntro(){
  growCur = 1.02; heartScale = 1; heartFlash = 0;
  decoClock = 99; replayT0 = -1;
  setRibbonProgress(1);
  setStringIgnite(1);
  galUniforms.uBurst.value = 0;
  coreSprite.visible = false; flashSprite.visible = false;
  shockRing.visible = false; baseRing.visible = false; heartRing.visible = false;
  fragSprite.visible = false; fragHalo.visible = false; fragTrail.visible = false;
  drawStar.visible = false;
  trailPts.visible = false; trailSpark.visible = false;
  headBoostCur = 0; headYCur = -999;
  document.body.classList.add('intro-finished');
  sideTextEl.classList.add('show');
  guideBubbleEl.classList.add('show');
  skipBtn.classList.remove('on');
  skipBtn.style.display = 'none';
  snapCameraHome();
}
function skipIntro(){
  if (introDone) return;
  introDone = true;
  lastSkipAt = Date.now();
  finishIntro();
}
canvas.addEventListener('pointerdown', function(){ if (!introDone) skipIntro(); });

hookSkipIntro = skipIntro;
/* ================= animation loop ================= */
clock = new THREE.Clock();
var reduced = window.matchMedia && window.matchMedia('(prefers-reduced-motion: reduce)').matches;

function animate(){
  requestAnimationFrame(animate);
  var dt = Math.min(clock.getDelta(), 0.05);
  var t = clock.elapsedTime;

  /* ---- intro: four acts on the scaled clock (see intro state) ---- */
  var burstTarget = 0;
  if (introDone){ galUniforms.uBurst.value += (0 - galUniforms.uBurst.value)*Math.min(1,dt*1.2); if(burstCur>0.25) burstCur=0.25; if(heartFlash>0.25) heartFlash=0.25; flashSprite.visible=false; coreSprite.visible=false; shockRing.visible=false; }
  if (!introDone){
    var it = t / introScale;
    introTimeCur = it;
    decoClock = it;
    /* star-track entrance (~7s): a bright star flies in, spirals up
       from the ground drawing the tree band by band — particles
       deposit along its light (the uGrow front and the ribbon reveal
       chase the star's height) — it bursts at the tip and settles as
       the topper star; decorations then surface along the spiral and
       the script title fades in last */
    var drawRaw = clamp01(it / 4.6);
    var curveU = drawRaw * 0.78 + (drawRaw * drawRaw * (3 - 2 * drawRaw)) * 0.22;
    var starPos = flyCurve.getPointAt(Math.min(1, curveU));
    var starT = clamp01((curveU - FLY_USTART) / (1 - FLY_USTART));
    drawStar.position.copy(starPos);
    drawStar.visible = it < 5.15;
    var starIn = clamp01(it / 0.4), starOut = 1 - clamp01((it - 4.85) / 0.3);
    drawStarCore.material.opacity = 0.95 * starIn * starOut;
    drawStarCross.material.opacity = 0.9 * starIn * starOut;
    drawStarHalo.material.opacity = 0.5 * starIn * starOut;
    var starPulse = 1 + 0.16 * Math.sin(it * 7.0);
    drawStarCross.scale.set(2.3 * starPulse, 2.3 * starPulse, 1);
    /* the light trail: dust points along the flown path, fading once
       the tree stands drawn */
    trailGeo.setDrawRange(0, Math.floor(TRAIL_N * clamp01(curveU * 1.02)));
    var trailFade = 1 - clamp01((it - 4.7) / 0.9);
    trailPts.visible = trailFade > 0.02;
    trailSpark.visible = trailPts.visible;
    trailPts.material.opacity = 0.95 * trailFade;
    trailSpark.material.opacity = 0.8 * trailFade;
    /* deposit: the growth front and the band reveal chase the star */
    growCur = -0.05 + starT * 1.07;
    headYCur = starPos.y;
    headBoostCur = it < 4.7 ? 1.15 : Math.max(0, 1.15 - (it - 4.7) * 3);
    setRibbonProgress(clamp01(starT * 1.04));
    setStringIgnite(clamp01((starT - 0.55) / 0.45));
    galUniforms.uBurst.value = clamp01((it - 0.4) / 3.2);
    coreSprite.visible = false;
    fragSprite.visible = false; fragHalo.visible = false; fragTrail.visible = false;
    shockRing.visible = false; baseRing.visible = false;
    /* arrival: one bright burst at the tip as the star becomes the topper */
    var flashU = clamp01((it - 4.6) / 0.85);
    if (flashU > 0 && flashU < 1){
      flashSprite.visible = true;
      flashSprite.position.copy(heartGroup.position);
      var fs2 = 1.5 + flashU * 6.5;
      flashSprite.scale.set(fs2, fs2, 1);
      flashSprite.material.opacity = Math.sin(flashU * Math.PI) * 0.85;
      heartRing.visible = true;
      var hrs2 = 0.6 + flashU * 3.2;
      heartRing.scale.set(hrs2, hrs2, 1);
      heartRing.material.opacity = (1 - flashU) * 0.5;
    } else {
      flashSprite.visible = false; heartRing.visible = false;
    }
    heartScale = clamp01((it - 4.75) / 0.65);
    if (it >= 4.75 && !heartLit){ heartLit = true; heartFlash = 1; }
    /* decorations + bubbles ride the compressed decoration clock */
    decoClock = it < 5.2 ? it * 0.5 : 6.0 + (it - 5.2) / 1.6 * 5.9;
    if (it > 6.55){
      sideTextEl.classList.add('show'); guideBubbleEl.classList.add('show');
      document.body.classList.add('intro-finished');
    }
    evalIntroCam(it, starT);
    if (it >= 7.0){
      introDone = true;
      finishIntro();
    }
  } else if (replayT0 >= 0){
    /* compressed replay of acts 2-3 on return to the tree (~3.2s) */
    decoClock = 6.0 + (t - replayT0) * 2.34;
    setStringIgnite(clamp01((decoClock - 10.45) / 0.8));
    heartScale = clamp01((decoClock - 12.95) / 0.55);
    if (decoClock >= 13.5 && heartFlash <= 0 && heartScale >= 1) heartFlash = 0.8;
    if (decoClock >= 13.55){ replayT0 = -1; decoClock = 99; heartScale = 1; setStringIgnite(1); }
  }
  var morphTarget = (mode === MODE.SCATTER) ? 1 : 0;
  if (introDone) morphCur += (morphTarget - morphCur) * Math.min(1, dt*2.2);
  var heartTarget = (mode === MODE.HEART) ? 1 : 0;
  heartCur += (heartTarget - heartCur) * Math.min(1, dt*1.7);
  burstCur += (burstTarget - burstCur) * Math.min(1, dt* (burstTarget > burstCur ? 7.0 : 1.6));
  var breathe = 1 + 0.07 * Math.sin(t*0.9);

  mainUniforms.uTime.value = t;
  mainUniforms.uMorph.value = morphCur;
  mainUniforms.uHeart.value = heartCur;
  mainUniforms.uBurst.value = burstCur;
  mainUniforms.uBreathe.value = breathe;
  mainUniforms.uDim.value = dustDim * 0.5; /* star-track: faint stardust volume, bands carry the silhouette */
  sparkUniforms.uDim.value = 0;
  mainHaloUniforms.uDim.value = 0;
  mainUniforms.uGrow.value = growCur; mainUniforms.uHeadY.value = headYCur; mainUniforms.uHeadBoost.value = headBoostCur;
  mainHaloUniforms.uGrow.value = growCur; mainHaloUniforms.uHeadY.value = headYCur; mainHaloUniforms.uHeadBoost.value = headBoostCur;
  sparkUniforms.uGrow.value = growCur; sparkUniforms.uHeadY.value = headYCur; sparkUniforms.uHeadBoost.value = headBoostCur;
  galUniforms.uTime.value = t;
  if (heartFlash > 0) heartFlash = Math.max(0, heartFlash - dt * 0.75);
  heartUniforms.uFlash.value = 0;
  sparkUniforms.uTime.value = t;
  sparkUniforms.uMorph.value = morphCur;
  sparkUniforms.uHeart.value = heartCur;
  sparkUniforms.uBurst.value = burstCur;
  sparkUniforms.uBreathe.value = breathe;
  mainHaloUniforms.uTime.value = t;
  mainHaloUniforms.uMorph.value = morphCur;
  mainHaloUniforms.uHeart.value = heartCur;
  mainHaloUniforms.uBurst.value = burstCur;
  mainHaloUniforms.uBreathe.value = breathe;
  keyLight.intensity = 0.7 + 0.15 * Math.sin(t*0.9);
  pinkLight.intensity = 0.3 + 0.1 * Math.sin(t*0.9 + 1.3);
  for (var em=0; em<extraMats.length; em++){
    var eu = extraMats[em];
    eu.uTime.value = t;
    eu.uMorph.value = morphCur;
    eu.uHeart.value = heartCur;
    eu.uBurst.value = burstCur;
    eu.uDim.value = dustDim;
    eu.uGrow.value = growCur;
    eu.uHeadY.value = headYCur;
    eu.uHeadBoost.value = headBoostCur;
  }
  auroraUniforms.uTime.value = t;
  snowUniforms.uTime.value = t;
  var moonDist = camera.position.z + 42.5;
  var moonHalfH = Math.tan(0.480) * moonDist;
  moonMesh.position.x = Math.max(6, Math.min(26, moonHalfH * camera.aspect * 0.80));
  moonMesh.position.y = Math.min(24, 2.35 + moonHalfH * 0.74);
  galaxyGroup.rotation.y = t * 0.03 + galExtra;
  galaxyGroup.visible = heartCur < 0.5;
  /* blue galaxy core + mirrored tree reflection follow their settings */
  nebulaCore.material.opacity = morphCur * 0.55 * SETTINGS.nebula;
  var flakeOn = SETTINGS.deco ? clamp01((decoClock - 6.4) / 1.4) * treeFormFade() : 0;
  flakeMat.opacity = flakeOn * (0.75 + 0.25 * Math.sin(t * 2.1));
  flakePoints.visible = flakeOn > 0.02;
  flakePoints.rotation.y = t * 0.05;
  var nebScale = 5.4 + 0.35 * Math.sin(t * 0.8);
  nebulaCore.scale.set(nebScale, nebScale, 1);
  nebulaCore.visible = morphCur > 0.03;
  reflGroup.visible = SETTINGS.reflection && growCur > 0.4 && morphCur < 0.45 && heartCur < 0.45;
  reflectionPoints.visible = reflGroup.visible;
  if (reflGroup.visible){
    reflGroup.position.x = Math.sin(t * 0.6) * 0.045; /* ripple drift */
    var ribDimHere = (0.82 + 0.18 * Math.sin(t * 1.35)) * dustDim;
    var ru2 = reflectionMat.uniforms;
    ru2.uTime.value = t; ru2.uMorph.value = morphCur;
    ru2.uHeart.value = heartCur; ru2.uBurst.value = burstCur; ru2.uBreathe.value = breathe;
    ru2.uGrow.value = growCur; ru2.uHeadY.value = headYCur; ru2.uHeadBoost.value = headBoostCur;
    ru2.uTheme.value = 1;
    if (ru2.uSilver) ru2.uSilver.value = 1;
    ru2.uNebulaDim.value = SETTINGS.nebula;
    ru2.uDim.value = 0.13 * dustDim;
    var su2 = sparkReflMat.uniforms;
    su2.uTime.value = t; su2.uMorph.value = morphCur; su2.uHeart.value = heartCur;
    su2.uBurst.value = burstCur; su2.uBreathe.value = breathe;
    su2.uGrow.value = growCur; su2.uHeadY.value = headYCur; su2.uHeadBoost.value = headBoostCur;
    su2.uTheme.value = 1; if (su2.uSilver) su2.uSilver.value = 1;
    su2.uNebulaDim.value = SETTINGS.nebula; su2.uDim.value = 0.13 * dustDim;
    [[ribReflMat, 0.5], [ribHaloReflMat, 0.03]].forEach(function(pair){
      var uu3 = pair[0].uniforms;
      uu3.uTime.value = t;
      uu3.uProgress.value = ribbonUniforms.uProgress.value;
      uu3.uIgnite.value = ribbonUniforms.uIgnite.value;
      uu3.uTheme.value = 1;
      uu3.uDim.value = pair[1] * ribDimHere;
    });
    RIBBON_REFL.forEach(function(uu4){
      uu4.uTime.value = t;
      uu4.uProgress.value = ribbonUniforms.uProgress.value;
      uu4.uIgnite.value = ribbonUniforms.uIgnite.value;
      uu4.uTheme.value = 1;
      uu4.uDim.value = 0.45 * ribDimHere;
    });
  }

  /* the gold string is a tree-form decoration: same fade as the ornaments */
  var ribPulse = (0.82 + 0.18 * Math.sin(t*1.35)) * treeFormFade() * dustDim;
  RIBBON_ALL.forEach(function(rec){
    rec.u.uTime.value = t;
    rec.u.uDim.value = rec.dimK * ribPulse * (rec.dimK < 0.1 ? softGlowVal : 1);
  });
  backdropGlow.material.opacity = 0.004 * softGlowVal
    * (SETTINGS.theme === 'pink' ? 0.6 : (SETTINGS.theme === 'silver' ? 0.75 : 1));
  treeBackGlow.material.opacity = (0.015 + 0.003 * Math.sin(t*0.9)) * softGlowVal
    * (SETTINGS.theme === 'pink' ? 0.55 : (SETTINGS.theme === 'silver' ? 0.7 : 1))
    * (1 - morphCur) * (1 - heartCur)
    * Math.min(1, Math.max(0, growCur * 1.15));
  ribbonGroup.rotation.y = t * 0.05;
  ribbonGroup.visible = treeFormFade() > 0.003;
  dustRing.visible = growCur > 0.1;
  dustRing.rotation.y = -t * 0.03;
  for (var rri=0; rri<rippleRings.length; rri++){
    var rring2 = rippleRings[rri];
    var rp3 = (t * 0.09 + rring2.userData.ph) % 1;
    var rs3 = 1.2 + rp3 * 8.5;
    rring2.scale.set(rs3, rs3, 1);
    rring2.material.opacity = (1 - rp3) * 0.13 * treeFormFade() * (growCur > 0.6 ? 1 : 0);
    rring2.visible = rring2.material.opacity > 0.004;
  }
  var dustArr = dustGeo.attributes.position.array;
  for (var dq=0; dq<DUST_COUNT; dq++){
    dustArr[dq*3+1] = GROUND_Y + 0.7 + Math.sin(t*0.6 + dustPha[dq]) * 0.55;
  }
  dustGeo.attributes.position.needsUpdate = true;
  starfield.rotation.y = t * 0.004;
  for (var bk2=0; bk2<bokehSprites.length; bk2++){
    var bq = bokehSprites[bk2];
    bq.position.x = bq.userData.bx + Math.sin(t*0.07 + bq.userData.ph) * 1.6;
    bq.position.y = bq.userData.by + Math.cos(t*0.05 + bq.userData.ph) * 1.1;
  }
  /* treetop heart: gathers in during the intro, then pulses gently */
  var topperOn = morphCur < 0.6 && heartCur < 0.5 && heartScale > 0.01;
  heartGroup.visible = topperOn;
  var hPulse = 1 + 0.06 * Math.sin(t*2.2);
  heartGroup.scale.setScalar(Math.max(0.001, easeBack(heartScale) * hPulse));
  heartDustRing.rotation.z = t * 0.22;
  heartGlow.material.opacity = (0.07 + 0.03 * Math.sin(t*2.2) + heartFlash * 0.1) * softGlowVal;
  heartUniforms.uTime.value = t;

  if (introDone && handRotY === null && !dragging){
    if (mode === MODE.SCATTER || mode === MODE.HEART){
      var frontY = Math.round(targetRotY / (Math.PI * 2)) * Math.PI * 2;
      targetRotY += (frontY - targetRotY) * Math.min(1, dt * 1.1);
    } else {
      targetRotY += (reduced ? 0.0012 : autoSpin) * (dt*60) * 0.016 * 3.5;
    }
  }
  worldGroup.rotation.y += (targetRotY - worldGroup.rotation.y) * Math.min(1, dt*6);
  worldGroup.rotation.x += (targetRotX - worldGroup.rotation.x) * Math.min(1, dt*6);

  updateMeteor(t);

  var snowLayers = [snowFar, snowNear];
  for (var sl=0; sl<snowLayers.length; sl++){
    var L = snowLayers[sl];
    var sp = L.geo.attributes.position.array;
    for (var s2=0;s2<L.count;s2++){
      sp[s2*3+1] -= dt * L.speed * (0.6 + (s2%5)*0.1);
      sp[s2*3] += Math.sin(t*0.8 + L.phase[s2]) * dt * 0.35;
      if (sp[s2*3+1] < -6) sp[s2*3+1] = 16;
    }
    L.geo.attributes.position.needsUpdate = true;
  }

  if (composer) composer.render(); else renderer.render(scene, camera);
  updateDecorations(t, dt);
  updateGiftBoxes(t, dt);
  updateBubbles(t);
}

/* poster export: one fresh render, photo bubbles composited from
   their DOM positions, title on top */
hookSaveImage = function(){
  return new Promise(function(resolve, reject){
    try {
      if (composer) composer.render(); else renderer.render(scene, camera);
      var src = renderer.domElement;
      var c = document.createElement('canvas');
      c.width = src.width; c.height = src.height;
      var x = c.getContext('2d');
      x.drawImage(src, 0, 0);
      var k = c.width / window.innerWidth;
      photos.forEach(function(rec, idx){
        if (idx >= effectivePhotoCount()) return;
        var r = rec.el.getBoundingClientRect();
        if (!r.width || rec.el.style.opacity === '0') return;
        var img = rec.el.querySelector('img');
        if (!img || !img.complete || !img.naturalWidth) return;
        var cx = (r.left + r.width / 2) * k, cy = (r.top + r.height / 2) * k;
        var rad = (r.width / 2) * k;
        x.save();
        x.beginPath(); x.arc(cx, cy, rad, 0, Math.PI * 2); x.closePath(); x.clip();
        var iw = img.naturalWidth, ih = img.naturalHeight;
        var s = Math.max((rad * 2) / iw, (rad * 2) / ih);
        x.drawImage(img, cx - iw * s / 2, cy - ih * s / 2, iw * s, ih * s);
        x.restore();
        x.beginPath(); x.arc(cx, cy, rad, 0, Math.PI * 2);
        x.lineWidth = Math.max(2, 3 * k); x.strokeStyle = '#D4A24A'; x.stroke();
      });
      x.textAlign = 'center';
      x.fillStyle = 'rgba(255,240,246,.96)';
      x.font = 'italic 700 ' + Math.round(c.width * 0.042) + 'px Georgia, "Times New Roman", serif';
      x.shadowColor = 'rgba(246,198,218,.85)'; x.shadowBlur = 24;
      x.fillText('Merry Christmas', c.width / 2, c.height * 0.085);
      c.toBlob(function(b){ if (b) resolve(b); else reject(new Error('toBlob failed')); }, 'image/png');
    } catch(e){ reject(e); }
  });
};

/* ===== ground gift boxes: tap to open a letter ===== */
/* ===== customized gift contents: photo + coupons ===== */
var GIFT_IMAGE_URI = 'data:image/jpeg;base64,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';
var GIFT_LETTERS = [
  { kicker:'FIRST GIFT', title:'这一张，留给你', to:'亲爱的岚宝：',
    body:'在下着雪的冬天，不管遇到什么事，有你有我在都会安心。\n把这一刻藏进圣诞树下，愿每次打开，都还记得那天的光。',
    sign:'—— 爱你的星', image:GIFT_IMAGE_URI },
  { kicker:'SECOND GIFT', title:'一杯冬天的甜', to:'亲爱的岚宝：',
    body:'新的一岁，愿你更加努力，所有期待如愿，希望你天天开心。\n这一杯奶茶，先替冬天给你一点暖。',
    sign:'—— 爱你的星', couponLabel:'奶茶', coupon:'125096330483941' },
  { kicker:'THIRD GIFT', title:'下一次见面的甜', to:'亲爱的岚宝：',
    body:'把回忆藏进一树星光。\n以后每个冬天，都还想和你一起看雪、看灯、看照片里的我们。\n这份甜，留给我们下次见面。',
    sign:'—— 爱你的星', couponLabel:'冰淇淋', coupon:'182503821473765' }
];
window.__fxGiftLetters = GIFT_LETTERS;
var groundGiftGroup = new THREE.Group();
scene.add(groundGiftGroup);
var giftHitMeshes = [], giftStates = [], giftLetterTimer = null, giftOpening = null;
var giftEnvelopeEl = document.getElementById('giftEnvelope');
var giftBodyGeo = new THREE.BoxGeometry(1.25,.86,1.02);
var giftLidGeo = new THREE.BoxGeometry(1.42,.18,1.16);
var giftRibbonVGeo = new THREE.BoxGeometry(.18,.89,1.05);
var giftRibbonHGeo = new THREE.BoxGeometry(1.28,.89,.16);
var giftLidBandGeo = new THREE.BoxGeometry(.19,.205,1.18);
var giftBowGeo = new THREE.TorusGeometry(.13,.045,8,18);
var giftKnotGeo = new THREE.SphereGeometry(.09,12,10);
var giftPaperGeo = new THREE.BoxGeometry(.76,.5,.025);
var giftPaperMat = new THREE.MeshStandardMaterial({color:0xf6e6c3,roughness:.9,metalness:0,side:THREE.DoubleSide});
var giftHitMat = new THREE.MeshBasicMaterial({transparent:true,opacity:0,depthWrite:false,colorWrite:false});
var GIFT_SPOTS = [
  {x:-3.05,z:-.35,s:.94,ry:.18,body:0x7A1F2B,band:0xD4A24A},
  {x:.05,z:.55,s:1.08,ry:-.06,body:0x14532D,band:0xF0C75E},
  {x:3.05,z:-.25,s:.90,ry:-.20,body:0xE9D8B4,band:0x7A1F2B}
];
function makeGroundGift(idx,cfg){
  var bodyMat = new THREE.MeshStandardMaterial({color:cfg.body,roughness:.66,metalness:.04,emissive:0x180b09,emissiveIntensity:.25});
  var bandMat = new THREE.MeshStandardMaterial({color:cfg.band,roughness:.34,metalness:.38,emissive:0x2a1c08,emissiveIntensity:.22});
  var g = new THREE.Group();
  var baseY = GROUND_Y + .44 * cfg.s;
  g.position.set(cfg.x,baseY,cfg.z);
  g.rotation.y = cfg.ry;
  g.scale.setScalar(cfg.s);
  g.userData.giftIndex = idx;
  g.add(new THREE.Mesh(giftBodyGeo,bodyMat));
  g.add(new THREE.Mesh(giftRibbonVGeo,bandMat));
  g.add(new THREE.Mesh(giftRibbonHGeo,bandMat));
  var lidPivot = new THREE.Group();
  lidPivot.position.set(0,.45,-.58);
  var lid = new THREE.Mesh(giftLidGeo,bodyMat); lid.position.set(0,0,.58); lidPivot.add(lid);
  var lidBand = new THREE.Mesh(giftLidBandGeo,bandMat); lidBand.position.set(0,.01,.58); lidPivot.add(lidBand);
  [-1,1].forEach(function(side){
    var loop = new THREE.Mesh(giftBowGeo,bandMat);
    loop.position.set(side*.15,.18,.58); loop.rotation.z = side*.46;
    lidPivot.add(loop);
  });
  var knot = new THREE.Mesh(giftKnotGeo,bandMat); knot.position.set(0,.18,.58); lidPivot.add(knot);
  g.add(lidPivot);
  var paper = new THREE.Mesh(giftPaperGeo,giftPaperMat);
  paper.position.set(0,.58,0); paper.rotation.x = -.18; paper.visible = false;
  g.add(paper);
  var hit = new THREE.Mesh(new THREE.BoxGeometry(1.85,1.75,1.55),giftHitMat);
  hit.position.y = .34; hit.userData.giftIndex = idx;
  g.add(hit); giftHitMeshes.push(hit);
  groundGiftGroup.add(g);
  giftStates.push({group:g,lid:lidPivot,paper:paper,baseY:baseY,baseScale:cfg.s,open:0,target:0});
}
GIFT_SPOTS.forEach(function(cfg,i){ makeGroundGift(i,cfg); });

function showGiftLetter(idx){
  var c = GIFT_LETTERS[idx] || GIFT_LETTERS[0];
  ['kicker','title','to','body','sign'].forEach(function(k){
    document.getElementById('gift' + k.charAt(0).toUpperCase() + k.slice(1)).textContent = c[k] || '';
  });
  var photo = document.getElementById('giftPhoto');
  var img = document.getElementById('giftPhotoImg');
  if (c.image){ img.src = c.image; photo.classList.add('show'); }
  else { img.removeAttribute('src'); photo.classList.remove('show'); }
  var coupon = document.getElementById('giftCoupon');
  var codeBtn = document.getElementById('giftCode');
  var state = document.getElementById('giftCopyState');
  state.textContent = ''; state.className = 'gift-copy-state';
  codeBtn.classList.remove('copied');
  if (c.coupon){
    document.getElementById('giftCouponLabel').textContent = (c.couponLabel || '礼物') + '券 · 兑换码';
    codeBtn.textContent = c.coupon;
    var icon = document.createElement('span');
    icon.className = 'gift-copy-icon'; icon.setAttribute('aria-hidden','true'); icon.textContent = '⧉';
    codeBtn.appendChild(icon);
    codeBtn.setAttribute('data-code',c.coupon);
    codeBtn.setAttribute('aria-label','复制' + (c.couponLabel || '') + '券码');
    coupon.classList.add('show');
  } else {
    codeBtn.textContent = ''; codeBtn.removeAttribute('data-code');
    coupon.classList.remove('show');
  }
  giftEnvelopeEl.classList.add('show');
  giftEnvelopeEl.setAttribute('aria-hidden','false');
  giftOpening = null;
}
function closeGiftLetter(){
  if (giftLetterTimer){ clearTimeout(giftLetterTimer); giftLetterTimer = null; }
  giftEnvelopeEl.classList.remove('show');
  giftEnvelopeEl.setAttribute('aria-hidden','true');
  giftOpening = null;
  giftStates.forEach(function(s){ s.target = 0; });
}
function openGroundGift(idx){
  if (giftOpening !== null || !giftStates[idx]) return;
  giftOpening = idx;
  giftStates.forEach(function(s,i){ s.target = i === idx ? 1 : 0; });
  giftLetterTimer = setTimeout(function(){ giftLetterTimer = null; showGiftLetter(idx); }, 420);
}
document.getElementById('giftClose').addEventListener('click',closeGiftLetter);


function giftCopyDone(ok){
  var state = document.getElementById('giftCopyState');
  state.textContent = ok ? '已复制' : '复制失败，请长按券码';
  state.className = 'gift-copy-state ' + (ok ? 'ok' : 'fail');
  document.getElementById('giftCode').classList.toggle('copied',ok);
}
function giftExecCopy(code){
  try {
    var ta = document.createElement('textarea');
    ta.value = code; ta.setAttribute('readonly','');
    ta.setAttribute('aria-hidden','true');
    ta.style.position = 'fixed'; ta.style.left = '0'; ta.style.top = '0';
    ta.style.width = '1px'; ta.style.height = '1px'; ta.style.opacity = '0';
    ta.style.pointerEvents = 'none'; ta.style.fontSize = '16px';
    document.body.appendChild(ta);
    ta.focus(); ta.select(); ta.setSelectionRange(0,code.length);
    var ok = document.execCommand('copy');
    document.body.removeChild(ta);
    return !!ok;
  } catch(e){ return false; }
}
function copyGiftCode(){
  var code = document.getElementById('giftCode').getAttribute('data-code') || '';
  if (!code) return;
  var done = false;
  try {
    done = giftExecCopy(code);
  } catch(e){}
  try {
    if (navigator.clipboard && navigator.clipboard.writeText){
      navigator.clipboard.writeText(code).then(
        function(){ giftCopyDone(true); },
        function(){ giftCopyDone(done); }
      );
    } else giftCopyDone(done);
  } catch(e){ giftCopyDone(done); }
}
document.getElementById('giftCode').addEventListener('click',function(e){
  e.stopPropagation(); copyGiftCode();
});

giftEnvelopeEl.addEventListener('click',function(e){ if(e.target === this) closeGiftLetter(); });
document.addEventListener('keydown',function(e){ if(e.key === 'Escape') closeGiftLetter(); });

var giftRay = new THREE.Raycaster(), giftPointer = new THREE.Vector2(), giftDown = null;
canvas.addEventListener('pointerdown',function(e){
  giftDown = {x:e.clientX,y:e.clientY,t:Date.now()};
},true);
canvas.addEventListener('pointerup',function(e){
  if (!giftDown || Date.now() - giftDown.t > 360) return;
  var dx = e.clientX - giftDown.x, dy = e.clientY - giftDown.y;
  if (dx*dx + dy*dy > 144) return;
  giftPointer.x = e.clientX / window.innerWidth * 2 - 1;
  giftPointer.y = -(e.clientY / window.innerHeight) * 2 + 1;
  giftRay.setFromCamera(giftPointer,camera);
  var hits = giftRay.intersectObjects(giftHitMeshes,false);
  if (!hits.length) return;
  var idx = hits[0].object.userData.giftIndex;
  e.preventDefault(); e.stopImmediatePropagation();
  dragging = false;
  if (!introDone) skipIntro();
  openGroundGift(idx);
},true);

var giftTapLayer = document.getElementById('giftTapLayer');
var giftTapButtons = [].slice.call(document.querySelectorAll('.gift-tap'));
var giftTapV = new THREE.Vector3();
giftTapButtons.forEach(function(btn){
  btn.addEventListener('click',function(e){
    e.stopPropagation();
    openGroundGift(parseInt(btn.getAttribute('data-gift-id'),10));
  });
});
function placeGiftTap(i){
  var btn = giftTapButtons[i]; if (!btn) return;
  giftHitMeshes[i].getWorldPosition(giftTapV);
  var p = giftTapV.clone().project(camera);
  btn.style.left = ((p.x+1)/2*window.innerWidth) + 'px';
  btn.style.top = ((1-p.y)/2*window.innerHeight) + 'px';
}
function updateGiftBoxes(t,dt){
  var appear = treeFormFade() * clamp01((growCur - .25) / .45);
  groundGiftGroup.visible = !!SETTINGS.deco && appear > .01;
  giftTapLayer.style.display = groundGiftGroup.visible ? 'block' : 'none';
  if (!groundGiftGroup.visible) return;
  var k = Math.min(1,dt*5);
  for (var i=0;i<giftStates.length;i++){
    var s = giftStates[i];
    s.open += (s.target - s.open) * k;
    s.group.scale.setScalar(s.baseScale * Math.max(.001,appear));
    s.group.position.y = s.baseY + Math.sin(t*1.25+i*1.7)*.018;
    s.lid.rotation.x = -s.open * 1.12;
    s.paper.visible = s.open > .22;
    s.paper.position.y = .52 + s.open * .66;
    placeGiftTap(i);
  }
}
window.__fxGiftInfo = function(){
  var v = new THREE.Vector3();
  return giftStates.map(function(s,i){
    s.group.getWorldPosition(v); var p = v.clone().project(camera);
    return {i:i,world:[v.x,v.y,v.z],screen:[(p.x+1)/2*window.innerWidth,(1-p.y)/2*window.innerHeight],open:s.open};
  });
};
resize();
applyTheme3D(SETTINGS.theme);
applySettings3D();
syncPhotoAnchors();
['coreSprite','flashSprite','shockRing','baseRing','heartRing','fragSprite','fragHalo','fragTrail',
   'flyHead','backdropGlow','treeBackGlow','heartGlow','moonMesh','galaxyGroup','heartDustRing',
   'auroraMesh','snowPoints'].forEach(function(n){ try{ var o=eval(n); if(o && o.visible!==undefined) o.visible=false; }catch(e){} });
glReady = true;
if (window.__fxSignalReady) window.__fxSignalReady();
/* the user may have skipped the intro before the scene finished
   building (init is deferred past first paint): settle everything */
if (introDone) finishIntro();
animate();
}

/* ================= boot =================
   Photo source priority: a forwarded file's embedded photos win on
   first open and are merged into IndexedDB; after that (and for the
   blank template) the IndexedDB list is the truth, restored silently
   in order with no intro replay. Theme: last chosen (localStorage)
   wins, except a forwarded file's first open shows the sender's.
   The 3D scene starts only after this decision settles (with a
   timeout fallback), so a refresh never flashes the intro or the
   empty hint before the restored tree appears. */
(function boot(){
  var embedded = { theme: 'ice', photos: [] };
  try {
    var parsed = JSON.parse(document.getElementById('embeddedState').textContent);
    if (parsed && typeof parsed === 'object') embedded = parsed;
  } catch(e){}
  var embeddedPhotos = [];
  if (Array.isArray(embedded.photos)){
    embeddedPhotos = embedded.photos.filter(function(src){
      return typeof src === 'string' && src;
    }).slice(0, 40);
  }
  var embeddedKey = embeddedPhotos.length ? embeddedFingerprint(embeddedPhotos) : null;
  applyTheme(readStoredTheme() || embedded.theme || 'ice');
  setMode(MODE.TREE);
  applySettings();
  updateEmptyState();

  var bootSettled = false;
  var start3DOnce = function(){
    if (bootSettled) return;
    bootSettled = true;
    /* scene building is heavy; defer it past first paint so the page
       is interactive (and DOMContentLoaded fires) immediately, then
       build inside a guard */
    var start3D = function(){
      document.body.classList.remove('boot-pending');
      try {
        init3D();
      } catch(e) {
        if (window.console && console.warn) console.warn(e);
        showGlFallback();
      }
    };
    if (window.requestAnimationFrame)
      requestAnimationFrame(function(){ setTimeout(start3D, 0); });
    else setTimeout(start3D, 0);
  };
  /* hang the decided list, then start the scene. Restored lists skip
     the four-act intro and land straight in the steady state. */
  var finishBootPhotos = function(list, opts){
    list.forEach(function(src){ addPhoto(src, { persist: false }); });
    if (opts.theme) applyTheme(opts.theme);
    updateEmptyState();
    if (opts.skipIntro) skipIntroUI();
    if (opts.persistAfter) persistPhotos();
    start3DOnce();
  };
  var restoreDone = false;
  var restoreTimer = setTimeout(function(){
    if (restoreDone) return;
    restoreDone = true;
    /* IndexedDB never answered: fall back to whatever the file itself
       carries, session-only, and say so once if photos are at stake */
    if (photos.length){ start3DOnce(); return; }
    if (embeddedPhotos.length){
      importedEmbeddedKey = embeddedKey;
      finishBootPhotos(embeddedPhotos, { theme: embedded.theme || 'ice' });
      warnStorageOnce();
    } else {
      finishBootPhotos([], {});
    }
  }, 2000);
  Promise.resolve(null).then(function(record){
    if (restoreDone) return;
    restoreDone = true;
    clearTimeout(restoreTimer);
    var storedPhotos = null, storedKey = null;
    if (record && Array.isArray(record.photos)){
      storedPhotos = record.photos.filter(function(src){
        return typeof src === 'string' && src;
      }).slice(0, 40);
      storedKey = record.embeddedKey || null;
    }
    if (photos.length){
      /* the visitor already hung photos while storage was loading;
         their live list wins and is what gets persisted */
      importedEmbeddedKey = storedKey;
      persistPhotos();
      start3DOnce();
      return;
    }
    if (embeddedPhotos.length && embeddedKey !== storedKey){
      /* first open of a forwarded file: embedded photos + sender
         theme take priority, intro plays as before, and the set is
         merged into IndexedDB so refreshes keep it */
      importedEmbeddedKey = embeddedKey;
      finishBootPhotos(embeddedPhotos, {
        theme: embedded.theme || 'ice', persistAfter: true
      });
    } else if (storedPhotos){
      /* refresh / return visit: restore silently, in order, straight
         into the steady state — no toast, no intro replay. An empty
         stored list means the visitor cleared their photos; that
         choice sticks too. */
      importedEmbeddedKey = storedKey;
      finishBootPhotos(storedPhotos, { skipIntro: true });
    } else {
      /* blank template, first open: empty tree, intro as before */
      finishBootPhotos([], {});
    }
  }, function(){
    if (restoreDone) return;
    restoreDone = true;
    clearTimeout(restoreTimer);
    photoDbPromise = null;
    /* storage unavailable (private mode etc.): embedded photos still
       show for this session; a blank template just opens blank and
       the warning waits until a save actually fails */
    if (photos.length){ start3DOnce(); return; }
    if (embeddedPhotos.length){
      importedEmbeddedKey = embeddedKey;
      finishBootPhotos(embeddedPhotos, { theme: embedded.theme || 'ice' });
      warnStorageOnce();
    } else {
      finishBootPhotos([], {});
    }
  });
})();
})();


