let scheibeImg = null;
let showOuterZodiacSymbols = false; // Antippen des aeusseren Sternbildrings
const outerZodiacNamesVisible = new Set(); // Namen einzeln ein-/ausblenden
let outerZodiacPress = null;
let showAspectLines = true; // Langes Druecken auf freie Scheibenflaeche schaltet Aspektlinien um.
let emptyDiscPress = null;
const ASPECT_LONG_PRESS_MS = 650;
const OUTER_ZODIAC_LONG_PRESS_MS = 650;
// Ereignisliste: fuenf sichtbare Zeilen, automatischer Datumsfokus und manuelles Scrollen.
const EVENT_VISIBLE_ROWS = 5;
let eventScrollOffset = 0;
let eventFocusDate = "";
let eventManualScroll = false;
let eventScrollBounds = null;
let eventTouchStart = null;

function eventStartDate(item, year) {
  let raw = String(item.datum || item.von || "").trim();
  if (/^\d{2}-\d{2}$/.test(raw)) raw = `${year}-${raw}`;
  const match = raw.match(/^(\d{4})-(\d{2})-(\d{2})$/);
  return match ? new Date(+match[1], +match[2] - 1, +match[3]).getTime() : Infinity;
}
function eventOrderedItems(now) {
  const year = now.getFullYear();
  return (cachedEvents?.items || []).slice().sort((a, b) => eventStartDate(a, year) - eventStartDate(b, year));
}
function eventSyncFocus(now, items) {
  const key = `${now.getFullYear()}-${now.getMonth()}-${now.getDate()}`;
  if (key !== eventFocusDate) {
    eventFocusDate = key;
    eventManualScroll = false;
  }
  if (!eventManualScroll) {
    const today = new Date(now.getFullYear(), now.getMonth(), now.getDate()).getTime();
    let idx = items.findIndex(item => eventStartDate(item, now.getFullYear()) >= today);
    const active = items.findIndex(item => isEventActiveAt(item, now));
    if (active >= 0) idx = active;
    if (idx < 0) idx = Math.max(0, items.length - EVENT_VISIBLE_ROWS);
    eventScrollOffset = Math.max(0, Math.min(idx, items.length - EVENT_VISIBLE_ROWS));
  }
  eventScrollOffset = Math.max(0, Math.min(eventScrollOffset, Math.max(0, items.length - EVENT_VISIBLE_ROWS)));
}
function eventScrollBy(delta) {
  const count = (cachedEvents?.items || []).length;
  eventScrollOffset = Math.max(0, Math.min(Math.max(0, count - EVENT_VISIBLE_ROWS), eventScrollOffset + delta));
  eventManualScroll = true;
}
function eventScrollHit(x, y) {
  const b = eventScrollBounds;
  return !!b && x >= b.x && x <= b.x + b.w && y >= b.y && y <= b.y + b.h;
}
function installEventScroll(canvas) {
  const elt = canvas.elt;
  elt.addEventListener("wheel", e => {
    const r = elt.getBoundingClientRect();
    if (!eventScrollHit((e.clientX-r.left)*width/r.width, (e.clientY-r.top)*height/r.height)) return;
    e.preventDefault();
    eventScrollBy(Math.sign(e.deltaY) * Math.max(1, Math.round(Math.abs(e.deltaY)/45)));
  }, { passive: false });
  elt.addEventListener("touchstart", e => {
    const t=e.touches[0]; if (!t) return;
    const r=elt.getBoundingClientRect();
    const x=(t.clientX-r.left)*width/r.width, y=(t.clientY-r.top)*height/r.height;
    eventTouchStart = eventScrollHit(x,y) ? { y:t.clientY, remainder:0 } : null;
  }, { passive: true });
  elt.addEventListener("touchmove", e => {
    if (!eventTouchStart || !e.touches[0]) return;
    e.preventDefault();
    const r=elt.getBoundingClientRect();
    const dy=(eventTouchStart.y-e.touches[0].clientY)*height/r.height + eventTouchStart.remainder;
    const line=eventScrollBounds?.lineH || 20;
    const steps=Math.trunc(dy/line);
    if (steps) eventScrollBy(steps);
    eventTouchStart.remainder=dy-steps*line;
    eventTouchStart.y=e.touches[0].clientY;
  }, { passive: false });
  elt.addEventListener("touchend", () => { eventTouchStart=null; });
  elt.addEventListener("touchcancel", () => { eventTouchStart=null; });
}

let cachedEvents = {
  updated: "lokaler Fallback",
  status: "Experimentell",
  items: [
    {
      typ: "Komet",
      titel: "Beispiel-Komet im Fenster",
      von: "2026-12-20",
      bis: "2027-01-10",
      vermerk: "Experimentell"
    },
    {
      typ: "Finsternis",
      titel: "Nächstes Fenster im Cache",
      vermerk: "Experimentell",
      aktiv: false
    }
  ]
};

// Tarot-Tageskarten-System (366 Tage MM-DD -> "Suite karte")
// Suits: g, w, c, s, p | Ränge: 00..10 (zweistellig), p, kn, q, k
const TAROT_DIR = "tarot";
const TAROT_VALID_SUITS = new Set(["g", "w", "c", "s", "p"]);
const TAROT_VALID_RANKS = new Set([
  "00", "01", "02", "03", "04", "05", "06", "07", "08", "09", "10",
  "p", "kn", "q", "k"
]);
const TAROT_PREFERRED_PREFIXES = [
  "rws",
  "pt",
  "primeval tarot",
  "tomc",
  "thoth",
  "marseille"
];
const TAROT_IMAGE_EXTS = ["png", "jpg", "jpeg"];
const TAROT_MAX_CARD_HEIGHT = 1000;

let tageskarteData = null;
let dailyCardMap = {};
let tarotFileCatalog = []; // optionale Liste aus tarot/manifest.json oder tarot/files.json
let matchedTarotCards = []; // Serverkarte zuerst, dann maximal zwei lokale Karten
let tarotBoxes = [], tarotMeaningSources = new Map(), tarotPaths = new WeakMap();
let tarotViewer = null, tarotMeaningVisible = false;
const TAROT_PRESS_MS = 500;
let localTarotDecks = []; // [{name, files: Map(suite/rank -> File)}]
let localTarotButton = null;
let localTarotClearButton = null;
let localTarotInput = null;
let tarotLoadGeneration = 0;
const tarotServerImageCache = new Map();
let tarotLocalImageCache = new WeakMap();
let tarotSelectionStatus = "Nur Server-Deck";
let lastTarotLookupKey = "";
let tarotCatalogVersion = 0;

// Standort (Öhningen als Standard) & Zeitsteuerung
const DEFAULT_LOCATION = { name: "Öhningen", lat: 47.66, lon: 8.88 };
let activeLocation = { ...DEFAULT_LOCATION };
let customDateTime = null;
let simOffsetMinutes = 0;
let isPlaying = false;
let playSpeedIndex = 1; // Standard: 1 Std/s (weitere Stufen: 1x Echtzeit, 6 Std/s, 24 Std/s)
let lastPlayTickMs = null;
// Zeitstreifen: gesamte Bildschirmbreite = 24 Stunden, Mitte = aktuelle Zeit.
const TIME_STRIP_HOURS_PER_WIDTH = 24;
let timeStripBounds = null;
let timeStripGesture = null;
let suppressTimeStripClick = false;
let lastInputSyncMs = 0;
let scanStatusText = "";
let syncedInputValue = "";
let ignoreNextInputSync = false;

const PLAY_SPEEDS = [
  { label: "1x Echtzeit", simMinutesPerSec: 1 / 60 },
  { label: "1 Std/s", simMinutesPerSec: 60 },
  { label: "6 Std/s", simMinutesPerSec: 360 },
  { label: "24 Std/s", simMinutesPerSec: 1440 }
];

const RULES_URL = "magie-regeln.json";

const FALLBACK_OPERATION_RULES = [
  {
    name: "Mantik",
    minGoodScore: 3,
    factors: [
      { kind: "hourPlanet", match: ["Mond", "Merkur", "Jupiter"], weight: 2, label: "Stunde Mond/Merkur/Jupiter" },
      { kind: "hourPlanet", match: ["Mars", "Saturn"], weight: -2, label: "Stunde Mars/Saturn" },
      { kind: "planetAspect", match: ["Trigon Mond Merkur", "Sextil Mond Jupiter", "Konjunktion Mond Merkur"], weight: 3, label: "Klarer Geist/Mond-Aspekt" },
      { kind: "planetAspect", match: ["Quadrat Mars Mond", "Opposition Saturn Mond"], weight: -2, label: "Störender Mond-Aspekt" },
      { kind: "element", match: ["Wasser", "Luft"], weight: 1, label: "Element Wasser/Luft" },
      { kind: "moon", match: ["waxing", "full"], weight: 1, label: "Zun./Vollmond" },
      { kind: "moon", match: ["new"], weight: -1, label: "Neumond" },
      { kind: "time", match: ["night", "twilight"], weight: 1, label: "Nacht/Dämmerung" }
    ]
  },
  {
    name: "Thaumaturgie / Praktische Magie",
    minGoodScore: 3,
    factors: [
      { kind: "hourPlanet", match: ["Merkur", "Jupiter", "Venus", "Sonne"], weight: 2, label: "Stunde Me/Ju/Ve/So" },
      { kind: "hourPlanet", match: ["Saturn"], weight: -1, label: "Stunde Saturn" },
      { kind: "planetAspect", match: ["Konjunktion Mars Venus", "Sextil Jupiter Venus", "Trigon Merkur Jupiter"], weight: 3, label: "Konjunktion Mars Venus / Wirksamer Aspekt" },
      { kind: "planetAspect", match: ["Quadrat Saturn Venus", "Opposition Merkur Saturn"], weight: -2, label: "Hemmender Aspekt" },
      { kind: "element", match: ["Erde", "Feuer"], weight: 1, label: "Element Erde/Feuer" },
      { kind: "moon", match: ["waxing"], weight: 2, label: "Zunehmender Mond" },
      { kind: "time", match: ["day"], weight: 1, label: "Tag" }
    ]
  }
];

let OPERATION_RULES = FALLBACK_OPERATION_RULES.map(r => ({ ...r }));

const SCAN_HORIZONS = [
  { label: "Woche (7d)", days: 7 },
  { label: "Monat (30d)", days: 30 },
  { label: "Jahr (365d)", days: 365 }
];

let dateTimeInput = null;
let resetLiveBtn = null;
let playBtn = null;
let playSpeedSelect = null;
let magicSelect = null;
let horizonSelect = null;
let scanBtn = null;
let hourPlanetSelect = null;
let aspectSelect = null;
let planetAspectScanBtn = null;
let latInput = null;
let lonInput = null;
let locNameInput = null;
let applyCoordBtn = null;
let gpsBtn = null;
let topBarHeight = 130;

let selectedBodyName = null;
let selectedMotive = null;
let selectedNodeId = null;
let lastClickPos = null;

let discGeom = { cx: 0, cy: 0, r: 120, ringR: 136 };
let symbolHitboxes = [];
let legendHitboxes = [];
let motiveHitboxes = [];
let nodeHitboxes = [];

const PLANETS = ["Sonne", "Mond", "Mars", "Merkur", "Jupiter", "Venus", "Saturn"];
const CHALDEAN = ["Saturn", "Jupiter", "Mars", "Sonne", "Venus", "Merkur", "Mond"];
const ZODIAC = [
  "Widder", "Stier", "Zwillinge", "Krebs", "Löwe", "Jungfrau",
  "Waage", "Skorpion", "Schütze", "Steinbock", "Wassermann", "Fische"
];
const ZODIAC_SYMS = ["♈", "♉", "♊", "♋", "♌", "♍", "♎", "♏", "♐", "♑", "♒", "♓"];

const ZODIAC_ELEMENTS = {
  Widder: "Feuer",
  Löwe: "Feuer",
  Schütze: "Feuer",
  Stier: "Erde",
  Jungfrau: "Erde",
  Steinbock: "Erde",
  Zwillinge: "Luft",
  Waage: "Luft",
  Wassermann: "Luft",
  Krebs: "Wasser",
  Skorpion: "Wasser",
  Fische: "Wasser"
};

const ZODIAC_CONSTELLATIONS = {
  Widder: {
    stars: [[-0.45, -0.15], [-0.05, 0.02], [0.28, 0.14], [0.48, 0.28]],
    edges: [[0, 1], [1, 2], [2, 3]]
  },
  Stier: {
    stars: [[-0.42, -0.25], [-0.18, 0.05], [0.02, 0.12], [0.24, 0.04], [0.45, -0.24], [0.14, 0.24]],
    edges: [[0, 1], [1, 2], [2, 3], [3, 4], [2, 5]]
  },
  Zwillinge: {
    stars: [[-0.28, -0.35], [-0.22, 0.02], [-0.30, 0.36], [0.26, -0.32], [0.22, 0.06], [0.30, 0.35], [-0.02, -0.12]],
    edges: [[0, 1], [1, 2], [3, 4], [4, 5], [1, 6], [4, 6]]
  },
  Krebs: {
    stars: [[0.0, -0.35], [0.0, -0.02], [-0.36, 0.28], [0.36, 0.26], [0.04, 0.18]],
    edges: [[0, 1], [1, 2], [1, 3], [1, 4]]
  },
  Löwe: {
    stars: [[-0.38, -0.26], [-0.20, -0.36], [-0.12, -0.14], [-0.28, 0.04], [0.05, 0.08], [0.42, 0.18], [0.24, -0.06]],
    edges: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [4, 6]]
  },
  Jungfrau: {
    stars: [[-0.44, -0.18], [-0.16, -0.08], [0.05, 0.12], [0.24, -0.12], [0.45, 0.18], [0.02, 0.34]],
    edges: [[0, 1], [1, 2], [2, 3], [3, 4], [2, 5]]
  },
  Waage: {
    stars: [[-0.36, -0.22], [0.34, -0.24], [0.42, 0.14], [-0.24, 0.26], [0.04, -0.04]],
    edges: [[0, 1], [1, 2], [2, 3], [3, 0], [0, 4], [1, 4]]
  },
  Skorpion: {
    stars: [[-0.42, -0.24], [-0.28, -0.05], [-0.24, 0.18], [-0.04, 0.24], [0.14, 0.12], [0.34, -0.06], [0.46, -0.28], [0.36, -0.36]],
    edges: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 6], [6, 7]]
  },
  Schütze: {
    stars: [[-0.36, 0.20], [-0.12, 0.04], [0.08, 0.22], [0.26, -0.04], [0.04, -0.26], [-0.16, -0.16], [0.38, -0.24]],
    edges: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 1], [3, 6]]
  },
  Steinbock: {
    stars: [[-0.44, -0.16], [-0.04, 0.24], [0.22, 0.14], [0.44, -0.18], [0.16, -0.24], [-0.16, -0.04]],
    edges: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 0]]
  },
  Wassermann: {
    stars: [[-0.42, -0.20], [-0.16, 0.08], [0.08, -0.14], [0.36, 0.16], [0.14, 0.28], [-0.12, 0.22]],
    edges: [[0, 1], [1, 2], [2, 3], [1, 5], [5, 4]]
  },
  Fische: {
    stars: [[-0.42, -0.22], [-0.22, 0.04], [0.0, 0.26], [0.22, 0.04], [0.42, -0.22], [0.0, -0.04]],
    edges: [[0, 1], [1, 2], [2, 3], [3, 4], [1, 5], [3, 5]]
  }
};

const BODY_META = [
  { name: "Sonne", sym: "☉", col: [245, 196, 48] },
  { name: "Mond", sym: "☽", col: [232, 238, 246] },
  { name: "Merkur", sym: "☿", col: [245, 148, 52] },
  { name: "Venus", sym: "♀", col: [72, 196, 128] },
  { name: "Mars", sym: "♂", col: [224, 64, 56] },
  { name: "Jupiter", sym: "♃", col: [68, 138, 235] },
  { name: "Saturn", sym: "♄", col: [132, 92, 186] }
];

const ASPECT_TYPES = [
  { name: "Konjunktion", sym: "☌", angle: 0, orb: 4.5, style: "conj", col: [245, 196, 48] },
  { name: "Sextil", sym: "⚹", angle: 60, orb: 3.5, style: "soft", col: [72, 196, 128] },
  { name: "Quadrat", sym: "□", angle: 90, orb: 4.0, style: "hard", col: [224, 64, 56] },
  { name: "Trigon", sym: "△", angle: 120, orb: 4.5, style: "soft", col: [68, 138, 235] },
  { name: "Opposition", sym: "☍", angle: 180, orb: 4.5, style: "hard", col: [245, 148, 52] }
];

function formatMonthDayKey(d) {
  const m = String(d.getMonth() + 1).padStart(2, "0");
  const day = String(d.getDate()).padStart(2, "0");
  return `${m}-${day}`;
}

function getAllYearKeys366() {
  const daysInMonth = [31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
  const keys = [];
  for (let m = 0; m < 12; m++) {
    const mm = String(m + 1).padStart(2, "0");
    for (let d = 1; d <= daysInMonth[m]; d++) {
      keys.push(`${mm}-${String(d).padStart(2, "0")}`);
    }
  }
  return keys;
}

function normalizeTwoDigitRank(rawRank) {
  const r = String(rawRank || "").trim().toLowerCase();
  if (/^\d{1,2}$/.test(r)) {
    const padded = r.padStart(2, "0");
    return TAROT_VALID_RANKS.has(padded) ? padded : "01";
  }
  return TAROT_VALID_RANKS.has(r) ? r : "01";
}

function getTraditionalDecanCard(monthDayKey) {
  const [mmStr, ddStr] = monthDayKey.split("-");
  const mm = Number(mmStr);
  const dd = Number(ddStr);
  const md = mm * 100 + dd;

  const decans = [
    { start: 321, end: 330, card: "w 02" },
    { start: 331, end: 410, card: "w 03" },
    { start: 411, end: 420, card: "w 04" },
    { start: 421, end: 430, card: "p 05" },
    { start: 501, end: 510, card: "p 06" },
    { start: 511, end: 520, card: "p 07" },
    { start: 521, end: 531, card: "s 08" },
    { start: 601, end: 610, card: "s 09" },
    { start: 611, end: 621, card: "s 10" },
    { start: 622, end: 701, card: "c 02" },
    { start: 702, end: 711, card: "c 03" },
    { start: 712, end: 722, card: "c 04" },
    { start: 723, end: 802, card: "w 05" },
    { start: 803, end: 812, card: "w 06" },
    { start: 813, end: 822, card: "w 07" },
    { start: 823, end: 902, card: "p 08" },
    { start: 903, end: 912, card: "p 09" },
    { start: 913, end: 922, card: "p 10" },
    { start: 923, end: 1003, card: "s 02" },
    { start: 1004, end: 1013, card: "s 03" },
    { start: 1014, end: 1023, card: "s 04" },
    { start: 1024, end: 1102, card: "c 05" },
    { start: 1103, end: 1112, card: "c 06" },
    { start: 1113, end: 1122, card: "c 07" },
    { start: 1123, end: 1202, card: "w 08" },
    { start: 1203, end: 1212, card: "w 09" },
    { start: 1213, end: 1221, card: "w 10" },
    { start: 1222, end: 1231, card: "p 02" },
    { start: 101,  end: 110,  card: "p 02" },
    { start: 111,  end: 120,  card: "p 03" },
    { start: 121,  end: 130,  card: "p 04" },
    { start: 131,  end: 209,  card: "s 05" },
    { start: 210,  end: 219,  card: "s 06" },
    { start: 220,  end: 229,  card: "s 07" },
    { start: 301,  end: 310,  card: "c 08" },
    { start: 311,  end: 320,  card: "c 09" }
  ];

  const specialDays = {
    "01-01": "g 04",
    "02-02": "g 02",
    "03-20": "g 03",
    "05-01": "g 06",
    "06-21": "g 19",
    "08-01": "g 08",
    "09-22": "g 11",
    "11-01": "g 13",
    "12-21": "g 18",
    "12-31": "g 20"
  };

  if (specialDays[monthDayKey]) {
    return specialDays[monthDayKey];
  }

  for (const dec of decans) {
    if (md >= dec.start && md <= dec.end) {
      if (md === dec.start) {
        const suite = dec.card.split(" ")[0];
        return `${suite} 01`;
      }
      return dec.card;
    }
  }

  return "g 00";
}

function buildDailyCardMap(jsonObj) {
  const mapObj = {};
  const allKeys = getAllYearKeys366();
  for (const key of allKeys) {
    mapObj[key] = getTraditionalDecanCard(key);
  }

  const rawDays = (jsonObj && typeof jsonObj.tage === "object" && jsonObj.tage !== null)
    ? jsonObj.tage
    : ((jsonObj && typeof jsonObj.days === "object" && jsonObj.days !== null) ? jsonObj.days : null);

  if (rawDays) {
    for (const [k, v] of Object.entries(rawDays)) {
      const cleanKey = String(k).trim();
      const cleanCard = String(v || "").trim();
      if (cleanKey && cleanCard) {
        const { suite, rank } = parseSuiteAndRank(cleanCard);
        mapObj[cleanKey] = `${suite} ${rank}`;
      }
    }
  }

  return mapObj;
}

function parseSuiteAndRank(cardSpec) {
  const parts = String(cardSpec || "")
    .trim()
    .toLowerCase()
    .split(/\s+/)
    .filter(Boolean);

  if (parts.length === 0) return { suite: "g", rank: "01" };
  if (parts.length === 1) {
    const r = normalizeTwoDigitRank(parts[0]);
    return { suite: "g", rank: r };
  }

  const s = TAROT_VALID_SUITS.has(parts[0]) ? parts[0] : "g";
  const r = normalizeTwoDigitRank(parts[1]);
  return { suite: s, rank: r };
}

function capitalizeWords(str) {
  return String(str || "")
    .split(/\s+/)
    .filter(Boolean)
    .map(w => w.charAt(0).toUpperCase() + w.slice(1))
    .join(" ");
}

function extractTarotFilenamesFromCatalog(data) {
  const rawList = Array.isArray(data)
    ? data
    : (Array.isArray(data?.files) ? data.files : (Array.isArray(data?.cards) ? data.cards : []));
  const out = [];
  for (const item of rawList) {
    if (typeof item === "string" && item.trim()) {
      out.push(item.trim().replace(/^tarot\//i, ""));
    } else if (item && typeof item === "object" && typeof item.filename === "string" && item.filename.trim()) {
      out.push(item.filename.trim().replace(/^tarot\//i, ""));
    }
  }
  return out;
}

function parseFilenameSuiteRank(filename) {
  const base = String(filename || "").replace(/\.[a-z0-9]+$/i, "").trim().toLowerCase();
  const tokens = base.split(/\s+/).filter(Boolean);
  if (tokens.length < 2) return null;

  const rawRank = tokens[tokens.length - 1];
  const suite = tokens[tokens.length - 2];

  // Zahlen müssen zweistellig sein (00..10), Buchstabenränge p/kn/q/k unverändert
  const rank = /^\d+$/.test(rawRank)
    ? (rawRank.length === 2 && TAROT_VALID_RANKS.has(rawRank) ? rawRank : null)
    : (TAROT_VALID_RANKS.has(rawRank) ? rawRank : null);

  if (!TAROT_VALID_SUITS.has(suite) || !rank) {
    return null;
  }

  const deck = tokens.slice(0, -2).join(" ");
  return { deck, suite, rank };
}

function filenameMatchesExactSuiteRank(filename, targetSuite, targetRank) {
  const parsed = parseFilenameSuiteRank(filename);
  if (!parsed) return false;
  return parsed.suite === targetSuite && parsed.rank === targetRank;
}

function loadTarotCatalogIfPresent() {
  const candidates = [`${TAROT_DIR}/manifest.json`, `${TAROT_DIR}/files.json`];
  for (const url of candidates) {
    loadJSON(
      url,
      (data) => {
        const list = extractTarotFilenamesFromCatalog(data);
        if (list.length > 0) {
          tarotFileCatalog = list;
          tarotCatalogVersion++;
          lastTarotLookupKey = "";
        }
      },
      () => {}
    );
  }
}

// Auf dem Server genau EIN Deck verwenden. Bei manifest.json wird das
// erste darin gefundene Deck genommen, sonst das erste bekannte Präfix.
function normalizeDeckName(name) {
  return String(name || "").normalize("NFKC").trim().replace(/\s+/g, " ").toLocaleLowerCase("de-DE");
}
function getServerDeckName() {
  return tarotFileCatalog.map(parseFilenameSuiteRank).find(Boolean)?.deck ||
    TAROT_PREFERRED_PREFIXES[0] || "";
}
function getVisibleLocalTarotDecks() {
  const serverName = normalizeDeckName(getServerDeckName());
  const seen = new Set([serverName]);
  return localTarotDecks.filter(deck => {
    const name = normalizeDeckName(deck.name);
    if (seen.has(name)) return false;
    seen.add(name);
    return true;
  }).slice(0, 2);
}
function getServerTarotCandidates(suite, rank) {
  const firstDeck = tarotFileCatalog.map(parseFilenameSuiteRank).find(Boolean)?.deck;
  if (firstDeck !== undefined) {
    return tarotFileCatalog.filter(f =>
      parseFilenameSuiteRank(f)?.deck === firstDeck &&
      TAROT_IMAGE_EXTS.includes(String(f).split(".").pop().toLowerCase()) &&
      filenameMatchesExactSuiteRank(f, suite, rank));
  }
  const prefix = TAROT_PREFERRED_PREFIXES[0] || "";
  const names = prefix ? [prefix, capitalizeWords(prefix)] : [""];
  return names.flatMap(n => TAROT_IMAGE_EXTS.map(ext =>
    `${n ? n + " " : ""}${suite} ${rank}.${ext}`));
}
function refreshTarotCardsForDate(dateObj) {
  const key = formatMonthDayKey(dateObj);
  const visibleLocalDecks = getVisibleLocalTarotDecks();
  const signature = `${key}|${tarotCatalogVersion}|${visibleLocalDecks.map(d => d.name).join("|")}`;
  if (signature === lastTarotLookupKey) return;
  lastTarotLookupKey = signature;
  const generation = ++tarotLoadGeneration;
  const { suite, rank } = parseSuiteAndRank(dailyCardMap[key] || getTraditionalDecanCard(key));
  const spec = `${suite} ${rank}`;
  // Reservierte Plätze: Index 0 = Server, 1/2 = lokale Decks.
  matchedTarotCards = [];
  function addAt(index, filename, img) {
    if (generation !== tarotLoadGeneration) return;
    matchedTarotCards[index] = { key, cardSpec: spec, filename, img, source: index ? visibleLocalDecks[index-1]?.files.get(`${suite}/${rank}`) : null };
  }
  const candidates = [...new Set(getServerTarotCandidates(suite, rank))];
  // Kandidaten parallel prüfen statt auf bis zu sechs aufeinanderfolgende
  // 404-Antworten zu warten. Der erste gültige Treffer gewinnt.
  let serverDone = false;
  for (const filename of candidates) {
    const cached = tarotServerImageCache.get(filename);
    if (cached) {
      serverDone = true;
      addAt(0, filename, cached);
      break;
    }
  }
  if (!serverDone) {
    candidates.forEach(filename => {
      loadImage(`${TAROT_DIR}/${filename}`, img => {
        if (generation !== tarotLoadGeneration || serverDone) return;
        serverDone = true;
        if (tarotServerImageCache.size > 18) tarotServerImageCache.clear();
        tarotServerImageCache.set(filename, img);
        addAt(0, filename, img);
      }, () => {});
    });
  }
  visibleLocalDecks.forEach(async (deck, i) => {
    const source = deck.files.get(`${suite}/${rank}`);
    if (!source) return;
    const cached = tarotLocalImageCache.get(source);
    if (cached) {
      addAt(i + 1, `${deck.name}: ${source.name}`, cached);
      return;
    }
    try {
      // Nur die tatsächlich benötigte Tageskarte öffnen, nicht das gesamte Deck.
      const file = typeof source.getFile === "function" ? await source.getFile() : source;
      if (generation !== tarotLoadGeneration) return;
      const url = URL.createObjectURL(file);
      loadImage(url, img => {
        URL.revokeObjectURL(url);
        tarotLocalImageCache.set(source, img);
        addAt(i + 1, `${deck.name}: ${source.name}`, img);
      }, () => URL.revokeObjectURL(url));
    } catch (err) { console.warn("Tarot-Karte nicht lesbar:", source.name, err); }
  });
}
function setLocalTarotFolder(fileList) {
  const groups = new Map();
  tarotMeaningSources.clear();
  for (const file of fileList) {
    if (file.name.toLowerCase() !== "bedeutung.txt") continue;
    const path = tarotPaths.get(file) || file.webkitRelativePath || file.name;
    tarotMeaningSources.set(path.slice(0, path.lastIndexOf("/")), file);
  }
  for (const file of Array.from(fileList || [])) {
    if (!/\.(png|jpe?g)$/i.test(file.name)) continue;
    const parsed = parseFilenameSuiteRank(file.name);
    if (!parsed) continue;
    // Deckname aus dem Dateinamen, z.B. "Thoth c 02.jpg".
    // Ein Ordner darf Dateien für mehrere Decks enthalten.
    const pathParts = String(file.webkitRelativePath || "").split("/").filter(Boolean);
    const folderName = pathParts.length >= 3 ? pathParts[pathParts.length - 2] : "";
    const deckName = parsed.deck || folderName || "Lokales Deck";
    if (!groups.has(deckName)) groups.set(deckName, new Map());
    const cardKey = `${parsed.suite}/${parsed.rank}`;
    if (!groups.get(deckName).has(cardKey)) groups.get(deckName).set(cardKey, file);
  }
  tarotLocalImageCache = new WeakMap();
  localTarotDecks = Array.from(groups, ([name, files]) => ({name, files}));
  const visible = getVisibleLocalTarotDecks();
  tarotSelectionStatus = visible.length
    ? `${visible.length} lokale Deck(s): ${visible.map(d => d.name).join(", ")}`
    : localTarotDecks.length ? "Lokales Deck entspricht dem Server-Deck (nicht doppelt)" : "Keine gültigen lokalen Decks gefunden";
  lastTarotLookupKey = "";
}
  // Gespeicherter Ordnerzugriff (nur Handle, keine Kartenbilder in IndexedDB).
  const TAROT_DB_NAME = "tarot-local-folder-v1";
  const TAROT_DB_STORE = "settings";
  let savedTarotFolderHandle = null;
  let localTarotAccessButton = null;
  let tarotFolderBusy = false;
  let tarotPermissionNeeded = false;

  function openTarotSettingsDB() {
    return new Promise((resolve, reject) => {
      const req = indexedDB.open(TAROT_DB_NAME, 1);
      req.onupgradeneeded = () => {
        if (!req.result.objectStoreNames.contains(TAROT_DB_STORE))
          req.result.createObjectStore(TAROT_DB_STORE);
      };
      req.onsuccess = () => resolve(req.result);
      req.onerror = () => reject(req.error);
    });
  }
  async function tarotFolderSetting(value, remove = false) {
    const db = await openTarotSettingsDB();
    try {
      return await new Promise((resolve, reject) => {
        const tx = db.transaction(TAROT_DB_STORE, remove || value !== undefined ? "readwrite" : "readonly");
        const store = tx.objectStore(TAROT_DB_STORE);
        const req = remove ? store.delete("folder") : value !== undefined ? store.put(value, "folder") : store.get("folder");
        req.onsuccess = () => resolve(req.result);
        req.onerror = () => reject(req.error);
      });
    } finally { db.close(); }
  }
  function updateTarotAccessButton() {
    if (!localTarotAccessButton) return;
    localTarotAccessButton.style("display", savedTarotFolderHandle && tarotPermissionNeeded ? "block" : "none");
    localTarotAccessButton.html("Kartenzugriff bestätigen");
  }
  async function collectTarotFolderFiles(handle) {
    const files = [];
    async function visit(dir, depth, path = "") {
      if (depth > 4) return;
      for await (const entry of dir.values()) {
        if (entry.kind === "file" && (/\.(png|jpe?g)$/i.test(entry.name) || entry.name.toLowerCase() === "bedeutung.txt")) {
          tarotPaths.set(entry, [path, entry.name].filter(Boolean).join("/"));
          // Nur Dateihandles katalogisieren; Bilder erst bei Bedarf öffnen.
          files.push(entry);
        } else if (entry.kind === "directory") {
          await visit(entry, depth + 1, [path, entry.name].filter(Boolean).join("/"));
        }
      }
    }
    await visit(handle, 0);
    return files;
  }
  async function loadSavedTarotFolder(askPermission = false) {
    if (!savedTarotFolderHandle || tarotFolderBusy) return;
    tarotFolderBusy = true;
    try {
      let permission = await savedTarotFolderHandle.queryPermission({ mode: "read" });
      if (permission !== "granted" && askPermission)
        permission = await savedTarotFolderHandle.requestPermission({ mode: "read" });
      if (permission !== "granted") {
        tarotPermissionNeeded = true;
        updateTarotAccessButton();
        tarotSelectionStatus = "Gespeicherter Ordner: Kartenzugriff bestätigen";
        return;
      }
      tarotPermissionNeeded = false;
      updateTarotAccessButton();
      const files = await collectTarotFolderFiles(savedTarotFolderHandle);
      setLocalTarotFolder(files);
    } catch (err) {
      console.warn("Tarot-Ordner konnte nicht geladen werden:", err);
      tarotSelectionStatus = "Ordner nicht verfügbar: bitte erneut wählen";
    } finally {
      tarotFolderBusy = false;
      updateTarotAccessButton();
    }
  }
  async function restoreTarotFolder() {
    if (!("indexedDB" in window)) return;
    try {
      const handle = await tarotFolderSetting();
      if (handle && handle.kind === "directory") {
        savedTarotFolderHandle = handle;
        updateTarotAccessButton();
        await loadSavedTarotFolder(false);
      }
    } catch (err) { console.warn("Tarot-Ordner konnte nicht wiederhergestellt werden:", err); }
  }
  async function chooseTarotFolder() {
    if ("showDirectoryPicker" in window && "indexedDB" in window) {
      try {
        const handle = await window.showDirectoryPicker({ mode: "read" });
        savedTarotFolderHandle = handle;
        tarotPermissionNeeded = false;
        await tarotFolderSetting(handle);
        updateTarotAccessButton();
        await loadSavedTarotFolder(true);
      } catch (err) {
        if (err?.name !== "AbortError") {
          console.warn("Ordnerauswahl fehlgeschlagen:", err);
          tarotSelectionStatus = "Ordnerauswahl fehlgeschlagen; erneuter Versuch möglich";
        }
      }
    } else {
      // Browser ohne File System Access API: Ordner muss erneut gewählt werden.
      localTarotInput.click();
    }
  }
  function setupLocalTarotControls() {
    localTarotInput = document.createElement("input");
    localTarotInput.type = "file";
    localTarotInput.setAttribute("webkitdirectory", "");
    localTarotInput.multiple = true;
    localTarotInput.style.display = "none";
    document.body.appendChild(localTarotInput);
    localTarotInput.addEventListener("change", () => setLocalTarotFolder(localTarotInput.files));
    localTarotButton = createButton("Lokale Tarot-Decks wählen");
    localTarotButton.mousePressed(chooseTarotFolder);
    localTarotAccessButton = createButton("Kartenzugriff bestätigen");
    localTarotAccessButton.mousePressed(() => loadSavedTarotFolder(true));
    localTarotClearButton = createButton("Lokale entfernen");
    localTarotClearButton.mousePressed(async () => {
      localTarotDecks = [];
      localTarotInput.value = "";
      savedTarotFolderHandle = null;
      tarotPermissionNeeded = false;
      tarotSelectionStatus = "Nur Server-Deck";
      lastTarotLookupKey = "";
      updateTarotAccessButton();
      try { if ("indexedDB" in window) await tarotFolderSetting(undefined, true); }
      catch (err) { console.warn("Ordner-Verknüpfung konnte nicht gelöscht werden:", err); }
    });
    for (const btn of [localTarotButton, localTarotAccessButton, localTarotClearButton]) {
      btn.style("position", "absolute");
      btn.style("z-index", "25");
      btn.style("background", "#223452");
      btn.style("color", "#e4edff");
      btn.style("border", "1px solid #5679ad");
      btn.style("border-radius", "7px");
      btn.style("height", "30px");
      btn.style("cursor", "pointer");
    }
    updateTarotAccessButton();
    restoreTarotFolder();
  }
// Unabhängige Referenz: Swiss Ephemeris, 26.12.2026 12:00 UTC.
// https://noviluna.app/de/ephemeriden/2026-12-26 (12:00 UTC)
// Fester Testzeitpunkt, unabhängig von Live-Zeit, Standort und Play-Modus.
const EPHEMERIS_TEST_DATE = new Date("2026-12-26T12:00:00Z");
const EPHEMERIS_REFERENCE = Object.freeze({
  Sonne: 274.7164, Mond: 129.2240, Merkur: 271.1574,
  Venus: 228.1122, Mars: 159.0797, Jupiter: 146.7294, Saturn: 8.1508
});
let ephemerisTestButton = null;
let ephemerisTestOutput = null;
let ephemerisTestVisible = false;
function setupEphemerisTestControls() {
  ephemerisTestButton = createButton("Ephemeriden-Selbsttest starten");
  ephemerisTestButton.mousePressed(runEphemerisSelfTest);
  ephemerisTestOutput = createDiv("");
  ephemerisTestOutput.style("display", "none");
  ephemerisTestOutput.style("position", "absolute");
  ephemerisTestOutput.style("z-index", "20");
  ephemerisTestOutput.style("box-sizing", "border-box");
  ephemerisTestOutput.style("background", "#151f30");
  ephemerisTestOutput.style("color", "#e4edff");
  ephemerisTestOutput.style("border", "1px solid #5679ad");
  ephemerisTestOutput.style("border-radius", "7px");
  ephemerisTestOutput.style("padding", "10px");
  ephemerisTestOutput.style("font", "12px/1.55 monospace");
  ephemerisTestOutput.style("white-space", "pre-wrap");
  ephemerisTestOutput.style("overflow-wrap", "anywhere");
  ephemerisTestOutput.style("overflow-y", "auto");
  ephemerisTestOutput.attribute("role", "status");
  ephemerisTestButton.style("position", "absolute");
  ephemerisTestButton.style("z-index", "25");
  ephemerisTestButton.style("background", "#223452");
  ephemerisTestButton.style("color", "#e4edff");
  ephemerisTestButton.style("border", "1px solid #5679ad");
  ephemerisTestButton.style("border-radius", "7px");
  ephemerisTestButton.style("height", "32px");
  ephemerisTestButton.style("cursor", "pointer");
}
// Unabhängige Swiss-Ephemeris-3-Daten, 2015-2039, täglich 12:00 UTC.
// Import aus der von Karl bereitgestellten CSV. 7 Körper in BODY_META-Reihenfolge.
// Die Werte sind auf 0,000001 Grad für kompakte Speicherung gerundet.
const SWISS_REFERENCE_START = Date.UTC(2015, 0, 1, 12);
const SWISS_REFERENCE_COUNT = 9131;
const SWISS_REFERENCE_DAILY = `280.739936 57.193807 294.448944 297.348449 321.442365 141.721756 240.916675
281.758893 70.212209 296.028673 298.601210 322.225294 141.645502 241.016808
282.777829 83.053144 297.598374 299.853771 323.008255 141.566461 241.116081
283.796746 95.714419 299.155122 301.106127 323.791232 141.484671 241.214471
284.815643 108.192110 300.695457 302.358274 324.574210 141.400177 241.311958
285.834522 120.486184 302.215308 303.610209 325.357177 141.313021 241.408521
286.853385 132.605893 303.709905 304.861931 326.140121 141.223254 241.504139
287.872235 144.573852 305.173693 306.113438 326.923034 141.130926 241.598796
288.891073 156.428291 306.600238 307.364730 327.705909 141.036094 241.692474
289.909902 168.223462 307.982134 308.615808 328.488739 140.938816 241.785157
290.928721 180.028453 309.310923 309.866673 329.271518 140.839154 241.876828
291.947531 191.924676 310.577028 311.117324 330.054240 140.737175 241.967474
292.966329 204.002030 311.769718 312.367760 330.836901 140.632945 242.057078
293.985112 216.353440 312.877121 313.617980 331.619493 140.526537 242.145624
295.003871 229.067186 313.886291 314.867980 332.402010 140.418021 242.233096
296.022596 242.216467 314.783378 316.117753 333.184440 140.307473 242.319477
297.041268 255.846330 315.553890 317.367289 333.966771 140.194968 242.404746
298.059865 269.959677 316.183105 318.616570 334.748985 140.080581 242.488879
299.078353 284.506383 316.656634 319.865576 335.531060 139.964389 242.571852
300.096698 299.381313 316.961148 321.114279 336.312968 139.846470 242.653637
301.114859 314.435878 317.085277 322.362650 337.094681 139.726907 242.734208
302.132801 329.502549 317.020644 323.610662 337.876172 139.605788 242.813545
303.150495 344.424837 316.762970 324.858292 338.657418 139.483209 242.891633
304.167917 359.082003 316.313162 326.105520 339.438399 139.359271 242.968459
305.185052 13.401045 315.678235 327.352330 340.219100 139.234076 243.044018
306.201889 27.355278 314.871919 328.598707 340.999504 139.107725 243.118299
307.218417 40.954000 313.914772 329.844636 341.779594 138.980316 243.191292
308.234631 54.228960 312.833684 331.090102 342.559354 138.851946 243.262985
309.250524 67.221828 311.660728 332.335089 343.338766 138.722706 243.333360
310.266092 79.974774 310.431429 333.579581 344.117814 138.592688 243.402402
311.281333 92.524743 309.182640 334.823566 344.896482 138.461981 243.470093
312.296244 104.901169 307.950329 336.067029 345.674756 138.330675 243.536415
313.310829 117.126547 306.767561 337.309961 346.452624 138.198862 243.601352
314.325088 129.219070 305.662924 338.552351 347.230077 138.066633 243.664888
315.339026 141.196463 304.659562 339.794193 348.007107 137.934082 243.727009
316.352650 153.080159 303.774809 341.035482 348.783708 137.801304 243.787701
317.365965 164.899053 303.020358 342.276214 349.559877 137.668396 243.846952
318.378979 176.692321 302.402815 343.516386 350.335611 137.535456 243.904752
319.391697 188.510986 301.924478 344.755995 351.110909 137.402583 243.961089
320.404126 200.418091 301.584208 345.995040 351.885770 137.269876 244.015954
321.416269 212.487353 301.378274 347.233516 352.660192 137.137434 244.069337
322.428128 224.800030 301.301118 348.471421 353.434173 137.005357 244.121224
323.439703 237.439556 301.345996 349.708748 354.207709 136.873743 244.171606
324.450988 250.483338 301.505494 350.945490 354.980794 136.742688 244.220468
325.461974 263.991354 301.771921 352.181635 355.753420 136.612289 244.267795
326.472644 277.992105 302.137601 353.417168 356.525576 136.482639 244.313568
327.482977 292.468385 302.595072 354.652067 357.297244 136.353830 244.357770
328.492944 307.347668 303.137225 355.886308 358.068406 136.225952 244.400380
329.502515 322.503103 303.757388 357.119864 358.839041 136.099100 244.441380
330.511658 337.768782 304.449374 358.352708 359.609132 135.973370 244.480760
331.520346 352.966861 305.207501 359.584816 0.378663 135.848862 244.518513
332.528559 7.937716 306.026583 0.816163 1.147622 135.725678 244.554639
333.536278 22.562776 306.901918 2.046727 1.915995 135.603917 244.589138
334.543487 36.774181 307.829255 3.276484 2.683771 135.483672 244.622009
335.550172 50.551964 308.804766 4.505407 3.450933 135.365029 244.653247
336.556322 63.913567 309.825011 5.733470 4.217467 135.248067 244.682848
337.561927 76.900935 310.886909 6.960647 4.983355 135.132861 244.710801
338.566982 89.568728 311.987703 8.186914 5.748584 135.019482 244.737099
339.571482 101.975272 313.124939 9.412249 6.513142 134.907999 244.761734
340.575428 114.176557 314.296427 10.636631 7.277017 134.798478 244.784698
341.578823 126.222972 315.500227 11.860045 8.040203 134.690985 244.805986
342.581670 138.158264 316.734620 13.082474 8.802693 134.585584 244.825592
343.583979 150.020208 317.998085 14.303908 9.564486 134.482340 244.843514
344.585759 161.842483 319.289287 15.524335 10.325578 134.381314 244.859750
345.587021 173.657278 320.607053 16.743747 11.085972 134.282569 244.874299
346.587777 185.498149 321.950359 17.962139 11.845670 134.186166 244.887161
347.588040 197.402669 323.318314 19.179504 12.604674 134.092164 244.898339
348.587822 209.414428 324.710150 20.395836 13.362987 134.000620 244.907831
349.587135 221.584004 326.125208 21.611132 14.120613 133.911590 244.915640
350.585986 233.968472 327.562928 22.825383 14.877554 133.825126 244.921766
351.584384 246.629047 329.022840 24.038582 15.633809 133.741278 244.926206
352.582329 259.626393 330.504557 25.250719 16.389378 133.660093 244.928958
353.579821 273.013251 332.007764 26.461783 17.144256 133.581615 244.930020
354.576855 286.824454 333.532213 27.671757 17.898438 133.505885 244.929386
355.573417 301.065356 335.077721 28.880624 18.651913 133.432941 244.927051
356.569494 315.701143 336.644157 30.088361 19.404672 133.362821 244.923010
357.565066 330.650967 338.231449 31.294947 20.156703 133.295563 244.917264
358.560115 345.790991 339.839575 32.500358 20.907999 133.231209 244.909817
359.554623 0.968241 341.468562 33.704570 21.658552 133.169800 244.900679
0.548571 16.022813 343.118481 34.907558 22.408356 133.111380 244.889868
1.541943 30.812031 344.789438 36.109292 23.157405 133.055985 244.877396
2.534721 45.229293 346.481572 37.309739 23.905686 133.003645 244.863279
3.526888 59.213209 348.195044 38.508859 24.653188 132.954382 244.847527
4.518428 72.746918 349.930034 39.706614 25.399896 132.908213 244.830147
5.509330 85.850583 351.686735 40.902964 26.145796 132.865149 244.811145
6.499587 98.570900 353.465343 42.097872 26.890875 132.825197 244.790531
7.489195 110.970637 355.266052 43.291305 27.635126 132.788365 244.768312
8.478155 123.119864 357.089038 44.483230 28.378542 132.754660 244.744499
9.466472 135.089409 358.934450 45.673621 29.121119 132.724087 244.719104
10.454153 146.946456 0.802388 46.862450 29.862856 132.696651 244.692140
11.441209 158.751920 2.692892 48.049694 30.603754 132.672358 244.663623
12.427654 170.559242 4.605914 49.235331 31.343816 132.651211 244.633569
13.413502 182.414304 6.541298 50.419341 32.083046 132.633216 244.601997
14.398769 194.356220 8.498748 51.601705 32.821451 132.618374 244.568923
15.383475 206.418775 10.477794 52.782407 33.559037 132.606687 244.534368
16.367637 218.632253 12.477760 53.961429 34.295812 132.598157 244.498349
17.351272 231.025324 14.497721 55.138753 35.031782 132.592783 244.460886
18.334396 243.626562 16.536459 56.314363 35.766951 132.590560 244.421995
19.317021 256.465129 18.592424 57.488239 36.501325 132.591485 244.381692
20.299158 269.570107 20.663724 58.660360 37.234904 132.595548 244.339992
21.280814 282.968058 22.747948 59.830702 37.967689 132.602741 244.296909
22.261991 296.678578 24.842324 60.999243 38.699679 132.613053 244.252458
23.242690 310.708005 26.943601 62.165954 39.430869 132.626474 244.206652
24.222907 325.042117 29.048041 63.330808 40.161258 132.642992 244.159511
25.202639 339.639431 31.151448 64.493777 40.890843 132.662602 244.111055
26.181878 354.427515 33.249199 65.654830 41.619625 132.685297 244.061313
27.160618 9.304785 35.336304 66.813935 42.347604 132.711074 244.010315
28.138848 24.149250 37.407485 67.971052 43.074778 132.739930 243.958097
29.116554 38.833400 39.457275 69.126135 43.801146 132.771855 243.904692
30.093721 53.241835 41.480127 70.279129 44.526698 132.806835 243.850133
31.070329 67.286824 43.470537 71.429972 45.251424 132.844850 243.794445
32.046362 80.917823 45.423161 72.578597 45.975311 132.885873 243.737657
33.021805 94.123473 47.332916 73.724938 46.698346 132.929876 243.679793
33.996651 106.927322 49.195069 74.868927 47.420520 132.976830 243.620880
34.970894 119.379896 51.005291 76.010499 48.141828 133.026709 243.560946
35.944537 131.549771 52.759693 77.149594 48.862265 133.079484 243.500021
36.917584 143.515359 54.454827 78.286150 49.581831 133.135129 243.438136
37.890045 155.358180 56.087676 79.420109 50.300529 133.193621 243.375324
38.861931 167.157664 57.655617 80.551412 51.018362 133.254933 243.311620
39.833258 178.987211 59.156381 81.680002 51.735336 133.319043 243.247058
40.804041 190.911211 60.587996 82.805823 52.451458 133.385926 243.181675
41.774301 202.982817 61.948739 83.928818 53.166737 133.455560 243.115505
42.744057 215.242461 63.237086 85.048931 53.881182 133.527921 243.048585
43.713332 227.717266 64.451659 86.166105 54.594802 133.602985 242.980950
44.682146 240.421549 65.591195 87.280283 55.307605 133.680727 242.912634
45.650520 253.358561 66.654510 88.391406 56.019600 133.761120 242.843668
46.618472 266.523319 67.640478 89.499414 56.730792 133.844137 242.774083
47.586017 279.906032 68.548022 90.604243 57.441184 133.929749 242.703909
48.553170 293.495265 69.376111 91.705831 58.150780 134.017926 242.633173
49.519942 307.279811 70.123769 92.804112 58.859583 134.108640 242.561905
50.486343 321.248434 70.790095 93.899019 59.567594 134.201865 242.490137
51.452382 335.387104 71.374292 94.990485 60.274817 134.297576 242.417905
52.418066 349.674111 71.875705 96.078438 60.981259 134.395752 242.345247
53.383400 4.074330 72.293870 97.162804 61.686923 134.496376 242.272207
54.348385 18.534666 72.628573 98.243502 62.391817 134.599429 242.198831
55.313019 32.983052 72.879909 99.320440 63.095941 134.704892 242.125163
56.277293 47.332776 73.048363 100.393516 63.799296 134.812743 242.051250
57.241193 61.492246 73.134889 101.462612 64.501874 134.922952 241.977131
58.204703 75.378069 73.140994 102.527599 65.203666 135.035487 241.902843
59.167804 88.927730 73.068833 103.588341 65.904662 135.150312 241.828424
60.130483 102.108348 72.921283 104.644693 66.604851 135.267391 241.753907
61.092730 114.919719 72.702022 105.696509 67.304225 135.386687 241.679329
62.054539 127.392092 72.415577 106.743640 68.002779 135.508167 241.604727
63.015911 139.580515 72.067356 107.785934 68.700514 135.631797 241.530139
63.976851 151.557788 71.663653 108.823240 69.397429 135.757547 241.455605
64.937366 163.407487 71.211611 109.855401 70.093528 135.885388 241.381166
65.897468 175.217723 70.719162 110.882259 70.788818 136.015292 241.306861
66.857171 187.075645 70.194924 111.903651 71.483306 136.147231 241.232732
67.816490 199.062439 69.648063 112.919411 72.176999 136.281180 241.158819
68.775444 211.248474 69.088137 113.929367 72.869907 136.417110 241.085161
69.734054 223.688561 68.524904 114.933345 73.562039 136.554998 241.011798
70.692341 236.417604 67.968131 115.931163 74.253407 136.694815 240.938767
71.650326 249.447490 67.427393 116.922636 74.944018 136.836535 240.866102
72.608032 262.766321 66.911888 117.907575 75.633880 136.980128 240.793836
73.565480 276.341015 66.430264 118.885782 76.323001 137.125564 240.721998
74.522690 290.123494 65.990482 119.857059 77.011384 137.272814 240.650617
75.479682 304.059402 65.599708 120.821200 77.699037 137.421847 240.579721
76.436474 318.097091 65.264243 121.777996 78.385964 137.572636 240.509340
77.393086 332.194249 64.989485 122.727232 79.072173 137.725158 240.439506
78.349536 346.320277 64.779931 123.668687 79.757673 137.879391 240.370256
79.305841 0.454016 64.639204 124.602130 80.442474 138.035318 240.301630
80.262012 14.577911 64.570098 125.527317 81.126586 138.192921 240.233669
81.218060 28.670828 64.574655 126.443985 81.810010 138.352185 240.166415
82.173985 42.702057 64.654236 127.351853 82.492739 138.513087 240.099906
83.129784 56.628821 64.809612 128.250615 83.174757 138.675605 240.034180
84.085445 70.398576 65.041056 129.139942 83.856082 138.839710 239.969269
85.040954 83.955827 65.348427 130.019481 84.536742 139.005371 239.905204
85.996297 97.251592 65.731258 130.888858 85.216718 139.172555 239.842011
86.951460 110.252685 66.188829 131.747680 85.895987 139.341228 239.779719
87.906433 122.948343 66.720238 132.595534 86.574537 139.511359 239.718356
88.861210 135.352944 67.324460 133.431994 87.252364 139.682919 239.657950
89.815789 147.505045 68.000395 134.256615 87.929468 139.855879 239.598532
90.770173 159.463833 68.746910 135.068937 88.605851 140.030213 239.540130
91.724368 171.304288 69.562873 135.868481 89.281516 140.205897 239.482775
92.678382 183.111920 70.447177 136.654751 89.956471 140.382907 239.426496
93.632225 194.977460 71.398760 137.427231 90.630721 140.561220 239.371324
94.585911 206.991383 72.416620 138.185383 91.304276 140.740813 239.317284
95.539455 219.237900 73.499819 138.928652 91.977142 140.921665 239.264405
96.492874 231.788120 74.647482 139.656458 92.649330 141.103752 239.212712
97.446185 244.692481 75.858794 140.368202 93.320849 141.287051 239.162226
98.399408 257.973303 77.132983 141.063265 93.991705 141.471539 239.112968
99.352563 271.619301 78.469305 141.741005 94.661906 141.657189 239.064955
100.305671 285.584508 79.867013 142.400764 95.331458 141.843975 239.018201
101.258753 299.793590 81.325329 143.041865 96.000366 142.031869 238.972718
102.211833 314.153603 82.843407 143.663618 96.668638 142.220848 238.928520
103.164937 328.569417 84.420284 144.265314 97.336282 142.410890 238.885624
104.118091 342.958155 86.054833 144.846228 98.003310 142.601977 238.844049
105.071322 357.258342 87.745709 145.405612 98.669735 142.794096 238.803819
106.024654 11.431881 89.491287 145.942694 99.335570 142.987234 238.764960
106.978104 25.459786 91.289608 146.456669 100.000825 143.181379 238.727496
107.931685 39.334381 93.138327 146.946699 100.665507 143.376515 238.691451
108.885400 53.051034 95.034670 147.411907 101.329619 143.572623 238.656845
109.839249 66.601892 96.975412 147.851384 101.993158 143.769681 238.623694
110.793223 79.973067 98.956867 148.264184 102.656118 143.967663 238.592013
111.747311 93.145630 100.974911 148.649334 103.318492 144.166541 238.561813
112.701501 106.099719 103.025025 149.005833 103.980272 144.366287 238.533104
113.655782 118.820318 105.102366 149.332666 104.641450 144.566872 238.505895
114.610144 131.303018 107.201860 149.628803 105.302021 144.768272 238.480198
115.564581 143.558370 109.318310 149.893215 105.961983 144.970461 238.456024
116.519090 155.614131 111.446512 150.124877 106.621335 145.173416 238.433385
117.473671 167.515396 113.581376 150.322778 107.280079 145.377117 238.412292
118.428325 179.323056 115.718031 150.485932 107.938218 145.581543 238.392758
119.383057 191.111101 117.851916 150.613391 108.595757 145.786674 238.374794
120.337874 202.963106 119.978859 150.704255 109.252702 145.992492 238.358411
121.292783 214.967918 122.095111 150.757689 109.909059 146.198977 238.343616
122.247794 227.214275 124.197360 150.772935 110.564834 146.406110 238.330419
123.202918 239.783921 126.282777 150.749336 111.220034 146.613872 238.318825
124.158166 252.742960 128.348970 150.686355 111.874665 146.822240 238.308837
125.113552 266.131827 130.393965 150.583595 112.528733 147.031195 238.300456
126.069090 279.955392 132.416170 150.440825 113.182241 147.240711 238.293680
127.024797 294.176147 134.414333 150.258007 113.835196 147.450766 238.288506
127.980694 308.714093 136.387504 150.035318 114.487602 147.661335 238.284927
128.936805 323.455779 138.334995 149.773180 115.139467 147.872399 238.282942
129.893159 338.271560 140.256335 149.472270 115.790803 148.083939 238.282550
130.849790 353.036246 142.151238 149.133541 116.441625 148.295945 238.283758
131.806729 7.646570 144.019561 148.758222 117.091947 148.508407 238.286574
132.764006 22.030752 145.861274 148.347826 117.741786 148.721317 238.291008
133.721643 36.149257 147.676429 147.904144 118.391149 148.934662 238.297067
134.679652 49.989070 149.465134 147.429250 119.040044 149.148428 238.304756
135.638039 63.555046 151.227533 146.925494 119.688468 149.362595 238.314075
136.596803 76.861366 152.963792 146.395502 120.336417 149.577139 238.325023
137.555939 89.925002 154.674087 145.842161 120.983886 149.792037 238.337595
138.515437 102.761929 156.358587 145.268602 121.630866 150.007263 238.351786
139.475290 115.386070 158.017449 144.678185 122.277349 150.222790 238.367592
140.435486 127.810420 159.650811 144.074462 122.923330 150.438596 238.385006
141.396019 140.049559 161.258778 143.461147 123.568803 150.654656 238.404026
142.356880 152.122704 162.841421 142.842075 124.213766 150.870949 238.424648
143.318067 164.056559 164.398770 142.221161 124.858217 151.087456 238.446869
144.279574 175.887465 165.930802 141.602347 125.502158 151.304156 238.470688
145.241401 187.662592 167.437440 140.989560 126.145589 151.521032 238.496100
146.203548 199.440081 168.918545 140.386661 126.788514 151.738066 238.523103
147.166014 211.288152 170.373912 139.797398 127.430935 151.955239 238.551692
148.128802 223.283061 171.803258 139.225366 128.072856 152.172533 238.581863
149.091914 235.505725 173.206220 138.673967 128.714280 152.389930 238.613608
150.055353 248.036605 174.582348 138.146377 129.355210 152.607410 238.646919
151.019122 260.948456 175.931094 137.645523 129.995649 152.824954 238.681785
151.983227 274.296787 177.251809 137.174059 130.635599 153.042538 238.718194
152.947674 288.108685 178.543731 136.734361 131.275062 153.260104 238.756130
153.912473 302.371986 179.805977 136.328513 131.914041 153.477593 238.795577
154.877640 317.028277 181.037541 135.958313 132.552540 153.695130 238.836519
155.843195 331.973741 182.237278 135.625267 133.190567 153.912640 238.878944
156.809167 347.070241 183.403895 135.330599 133.828135 154.130083 238.922842
157.775593 2.165142 184.535941 135.075251 134.465260 154.347449 238.968210
158.742507 17.114339 185.631784 134.859889 135.101961 154.564731 239.015047
159.709940 31.801492 186.689589 134.684917 135.738251 154.781920 239.063353
160.677917 46.148682 187.707300 134.550489 136.374139 154.999004 239.113122
161.646452 60.117692 188.682618 134.456536 137.009625 155.215965 239.164347
162.615549 73.704303 189.612977 134.402795 137.644707 155.432779 239.217014
163.585208 86.929168 190.495536 134.388833 138.279377 155.649421 239.271112
164.555425 99.828308 191.327152 134.414082 138.913627 155.865866 239.326624
165.526193 112.445093 192.104368 134.477856 139.547449 156.082087 239.383537
166.497505 124.824484 192.823397 134.579379 140.180835 156.298059 239.441837
167.469353 137.009635 193.480111 134.717800 140.813778 156.513759 239.501512
168.441729 149.040529 194.070037 134.892213 141.446273 156.729164 239.562549
169.414626 160.954224 194.588360 135.101670 142.078316 156.944251 239.624937
170.388037 172.786218 195.029943 135.345195 142.709905 157.159000 239.688666
171.361955 184.572435 195.389362 135.621794 143.341038 157.373392 239.753726
172.336376 196.351421 195.660970 135.930463 143.971712 157.587405 239.820105
173.311292 208.166320 195.838991 136.270200 144.601929 157.801020 239.887792
174.286698 220.066294 195.917658 136.640007 145.231687 158.014216 239.956776
175.262588 232.107070 195.891404 137.038898 145.860985 158.226973 240.027041
176.238957 244.350260 195.755112 137.465903 146.489822 158.439268 240.098574
177.215798 256.861110 195.504441 137.920071 147.118198 158.651079 240.171358
178.193107 269.704257 195.136222 138.400476 147.746110 158.862381 240.245374
179.170878 282.937142 194.648941 138.906215 148.373556 159.073149 240.320602
180.149109 296.601038 194.043268 139.436415 149.000534 159.283358 240.397021
181.127801 310.710364 193.322642 139.990235 149.627046 159.492982 240.474610
182.106961 325.242144 192.493829 140.566865 150.253094 159.701998 240.553348
183.086603 340.128845 191.567413 141.165527 150.878685 159.910387 240.633219
184.066752 355.258445 190.558129 141.785474 151.503832 160.118133 240.714212
185.047438 10.484431 189.484937 142.425986 152.128552 160.325226 240.796317
186.028696 25.645136 188.370778 143.086359 152.752860 160.531655 240.879530
187.010557 40.587697 187.241958 143.765901 153.376771 160.737407 240.963844
187.993043 55.189598 186.127166 144.463928 154.000289 160.942463 241.049246
188.976168 69.371885 185.056207 145.179762 154.623412 161.146800 241.135722
189.959937 83.102027 184.058558 145.912742 155.246133 161.350389 241.223253
190.944352 96.388265 183.161923 146.662221 155.868442 161.553200 241.311818
191.929407 109.269330 182.390923 147.427577 156.490329 161.755203 241.401400
192.915099 121.803179 181.766078 148.208209 157.111784 161.956371 241.491979
193.901421 134.057115 181.303140 149.003543 157.732798 162.156674 241.583539
194.888365 146.100256 181.012810 149.813030 158.353363 162.356088 241.676065
195.875924 157.998447 180.900804 150.636144 158.973471 162.554585 241.769541
196.864090 169.811294 180.968201 151.472383 159.593117 162.752142 241.863952
197.852854 181.590907 181.211993 152.321269 160.212294 162.948734 241.959286
198.842207 193.381994 181.625756 153.182346 160.830998 163.144338 242.055528
199.832138 205.223003 182.200371 154.055177 161.449223 163.338928 242.152662
200.822635 217.148035 182.924740 154.939347 162.066963 163.532481 242.250675
201.813686 229.189203 183.786458 155.834458 162.684214 163.724971 242.349550
202.805278 241.379048 184.772408 156.740134 163.300968 163.916372 242.449269
203.797395 253.752558 185.869277 157.656013 163.917220 164.106657 242.549812
204.790023 266.348246 187.063969 158.581752 164.532962 164.295796 242.651159
205.783145 279.207749 188.343922 159.517025 165.148186 164.483760 242.753286
206.776749 292.373407 189.697345 160.461521 165.762886 164.670520 242.856172
207.770822 305.883396 191.113363 161.414949 166.377057 164.856046 242.959792
208.765357 319.764265 192.582106 162.377032 166.990695 165.040309 243.064124
209.760350 334.021337 194.094737 163.347515 167.603802 165.223285 243.169147
210.755808 348.628471 195.643437 164.326157 168.216383 165.404951 243.274845
211.751747 3.520048 197.221363 165.312736 168.828448 165.585289 243.381205
212.748189 18.589110 198.822583 166.307043 169.440012 165.764283 243.488217
213.745160 33.695108 200.441992 167.308872 170.051087 165.941919 243.595874
214.742685 48.681877 202.075231 168.318020 170.661684 166.118177 243.704164
215.740783 63.401808 203.718602 169.334278 171.271802 166.293031 243.813072
216.739467 77.738739 205.368984 170.357433 171.881437 166.466450 243.922576
217.738741 91.622501 207.023767 171.387269 172.490578 166.638400 244.032657
218.738608 105.032246 208.680783 172.423571 173.099212 166.808845 244.143290
219.739065 117.990381 210.338249 173.466130 173.707326 166.977752 244.254455
220.740108 130.551467 211.994715 174.514743 174.314906 167.145087 244.366134
221.741733 142.790140 213.649011 175.569213 174.921942 167.310818 244.478308
222.743933 154.790556 215.300212 176.629353 175.528421 167.474916 244.590961
223.746702 166.638217 216.947598 177.694979 176.134333 167.637351 244.704077
224.750029 178.414082 218.590623 178.765918 176.739669 167.798093 244.817640
225.753904 190.190517 220.228887 179.842000 177.344416 167.957115 244.931634
226.758317 202.028661 221.862117 180.923063 177.948566 168.114386 245.046045
227.763252 213.976979 223.490140 182.008950 178.552106 168.269877 245.160855
228.768694 226.071011 225.112870 183.099507 179.155026 168.423560 245.276046
229.774624 238.334401 226.730293 184.194589 179.757311 168.575403 245.391601
230.781021 250.781248 228.342455 185.294052 180.358950 168.725373 245.507499
231.787862 263.419588 229.949446 186.397759 180.959926 168.873439 245.623717
232.795124 276.255472 231.551399 187.505577 181.560226 169.019565 245.740231
233.802781 289.296761 233.148468 188.617381 182.159835 169.163718 245.857017
234.810811 302.555578 234.740905 189.733051 182.758740 169.305863 245.974051
235.819193 316.048395 236.328977 190.852478 183.356931 169.445969 246.091307
236.827911 329.793020 237.912703 191.975558 183.954401 169.584005 246.208766
237.836956 343.802256 239.492474 193.102201 184.551146 169.719945 246.326406
238.846326 358.074785 241.068546 194.232324 185.147170 169.853765 246.444214
239.856026 12.584970 242.641191 195.365854 185.742479 169.985446 246.562177
240.866067 27.274582 244.210685 196.502724 186.337081 170.114969 246.680284
241.876464 42.050436 245.777306 197.642868 186.930983 170.242312 246.798523
242.887233 56.791238 247.341320 198.786220 187.524187 170.367451 246.916881
243.898385 71.363959 248.902986 199.932704 188.116689 170.490356 247.035339
244.909930 85.645660 250.462543 201.082243 188.708478 170.610993 247.153874
245.921871 99.543680 252.020214 202.234753 189.299539 170.729323 247.272458
246.934210 113.008008 253.576201 203.390147 189.889855 170.845310 247.391054
247.946949 126.033634 255.130683 204.548339 190.479409 170.958916 247.509639
248.960086 138.654838 256.683812 205.709244 191.068183 171.070110 247.628232
249.973619 150.935287 258.235707 206.872780 191.656160 171.178857 247.746815
250.987542 162.957380 259.786449 208.038865 192.243324 171.285129 247.865356
252.001852 174.812807 261.336077 209.207420 192.829657 171.388894 247.983836
253.016538 186.594920 262.884574 210.378367 193.415143 171.490123 248.102237
254.031591 198.392654 264.431868 211.551628 193.999764 171.588788 248.220542
255.046999 210.285558 265.977812 212.727129 194.583501 171.684859 248.338736
256.062748 222.339546 267.522184 213.904795 195.166333 171.778308 248.456800
257.078818 234.603374 269.064665 215.084551 195.748240 171.869105 248.574716
258.095188 247.106256 270.604826 216.266325 196.329200 171.957219 248.692464
259.111833 259.857322 272.142116 217.450040 196.909187 172.042620 248.810020
260.128725 272.847614 273.675836 218.635626 197.488176 172.125276 248.927360
261.145833 286.054874 275.205119 219.823010 198.066142 172.205155 249.044459
262.163124 299.450438 276.728907 221.012125 198.643060 172.282226 249.161292
263.180570 313.006696 278.245918 222.202907 199.218908 172.356460 249.277831
264.198143 326.703004 279.754616 223.395300 199.793667 172.427831 249.394056
265.215821 340.528223 281.253170 224.589256 200.367324 172.496318 249.509945
266.233590 354.478912 282.739406 225.784733 200.939872 172.561902 249.625482
267.251441 8.553382 284.210757 226.981699 201.511304 172.624569 249.740652
268.269370 22.742979 285.664196 228.180124 202.081620 172.684307 249.855445
269.287381 37.022959 287.096169 229.379986 202.650819 172.741103 249.969847
270.305476 51.345981 288.502518 230.581259 203.218895 172.794942 250.083844
271.323660 65.641224 289.878388 231.783918 203.785841 172.845805 250.197419
272.341938 79.820791 291.218141 232.987933 204.351642 172.893670 250.310550
273.360312 93.792516 292.515258 234.193274 204.916280 172.938512 250.423216
274.378786 107.475553 293.762240 235.399905 205.479733 172.980305 250.535392
275.397363 120.813950 294.950520 236.607790 206.041974 173.019023 250.647056
276.416046 133.784587 296.070384 237.816895 206.602980 173.054645 250.758186
277.434836 146.398522 297.110917 239.027184 207.162723 173.087150 250.868765
278.453736 158.697133 298.060001 240.238620 207.721178 173.116521 250.978775
279.472746 170.745448 298.904369 241.451170 208.278317 173.142744 251.088200
280.491862 182.624716 299.629772 242.664798 208.834113 173.165804 251.197023
281.511081 194.425400 300.221259 243.879468 209.388536 173.185690 251.305230
282.530396 206.240907 300.663644 245.095144 209.941555 173.202390 251.412802
283.549796 218.161807 300.942162 246.311788 210.493137 173.215894 251.519723
284.569269 230.270147 301.043364 247.529362 211.043248 173.226193 251.625975
285.588800 242.633596 300.956231 248.747829 211.591851 173.233277 251.731537
286.608368 255.299615 300.673493 249.967145 212.138907 173.237138 251.836389
287.627948 268.290464 300.193042 251.187270 212.684375 173.237768 251.940507
288.647513 281.600461 299.519292 252.408158 213.228211 173.235157 252.043867
289.667029 295.197051 298.664265 253.629764 213.770373 173.229301 252.146442
290.686462 309.026535 297.648143 254.852046 214.310818 173.220195 252.248207
291.705779 323.023752 296.499045 256.074963 214.849507 173.207839 252.349137
292.724950 337.123318 295.251903 257.298485 215.386409 173.192239 252.449212
293.743951 351.269128 293.946457 258.522584 215.921495 173.173408 252.548415
294.762762 5.419466 292.624603 259.747242 216.454746 173.151362 252.646733
295.781372 19.546775 291.327494 260.972446 216.986141 173.126121 252.744154
296.799770 33.632977 290.092848 262.198187 217.515664 173.097706 252.840667
297.817953 47.662485 288.952855 263.424457 218.043296 173.066137 252.936257
298.835914 61.615432 287.932912 264.651247 218.569014 173.031431 253.030911
299.853652 75.463354 287.051211 265.878548 219.092790 172.993604 253.124608
300.871165 89.168746 286.319056 267.106350 219.614592 172.952670 253.217329
301.888452 102.688715 285.741689 268.334642 220.134385 172.908643 253.309051
302.905516 115.981652 285.319380 269.563413 220.652131 172.861539 253.399754
303.922361 129.014948 285.048585 270.792652 221.167786 172.811374 253.489417
304.938993 141.771662 284.923046 272.022350 221.681309 172.758170 253.578023
305.955417 154.254663 284.934729 273.252496 222.192655 172.701953 253.665555
306.971640 166.487862 285.074588 274.483083 222.701778 172.642749 253.751998
307.987669 178.514943 285.333148 275.714100 223.208629 172.580591 253.837339
309.003505 190.396461 285.700933 276.945535 223.713158 172.515513 253.921564
310.019151 202.206079 286.168756 278.177377 224.215310 172.447550 254.004657
311.034605 214.026406 286.727906 279.409612 224.715030 172.376741 254.086605
312.049863 225.944519 287.370262 280.642223 225.212257 172.303125 254.167392
313.064919 238.046964 288.088344 281.875194 225.706930 172.226743 254.247000
314.079763 250.413908 288.875326 283.108505 226.198983 172.147638 254.325411
315.094380 263.112225 289.725024 284.342135 226.688345 172.065855 254.402607
316.108752 276.187787 290.631868 285.576057 227.174945 171.981439 254.478566
317.122856 289.657959 291.590860 286.810245 227.658707 171.894437 254.553265
318.136664 303.506171 292.597532 288.044669 228.139554 171.804899 254.626681
319.150146 317.680908 293.647905 289.279298 228.617412 171.712878 254.698792
320.163271 332.100819 294.738444 290.514107 229.092210 171.618435 254.769578
321.176011 346.665787 295.866019 291.749073 229.563882 171.521636 254.839024
322.188341 1.271410 297.027866 292.984179 230.032372 171.422553 254.907118
323.200242 15.822839 298.221551 294.219417 230.497628 171.321264 254.973855
324.211698 30.244400 299.444935 295.454778 230.959601 171.217848 255.039225
325.222696 44.483335 300.696138 296.690260 231.418241 171.112384 255.103222
326.233224 58.508291 301.973511 297.925857 231.873492 171.004947 255.165833
327.243275 72.304487 303.275614 299.161565 232.325297 170.895609 255.227046
328.252840 85.867849 304.601191 300.397379 232.773591 170.784442 255.286843
329.261915 99.199875 305.949152 301.633294 233.218306 170.671517 255.345208
330.270501 112.304256 307.318556 302.869308 233.659369 170.556904 255.402126
331.278600 125.185572 308.708599 304.105420 234.096705 170.440678 255.457582
332.286218 137.849800 310.118594 305.341629 234.530235 170.322915 255.511561
333.293364 150.306069 311.547967 306.577938 234.959875 170.203693 255.564054
334.300048 162.568961 312.996240 307.814349 235.385541 170.083094 255.615049
335.306282 174.660746 314.463023 309.050864 235.807141 169.961202 255.664539
336.312078 186.613090 315.948005 310.287486 236.224581 169.838103 255.712516
337.317445 198.468008 317.450948 311.524215 236.637763 169.713884 255.758971
338.322391 210.277982 318.971675 312.761052 237.046583 169.588634 255.803895
339.326923 222.105240 320.510069 313.997993 237.450933 169.462441 255.847281
340.331044 234.020168 322.066064 315.235034 237.850697 169.335395 255.889118
341.334755 246.098740 323.639642 316.472168 238.245757 169.207585 255.929395
342.338054 258.418724 325.230827 317.709385 238.635990 169.079102 255.968100
343.340935 271.054340 326.839680 318.946674 239.021266 168.950035 256.005220
344.343389 284.069145 328.466297 320.184021 239.401452 168.820474 256.040740
345.345404 297.507243 330.110801 321.421406 239.776409 168.690509 256.074648
346.346960 311.383707 331.773341 322.658812 240.145998 168.560232 256.106926
347.348038 325.676142 333.454086 323.896216 240.510079 168.429737 256.137563
348.348616 340.320279 335.153227 325.133600 240.868516 168.299123 256.166549
349.348671 355.212570 336.870967 326.370946 241.221181 168.168492 256.193879
350.348184 10.221194 338.607520 327.608243 241.567954 168.037952 256.219554
351.347136 25.203946 340.363103 328.845482 241.908720 167.907611 256.243576
352.345510 40.028451 342.137925 330.082655 242.243366 167.777576 256.265948
353.343289 54.589051 343.932176 331.319754 242.571778 167.647946 256.286671
354.340459 68.816260 345.746019 332.556772 242.893837 167.518815 256.305739
355.337005 82.677834 347.579573 333.793699 243.209418 167.390273 256.323148
356.332919 96.173372 349.432904 335.030531 243.518388 167.262403 256.338891
357.328196 109.325608 351.306005 336.267264 243.820613 167.135291 256.352962
358.322838 122.171264 353.198780 337.503897 244.115952 167.009020 256.365357
359.316850 134.753339 355.111014 338.740431 244.404259 166.883673 256.376075
0.310240 147.115614 357.042348 339.976871 244.685384 166.759334 256.385114
1.303021 159.299488 358.992248 341.213222 244.959171 166.636085 256.392476
2.295208 171.342839 0.959968 342.449492 245.225461 166.514011 256.398165
3.286815 183.280467 2.944517 343.685689 245.484086 166.393195 256.402184
4.277859 195.145642 4.944606 344.921819 245.734875 166.273719 256.404537
5.268355 206.972264 6.958573 346.157890 245.977649 166.155662 256.405229
6.258319 218.797193 8.984409 347.393906 246.212223 166.039103 256.404264
7.247763 230.662321 11.019672 348.629871 246.438406 165.924120 256.401644
8.236698 242.616041 13.061442 349.865787 246.656003 165.810785 256.397373
9.225133 254.713766 15.106306 351.101653 246.864812 165.699171 256.391451
10.213073 267.017169 17.150329 352.337466 247.064625 165.589348 256.383881
11.200522 279.591790 19.189063 353.573220 247.255234 165.481384 256.374661
12.187480 292.502591 21.217564 354.808911 247.436423 165.375343 256.363793
13.173946 305.807075 23.230436 356.044527 247.607978 165.271290 256.351278
14.159912 319.545865 25.221900 357.280058 247.769686 165.169289 256.337115
15.145371 333.731339 27.185890 358.515493 247.921335 165.069405 256.321310
16.130313 348.336250 29.116158 359.750821 248.062726 164.971703 256.303870
17.114727 3.285863 31.006404 0.986033 248.193670 164.876252 256.284808
18.098601 18.458213 32.850393 2.221120 248.313995 164.783123 256.264143
19.081920 33.695894 34.642080 3.456076 248.423539 164.692384 256.241893
20.064667 48.828751 36.375707 4.690891 248.522153 164.604096 256.218077
21.046824 63.701383 38.045884 5.925554 248.609691 164.518313 256.192710
22.028370 78.196446 39.647652 7.160052 248.686010 164.435079 256.165802
23.009289 92.246848 41.176514 8.394374 248.750970 164.354434 256.137365
23.989572 105.835469 42.628443 9.628511 248.804432 164.276413 256.107407
24.969212 118.985931 43.999871 10.862461 248.846262 164.201049 256.075940
25.948212 131.749587 45.287660 12.096222 248.876329 164.128376 256.042981
26.926580 144.192870 46.489066 13.329800 248.894504 164.058428 256.008545
27.904326 156.387106 47.601700 14.563201 248.900667 163.991235 255.972651
28.881466 168.401372 48.623491 15.796433 248.894700 163.926830 255.935321
29.858015 180.298125 49.552659 17.029506 248.876493 163.865242 255.896575
30.833993 192.131098 50.387698 18.262432 248.845945 163.806501 255.856435
31.809418 203.944999 51.127371 19.495222 248.802961 163.750633 255.814924
32.784311 215.776640 51.770722 20.727884 248.747455 163.697662 255.772064
33.758689 227.657172 52.317104 21.960430 248.679353 163.647612 255.727876
34.732571 239.615050 52.766217 23.192867 248.598592 163.600501 255.682380
35.705973 251.679323 53.118166 24.425203 248.505122 163.556347 255.635598
36.678911 263.882684 53.373534 25.657441 248.398911 163.515165 255.587548
37.651397 276.263730 53.533454 26.889586 248.279944 163.476967 255.538249
38.623441 288.867801 53.599703 28.121639 248.148226 163.441764 255.487719
39.595053 301.745805 53.574786 29.353600 248.003787 163.409567 255.435978
40.566241 314.950423 53.462021 30.585469 247.846684 163.380384 255.383045
41.537008 328.529183 53.265616 31.817246 247.677008 163.354226 255.328943
42.507360 342.514230 52.990723 33.048928 247.494882 163.331101 255.273696
43.477298 356.909507 52.643468 34.280516 247.300474 163.311025 255.217333
44.446823 11.677752 52.230957 35.512009 247.093997 163.294011 255.159889
45.415931 26.731837 51.761229 36.743407 246.875712 163.280075 255.101400
46.384615 41.936197 51.243180 37.974707 246.645924 163.269229 255.041904
47.352859 57.122179 50.686444 39.205900 246.404981 163.261480 254.981436
48.320645 72.115324 50.101238 40.436974 246.153269 163.256825 254.920027
49.287951 86.765931 49.498174 41.667915 245.891204 163.255256 254.857705
50.254757 100.972037 48.888055 42.898708 245.619230 163.256760 254.794497
51.221050 114.688322 48.281643 44.129344 245.337821 163.261321 254.730430
52.186826 127.921641 47.689442 45.359820 245.047476 163.268926 254.665535
53.152085 140.718551 47.121477 46.590135 244.748720 163.279562 254.599845
54.116835 153.150702 46.587104 47.820295 244.442102 163.293217 254.533396
55.081087 165.301827 46.094853 49.050308 244.128196 163.309879 254.466224
56.044857 177.257790 45.652317 50.280184 243.807595 163.329536 254.398366
57.008162 189.099662 45.266073 51.509934 243.480916 163.352178 254.329860
57.971020 200.899275 44.941659 52.739570 243.148795 163.377790 254.260743
58.933452 212.716673 44.683578 53.969104 242.811885 163.406359 254.191054
59.895478 224.599138 44.495340 55.198548 242.470855 163.437870 254.120827
60.857119 236.581664 44.379532 56.427912 242.126388 163.472307 254.050099
61.818395 248.688827 44.337895 57.657209 241.779180 163.509651 253.978903
62.779326 260.937932 44.371427 58.886446 241.429935 163.549883 253.907273
63.739930 273.343070 44.480476 60.115633 241.079369 163.592982 253.835240
64.700225 285.919435 44.664847 61.344776 240.728203 163.638928 253.762835
65.660228 298.686998 44.923898 62.573882 240.377168 163.687697 253.690089
66.619954 311.672563 45.256629 63.802956 240.027000 163.739270 253.617033
67.579420 324.909261 45.661768 65.032005 239.678444 163.793625 253.543702
68.538639 338.432766 46.137846 66.261035 239.332248 163.850745 253.470130
69.497625 352.273848 46.683258 67.490053 238.989169 163.910615 253.396356
70.456391 6.447561 47.296323 68.719066 238.649966 163.973221 253.322422
71.414946 20.940593 47.975329 69.948081 238.315401 164.038553 253.248372
72.373294 35.700069 48.718570 71.177101 237.986235 164.106598 253.174254
73.331433 50.628767 49.524378 72.406123 237.663214 164.177342 253.100112
74.289353 65.591493 50.391149 73.635135 237.347070 164.250765 253.025986
75.247035 80.433888 51.317362 74.864102 237.038505 164.326841 252.951914
76.204460 95.008954 52.301599 76.092818 236.738188 164.405537 252.877930
77.161606 109.202212 53.342561 77.322498 236.446747 164.486821 252.804066
78.118460 122.947197 54.439069 78.551194 236.164773 164.570658 252.730357
79.075013 136.228378 55.590076 79.779978 235.892812 164.657019 252.656839
80.031266 149.074129 56.794660 81.008722 235.631371 164.745875 252.583550
80.987224 161.544802 58.052015 82.237413 235.380913 164.837198 252.510532
81.942897 173.720244 59.361449 83.466049 235.141861 164.930964 252.437823
82.898297 185.689111 60.722365 84.694637 234.914597 165.027147 252.365464
83.853440 197.540646 62.134250 85.923182 234.699465 165.125721 252.293495
84.808343 209.358618 63.596655 87.151693 234.496771 165.226662 252.221954
85.763023 221.216929 65.109173 88.380177 234.306783 165.329944 252.150878
86.717500 233.176480 66.671413 89.608642 234.129733 165.435539 252.080302
87.671792 245.283215 68.282966 90.837097 233.965821 165.543421 252.010260
88.625920 257.567531 69.943374 92.065548 233.815210 165.653562 251.940785
89.579903 270.045340 71.652080 93.294001 233.678038 165.765931 251.871905
90.533762 282.720933 73.408391 94.522464 233.554410 165.880500 251.803650
91.487516 295.591406 75.211418 95.750942 233.444410 165.997239 251.736047
92.441186 308.651849 77.060032 96.979441 233.348100 166.116119 251.669123
93.394793 321.900071 78.952806 98.207968 233.265528 166.237113 251.602906
94.348359 335.339452 80.887962 99.436532 233.196724 166.360197 251.537427
95.301907 348.978796 82.863334 100.665143 233.141713 166.485349 251.472718
96.255457 2.828569 84.876326 101.893811 233.100507 166.612551 251.408815
97.209029 16.893760 86.923898 103.122546 233.073112 166.741787 251.345754
98.162639 31.164561 89.002565 104.351357 233.059525 166.873040 251.283574
99.116295 45.607239 91.108418 105.580248 233.059731 167.006293 251.222313
100.070000 60.158508 93.237178 106.809218 233.073701 167.141525 251.162002
101.023746 74.726777 95.384265 108.038258 233.101386 167.278708 251.102674
101.977518 89.201857 97.544899 109.267354 233.142721 167.417814 251.044353
102.931298 103.471450 99.714206 110.496488 233.197616 167.558807 250.987064
103.885069 117.439502 101.887338 111.725642 233.265963 167.701654 250.930828
104.838816 131.040705 104.059593 112.954801 233.347637 167.846321 250.875670
105.792530 144.247531 106.226518 114.183952 233.442494 167.992779 250.821616
106.746208 157.069620 108.383946 115.413088 233.550377 168.141000 250.768694
107.699852 169.547824 110.528130 116.642204 233.671116 168.290958 250.716930
108.653468 181.745892 112.655746 117.871300 233.804532 168.442629 250.666354
109.607065 193.742028 114.763902 119.100373 233.950434 168.595989 250.616991
110.560654 205.621459 116.850140 120.329424 234.108626 168.751012 250.568868
111.514247 217.470249 118.912418 121.558453 234.278905 168.907674 250.522007
112.467856 229.370133 120.949078 122.787461 234.461062 169.065951 250.476430
113.421498 241.394044 122.958809 124.016447 234.654885 169.225816 250.432157
114.375186 253.602163 124.940604 125.245410 234.860159 169.387243 250.389207
115.328937 266.038625 126.893718 126.474352 235.076667 169.550205 250.347594
116.282767 278.729326 128.817625 127.703271 235.304189 169.714674 250.307332
117.236696 291.681446 130.711982 128.932168 235.542510 169.880622 250.268434
118.190743 304.885201 132.576588 130.161043 235.791414 170.048022 250.230910
119.144930 318.317833 134.411359 131.389899 236.050695 170.216848 250.194771
120.099281 331.949108 136.216293 132.618741 236.320153 170.387076 250.160031
121.053824 345.746955 137.991453 133.847578 236.599602 170.558687 250.126705
122.008586 359.681629 139.736937 135.076420 236.888868 170.731665 250.094812
122.963596 13.727189 141.452866 136.305280 237.187786 170.905995 250.064371
123.918876 27.859955 143.139358 137.534167 237.496204 171.081664 250.035404
124.874445 42.054590 144.796517 138.763089 237.813973 171.258657 250.007932
125.830315 56.279307 146.424418 139.992048 238.140949 171.436957 249.981970
126.786489 70.492138 148.023094 141.221040 238.476988 171.616542 249.957532
127.742960 84.640048 149.592528 142.450054 238.821943 171.797386 249.934628
128.699718 98.661878 151.132645 143.679076 239.175666 171.979461 249.913266
129.656748 112.494814 152.643308 144.908087 239.538004 172.162736 249.893450
130.614036 126.082755 154.124312 146.137070 239.908804 172.347181 249.875186
131.571569 139.384341 155.575378 147.366008 240.287908 172.532771 249.858483
132.529338 152.378684 156.996149 148.594887 240.675158 172.719478 249.843348
133.487337 165.067864 158.386182 149.823695 241.070397 172.907281 249.829791
134.445565 177.476345 159.744944 151.052423 241.473463 173.096158 249.817824
135.404022 189.648190 161.071800 152.281063 241.884196 173.286087 249.807455
136.362712 201.643071 162.366005 153.509606 242.302434 173.477049 249.798692
137.321638 213.531886 163.626698 154.738047 242.728018 173.669022 249.791543
138.280808 225.392381 164.852894 155.966378 243.160787 173.861984 249.786012
139.240228 237.304866 166.043469 157.194591 243.600582 174.055912 249.782103
140.199905 249.347887 167.197154 158.422680 244.047243 174.250784 249.779816
141.159847 261.593659 168.312525 159.650636 244.500615 174.446576 249.779152
142.120065 274.103182 169.387990 160.878452 244.960542 174.643263 249.780108
143.080569 286.921218 170.421778 162.106122 245.426870 174.840821 249.782680
144.041373 300.071684 171.411931 163.333639 245.899450 175.039223 249.786862
145.002493 313.554381 172.356289 164.560999 246.378136 175.238448 249.792650
145.963949 327.344139 173.252484 165.788201 246.862790 175.438471 249.800038
146.925767 341.393135 174.097930 167.015251 247.353287 175.639276 249.809024
147.887977 355.636437 174.889809 168.242157 247.849510 175.840846 249.819611
148.850609 9.999816 175.625069 169.468932 248.351357 176.043171 249.831802
149.813696 24.408111 176.300414 170.695592 248.858738 176.246241 249.845603
150.777263 38.792337 176.912298 171.922147 249.371566 176.450044 249.861020
151.741331 53.094219 177.456936 173.148607 249.889763 176.654567 249.878055
152.705909 67.267773 177.930313 174.374974 250.413248 176.859790 249.896705
153.671001 81.278444 178.328220 175.601243 250.941942 177.065693 249.916968
154.636602 95.100852 178.646295 176.827407 251.475764 177.272248 249.938835
155.602703 108.716304 178.880101 178.053454 252.014631 177.479430 249.962299
156.569294 122.110996 179.025214 179.279371 252.558462 177.687213 249.987350
157.536362 135.275366 179.077359 180.505145 253.107172 177.895570 250.013983
158.503897 148.204639 179.032571 181.730762 253.660679 178.104480 250.042191
159.471890 160.900228 178.887408 182.956213 254.218897 178.313920 250.071970
160.440333 173.371504 178.639199 184.181486 254.781742 178.523870 250.103316
161.409221 185.637417 178.286351 185.406572 255.349128 178.734312 250.136228
162.378549 197.727624 177.828687 186.631461 255.920965 178.945227 250.170699
163.348315 209.682889 177.267822 187.856143 256.497166 179.156595 250.206726
164.318516 221.554723 176.607545 189.080608 257.077638 179.368397 250.244300
165.289149 233.404280 175.854179 190.304846 257.662292 179.580611 250.283415
166.260213 245.300540 175.016892 191.528844 258.251035 179.793216 250.324058
167.231708 257.317744 174.107889 192.752592 258.843774 180.006190 250.366220
168.203634 269.531930 173.142459 193.976077 259.440417 180.219510 250.409887
169.175991 282.016356 172.138819 195.199287 260.040870 180.433152 250.455044
170.148783 294.835607 171.117744 196.422212 260.645042 180.647092 250.501677
171.122015 308.038390 170.101967 197.644841 261.252842 180.861307 250.549768
172.095696 321.649480 169.115401 198.867165 261.864180 181.075774 250.599303
173.069842 335.662069 168.182220 200.089184 262.478976 181.290473 250.650267
174.044474 350.032577 167.325901 201.310898 263.097153 181.505389 250.702651
175.019620 4.680486 166.568306 202.532319 263.718647 181.720509 250.756447
175.995314 19.495131 165.928876 203.753460 264.343402 181.935825 250.811652
176.971587 34.349443 165.424024 204.974340 264.971373 182.151328 250.868262
177.948465 49.117786 165.066726 206.194973 265.602517 182.367006 250.926272
178.925969 63.693026 164.866342 207.415370 266.236792 182.582843 250.985673
179.904107 77.998153 164.828621 208.635534 266.874158 182.798819 251.046451
180.882881 91.990141 164.955870 209.855465 267.514571 183.014908 251.108591
181.862287 105.656808 165.247246 211.075159 268.157990 183.231083 251.172076
182.842318 119.009333 165.699111 212.294610 268.804371 183.447303 251.236888
183.822966 132.073464 166.305440 213.513811 269.453670 183.663507 251.303014
184.804221 144.881658 167.058248 214.732755 270.105846 183.879744 251.370440
185.786073 157.467363 167.948018 215.951434 270.760853 184.096009 251.439154
186.768513 169.861795 168.964121 217.169843 271.418649 184.312248 251.509145
187.751532 182.093020 170.095211 218.387972 272.079186 184.528434 251.580402
188.735121 194.186882 171.329593 219.605813 272.742416 184.744549 251.652914
189.719270 206.169160 172.655549 220.823356 273.408290 184.960572 251.726671
190.703969 218.068322 174.061618 222.040588 274.076756 185.176484 251.801658
191.689209 229.918269 175.536828 223.257498 274.747757 185.392263 251.877862
192.674979 241.760572 177.070869 224.474069 275.421238 185.607887 251.955267
193.661269 253.645859 178.654214 225.690287 276.097139 185.823332 252.033855
194.648069 265.634077 180.278196 226.906134 276.775401 186.038575 252.113608
195.635371 277.793439 181.935036 228.121592 277.455963 186.253591 252.194507
196.623165 290.197768 183.617843 229.336642 278.138762 186.468354 252.276531
197.611445 302.921874 185.320578 230.551267 278.823735 186.682839 252.359659
198.600207 316.034511 187.038013 231.765448 279.510822 186.897023 252.443870
199.589453 329.588593 188.765663 232.979171 280.199961 187.110882 252.529146
200.579188 343.609011 190.499720 234.192424 280.891096 187.324396 252.615468
201.569426 358.079795 192.236986 235.405202 281.584176 187.537549 252.702824
202.560190 12.934332 193.974800 236.617506 282.279159 187.750329 252.791202
203.551508 28.053963 195.710972 237.829345 282.976008 187.962726 252.880595
204.543408 43.279407 197.443715 239.040730 283.674693 188.174728 252.970996
205.535916 58.434899 199.171589 240.251668 284.375187 188.386321 253.062392
206.529047 73.358326 200.893442 241.462166 285.077463 188.597482 253.154768
207.522811 87.926893 202.608372 242.672224 285.781494 188.808185 253.248104
208.517209 102.070273 204.315689 243.881838 286.487252 189.018402 253.342378
209.512238 115.769804 206.014880 245.091004 287.194713 189.228103 253.437568
210.507893 129.047968 207.705588 246.299715 287.903850 189.437261 253.533655
211.504166 141.954062 209.387584 247.507963 288.614641 189.645849 253.630623
212.501050 154.550590 211.060743 248.715741 289.327061 189.853844 253.728456
213.498536 166.902619 212.725034 249.923040 290.041087 190.061223 253.827139
214.496613 179.070631 214.380522 251.129847 290.756691 190.267962 253.926659
215.495271 191.106587 216.027330 252.336151 291.473848 190.474040 254.027002
216.494497 203.052673 217.665481 253.541935 292.192527 190.679435 254.128153
217.494277 214.942207 219.295240 254.747180 292.912697 190.884121 254.230098
218.494595 226.802184 220.916819 255.951865 293.634322 191.088076 254.332819
219.495435 238.656925 222.530450 257.155965 294.357367 191.291273 254.436297
220.496780 250.532201 224.136380 258.359453 295.081790 191.493686 254.540514
221.498609 262.459195 225.734869 259.562298 295.807550 191.695287 254.645448
222.500906 274.477668 227.326182 260.764468 296.534603 191.896047 254.751078
223.503651 286.637819 228.910586 261.965928 297.262903 192.095938 254.857381
224.506828 299.000359 230.488345 263.166643 297.992404 192.294931 254.964333
225.510420 311.634358 232.059721 264.366575 298.723059 192.492998 255.071913
226.514415 324.612277 233.624967 265.565688 299.454822 192.690112 255.180097
227.518804 338.001567 235.184329 266.763946 300.187648 192.886247 255.288867
228.523585 351.852406 236.738039 267.961317 300.921495 193.081383 255.398204
229.528762 6.182127 238.286318 269.157771 301.656326 193.275500 255.508094
230.534348 20.959045 239.829368 270.353286 302.392106 193.468584 255.618526
231.540361 36.091344 241.367374 271.547843 303.128809 193.660619 255.729489
232.546821 51.428532 242.900487 272.741427 303.866410 193.851590 255.840973
233.553747 66.780436 244.428827 273.934019 304.604885 194.041475 255.952963
234.561152 81.950774 245.952466 275.125604 305.344210 194.230247 256.065437
235.569044 96.773597 247.471430 276.316159 306.084364 194.417874 256.178373
236.577425 111.138901 248.985692 277.505663 306.825325 194.604321 256.291746
237.586294 125.000426 250.495166 278.694094 307.567076 194.789555 256.405533
238.595648 138.368014 251.999699 279.881429 308.309603 194.973547 256.519714
239.605484 151.291855 253.499066 281.067645 309.052893 195.156266 256.634273
240.615796 163.845569 254.992952 282.252717 309.796934 195.337686 256.749194
241.626574 176.111996 256.480945 283.436615 310.541713 195.517781 256.864462
242.637810 188.172884 257.962516 284.619307 311.287214 195.696524 256.980062
243.649492 200.102202 259.437007 285.800756 312.033421 195.873889 257.095978
244.661603 211.962368 260.903607 286.980924 312.780315 196.049847 257.212194
245.674128 223.802817 262.361331 288.159764 313.527876 196.224371 257.328693
246.687048 235.660518 263.808997 289.337228 314.276078 196.397431 257.445454
247.700340 247.562205 265.245190 290.513261 315.024897 196.568994 257.562459
248.713982 259.528009 266.668233 291.687804 315.774303 196.739031 257.679684
249.727948 271.576023 268.076142 292.860793 316.524263 196.907507 257.797107
250.742214 283.727109 269.466588 294.032162 317.274746 197.074390 257.914705
251.756753 296.009144 270.836838 295.201836 318.025715 197.239645 258.032453
252.771541 308.459871 272.183698 296.369743 318.777135 197.403241 258.150327
253.786555 321.127595 273.503452 297.535805 319.528970 197.565146 258.268304
254.801775 334.069063 274.791780 298.699942 320.281186 197.725331 258.386364
255.817186 347.343907 276.043679 299.862075 321.033747 197.883768 258.504488
256.832777 1.005157 277.253379 301.022126 321.786625 198.040434 258.622658
257.848545 15.085919 278.414242 302.180017 322.539789 198.195308 258.740851
258.864492 29.583650 279.518674 303.335670 323.293215 198.348371 258.859021
259.880624 44.445891 280.558029 304.489012 324.046881 198.499603 258.977198
260.896950 59.563773 281.522539 305.639968 324.800763 198.648982 259.095411
261.913482 74.779697 282.401259 306.788463 325.554839 198.796482 259.213608
262.930224 89.911000 283.182068 307.934420 326.309088 198.942071 259.331756
263.947184 104.783193 283.851747 309.077766 327.063488 199.085710 259.449829
264.964364 119.260629 284.396153 310.218425 327.818024 199.227364 259.567803
265.981767 133.264119 284.800554 311.356326 328.572682 199.366997 259.685655
266.999395 146.772712 285.050142 312.491397 329.327457 199.504576 259.803367
268.017250 159.813860 285.130793 313.623565 330.082344 199.640071 259.920923
269.035329 172.448660 285.030094 314.752752 330.837339 199.773453 260.038307
270.053627 184.757304 284.738633 315.878876 331.592438 199.904693 260.155505
271.072137 196.827246 284.251531 317.001845 332.347633 200.033763 260.272501
272.090847 208.744553 283.570047 318.121565 333.102916 200.160632 260.389279
273.109743 220.588002 282.703076 319.237932 333.858277 200.285271 260.505820
274.128810 232.425302 281.668212 320.350836 334.613703 200.407648 260.622106
275.148026 244.311014 280.492063 321.460157 335.369179 200.527730 260.738117
276.167370 256.286014 279.209535 322.565772 336.124686 200.645485 260.853830
277.186817 268.378496 277.861979 323.667545 336.880204 200.760879 260.969223
278.206339 280.606515 276.494384 324.765333 337.635712 200.873876 261.084271
279.225907 292.981816 275.152003 325.858985 338.391184 200.984444 261.198950
280.245493 305.514414 273.877007 326.948342 339.146595 201.092547 261.313236
281.265067 318.217022 272.705731 328.033236 339.901917 201.198155 261.427103
282.284602 331.108302 271.666873 329.113493 340.657126 201.301238 261.540531
283.304075 344.213923 270.780788 330.188932 341.412196 201.401769 261.653500
284.323467 357.564651 270.059740 331.259366 342.167102 201.499725 261.765991
285.342762 11.191031 269.508850 332.324605 342.921824 201.595085 261.877990
286.361951 25.114806 269.127413 333.384449 343.676342 201.687832 261.989484
287.381028 39.338061 268.910333 334.438697 344.430637 201.777948 262.100461
288.399990 53.832397 268.849461 335.487140 345.184689 201.865414 262.210906
289.418837 68.531783 268.934743 336.529564 345.938479 201.950210 262.320803
290.437569 83.333191 269.155133 337.565749 346.691988 202.032310 262.430132
291.456188 98.107378 269.499282 338.595472 347.445194 202.111684 262.538869
292.474696 112.718241 269.956016 339.618508 348.198081 202.188300 262.646991
293.493097 127.044983 270.514660 340.634631 348.950636 202.262127 262.754471
294.511399 141.000002 271.165232 341.643617 349.702852 202.333136 262.861292
295.529608 154.537895 271.898542 342.645236 350.454727 202.401301 262.967433
296.547732 167.655226 272.706233 343.639254 351.206263 202.466600 263.072882
297.565776 180.383844 273.580767 344.625426 351.957463 202.529011 263.177623
298.583741 192.781382 274.515397 345.603495 352.708329 202.588514 263.281643
299.601625 204.921671 275.504110 346.573187 353.458862 202.645087 263.384925
300.619421 216.886465 276.541575 347.534216 354.209059 202.698708 263.487455
301.637120 228.758839 277.623077 348.486275 354.958918 202.749357 263.589212
302.654708 240.618054 278.744459 349.429044 355.708431 202.797010 263.690179
303.672170 252.535562 279.902064 350.362183 356.457592 202.841646 263.790335
304.689488 264.571906 281.092679 351.285335 357.206390 202.883243 263.889658
305.706639 276.774498 282.313488 352.198120 357.954813 202.921779 263.988125
306.723598 289.176435 283.562025 353.100140 358.702846 202.957233 264.085712
307.740340 301.796596 284.836138 353.990974 359.450473 202.989585 264.182397
308.756835 314.641194 286.133949 354.870177 0.197679 203.018815 264.278155
309.773056 327.706626 287.453830 355.737281 0.944443 203.044911 264.372964
310.788976 340.983087 288.794369 356.591793 1.690751 203.067861 264.466805
311.804570 354.458084 290.154353 357.433198 2.436586 203.087658 264.559662
312.819820 8.118819 291.532744 358.260954 3.181933 203.104301 264.651520
313.834707 21.952675 292.928656 359.074495 3.926778 203.117791 264.742368
314.849219 35.945478 294.341344 359.873231 4.671109 203.128132 264.832194
315.863345 50.077893 295.770183 0.656545 5.414910 203.135325 264.920986
316.877076 64.321005 297.214655 1.423796 6.158166 203.139373 265.008730
317.890405 78.632641 298.674338 2.174320 6.900860 203.140274 265.095409
318.903327 92.956109 300.148893 2.907428 7.642975 203.138026 265.181002
319.915840 107.222565 301.638061 3.622414 8.384495 203.132622 265.265488
320.927945 121.357107 303.141649 4.318553 9.125406 203.124059 265.348846
321.939647 135.287443 304.659533 4.995107 9.865701 203.112334 265.431056
322.950957 148.953014 306.191642 5.651319 10.605377 203.097448 265.512101
323.961887 162.312423 307.737961 6.286417 11.344436 203.079407 265.591968
324.972451 175.347773 309.298517 6.899607 12.082886 203.058216 265.670645
325.982660 188.065609 310.873380 7.490067 12.820732 203.033888 265.748121
326.992525 200.495048 312.462650 8.056951 13.557984 203.006433 265.824385
328.002049 212.684120 314.066461 8.599381 14.294645 202.975863 265.899422
329.011235 224.695273 315.684968 9.116447 15.030720 202.942190 265.973219
330.020079 236.600738 317.318350 9.607213 15.766210 202.905428 266.045760
331.028577 248.478068 318.966804 10.070714 16.501115 202.865591 266.117029
332.036719 260.405900 320.630543 10.505960 17.235432 202.822694 266.187006
333.044494 272.459804 322.309789 10.911938 17.969158 202.776754 266.255673
334.051889 284.708082 324.004770 11.287615 18.702288 202.727789 266.323011
335.058885 297.207432 325.715713 11.631942 19.434814 202.675821 266.389000
336.065463 309.998667 327.442844 11.943858 20.166729 202.620870 266.453620
337.071602 323.102929 329.186373 12.222294 20.898023 202.562966 266.516853
338.077279 336.519126 330.946494 12.466183 21.628687 202.502138 266.578681
339.082472 350.223457 332.723376 12.674465 22.358713 202.438424 266.639091
340.087160 4.171666 334.517149 12.846097 23.088092 202.371868 266.698073
341.091325 18.304150 336.327894 12.980073 23.816819 202.302517 266.755620
342.094950 32.553171 338.155627 13.075431 24.544886 202.230423 266.811725
343.098020 46.850708 340.000281 13.131278 25.272282 202.155638 266.866383
344.100520 61.135125 341.861681 13.146808 25.998997 202.078213 266.919583
345.102438 75.355281 343.739524 13.121328 26.725017 201.998197 266.971316
346.103763 89.471531 345.633352 13.054285 27.450326 201.915638 267.021565
347.104488 103.454124 347.542519 12.945289 28.174910 201.830581 267.070318
348.104609 117.280173 349.466142 12.794147 28.898758 201.743076 267.117557
349.104129 130.930566 351.403089 12.600884 29.621861 201.653170 267.163271
350.103057 144.387956 353.351926 12.365771 30.344216 201.560917 267.207448
351.101406 157.636434 355.310868 12.089348 31.065826 201.466373 267.250080
352.099192 170.662921 357.277727 11.772441 31.786696 201.369599 267.291160
353.096433 183.459810 359.249863 11.416179 32.506835 201.270656 267.330685
354.093148 196.028063 1.224136 11.022003 33.226253 201.169609 267.368650
355.089352 208.379982 3.196869 10.591680 33.944961 201.066525 267.405050
356.085058 220.541035 5.163812 10.127298 34.662966 200.961469 267.439879
357.080275 232.550453 7.120135 9.631274 35.380277 200.854508 267.473129
358.075008 244.460620 9.060422 9.106339 36.096897 200.745710 267.504791
359.069262 256.335421 10.978712 8.555531 36.812832 200.635144 267.534856
0.063035 268.247744 12.868545 7.982169 37.528081 200.522879 267.563312
1.056327 280.276208 14.723046 7.389828 38.242648 200.408987 267.590149
2.049132 292.501001 16.535033 6.782298 38.956531 200.293540 267.615357
3.041443 304.998592 18.297140 6.163546 39.669729 200.176615 267.638925
4.033251 317.835060 20.001955 5.537662 40.382242 200.058287 267.660842
5.024544 331.058035 21.642159 4.908807 41.094066 199.938639 267.681101
6.015310 344.687894 23.210659 4.281160 41.805199 199.817755 267.699695
7.005535 358.709826 24.700704 3.658862 42.515642 199.695726 267.716624
7.995205 13.069483 26.105981 3.045967 43.225394 199.572648 267.731888
8.984306 27.675246 27.420683 2.446398 43.934453 199.448618 267.745493
9.972822 42.408826 28.639555 1.863899 44.642817 199.323738 267.757444
10.960737 57.142832 29.757922 1.302008 45.350480 199.198104 267.767743
11.948033 71.760518 30.771701 0.764027 46.057429 199.071809 267.776392
12.934694 86.171609 31.677412 0.252992 46.763652 198.944942 267.783387
13.920705 100.319974 32.472190 359.771664 47.469134 198.817589 267.788724
14.906059 114.182605 33.153800 359.322505 48.173863 198.689834 267.792401
15.890754 127.762435 33.720669 358.907677 48.877831 198.561764 267.794415
16.874795 141.078583 34.171932 358.529028 49.581035 198.433465 267.794767
17.858193 154.157071 34.507488 358.188099 50.283477 198.305026 267.793462
18.840965 167.023828 34.728079 357.886128 50.985162 198.176537 267.790507
19.823130 179.700714 34.835376 357.624057 51.686099 198.048089 267.785909
20.804709 192.204534 34.832078 357.402550 52.386298 197.919772 267.779677
21.785722 204.548539 34.722003 357.222008 53.085771 197.791677 267.771819
22.766191 216.745604 34.510176 357.082589 53.784528 197.663894 267.762344
23.746132 228.812159 34.202887 356.984232 54.482579 197.536508 267.751258
24.725562 240.771984 33.807728 356.926680 55.179933 197.409607 267.738566
25.704493 252.659176 33.333576 356.909503 55.876597 197.283275 267.724275
26.682936 264.519886 32.790523 356.932121 56.572577 197.157595 267.708387
27.660900 276.412682 32.189752 356.993827 57.267877 197.032649 267.690906
28.638390 288.407492 31.543353 357.093810 57.962503 196.908519 267.671838
29.615412 300.583059 30.864078 357.231171 58.656456 196.785286 267.651185
30.591968 313.022661 30.165058 357.404940 59.349741 196.663031 267.628955
31.568061 325.807631 29.459495 357.614095 60.042361 196.541838 267.605155
32.543688 339.008157 28.760341 357.857572 60.734319 196.421787 267.579792
33.518850 352.671259 28.079996 358.134280 61.425620 196.302965 267.552881
34.493542 6.806990 27.430036 358.443111 62.116269 196.185457 267.524437
35.467761 21.376016 26.820991 358.782955 62.806270 196.069355 267.494479
36.441497 36.283895 26.262177 359.152704 63.495629 195.954748 267.463032
37.414738 51.387675 25.761603 359.551267 64.184345 195.841720 267.430115
38.387468 66.516773 25.325923 359.977572 64.872412 195.730354 267.395749
39.359664 81.503116 24.960460 0.430579 65.559820 195.620720 267.359949
40.331306 96.209967 24.669265 0.909283 66.246553 195.512884 267.322728
41.302379 110.549555 24.455219 1.412716 66.932598 195.406908 267.284099
42.272871 124.485991 24.320148 1.939954 67.617946 195.302850 267.244075
43.242784 138.026657 24.264958 2.490107 68.302590 195.200770 267.202677
44.212123 151.208180 24.289763 3.062327 68.986532 195.100728 267.159924
45.180902 164.082223 24.394020 3.655795 69.669777 195.002782 267.115841
46.149138 176.704026 24.576652 4.269723 70.352332 194.906991 267.070455
47.116852 189.124657 24.836162 4.903353 71.034208 194.813411 267.023790
48.084065 201.386879 25.170736 5.555949 71.715415 194.722098 266.975874
49.050799 213.524122 25.578333 6.226803 72.395965 194.633102 266.926733
50.017077 225.561924 26.056761 6.915228 73.075868 194.546473 266.876392
50.982918 237.521134 26.603746 7.620559 73.755134 194.462257 266.824874
51.948342 249.422115 27.216980 8.342155 74.433772 194.380496 266.772202
52.913366 261.289157 27.894170 9.079392 75.111790 194.301231 266.718400
53.878006 273.154389 28.633072 9.831669 75.789195 194.224500 266.663487
54.842277 285.060611 29.431519 10.598405 76.465992 194.150339 266.607487
55.806192 297.062698 30.287441 11.379039 77.142189 194.078784 266.550422
56.769764 309.227275 31.198882 12.173030 77.817791 194.009866 266.492314
57.733003 321.630386 32.164011 12.979855 78.492805 193.943621 266.433188
58.695920 334.352673 33.181131 13.799013 79.167236 193.880082 266.373071
59.658526 347.471443 34.248683 14.630017 79.841095 193.819282 266.311992
60.620829 1.049060 35.365244 15.472402 80.514387 193.761256 266.249982
61.582836 15.117906 36.529534 16.325716 81.187125 193.706041 266.187077
62.544551 29.664089 37.740409 17.189528 81.859315 193.653673 266.123315
63.505973 44.614963 38.996857 18.063419 82.530967 193.604189 266.058736
64.467094 59.837704 40.297995 18.946988 83.202080 193.557619 265.993378
65.427897 75.154545 41.643059 19.839850 83.872650 193.513986 265.927274
66.388361 90.373273 43.031402 20.741636 84.542666 193.473305 265.860456
67.348462 105.322834 44.462487 21.652003 85.212112 193.435586 265.792950
68.308180 119.880671 45.935883 22.570629 85.880975 193.400834 265.724786
69.267504 133.983654 47.451253 23.497221 86.549247 193.369055 265.655995
70.226432 147.623434 49.008342 24.431508 87.216926 193.340256 265.586612
71.184972 160.832652 50.606956 25.373241 87.884013 193.314446 265.516676
72.143135 173.668882 52.246939 26.322185 88.550515 193.291632 265.446226
73.100938 186.200597 53.928151 27.278118 89.216442 193.271822 265.375304
74.058401 198.496836 55.650433 28.240828 89.881804 193.255020 265.303949
75.015544 210.620583 57.413579 29.210111 90.546611 193.241230 265.232201
75.972387 222.625341 59.217296 30.185772 91.210873 193.230453 265.160097
76.928952 234.554256 61.061165 31.167619 91.874599 193.222688 265.087673
77.885259 246.441259 62.944595 32.155467 92.537799 193.217931 265.014965
78.841326 258.313747 64.866773 33.149136 93.200481 193.216177 264.942007
79.797175 270.196271 66.826616 34.148452 93.862653 193.217419 264.868830
80.752824 282.114638 68.822722 35.153244 94.524320 193.221648 264.795467
81.708290 294.099792 70.853321 36.163345 95.185492 193.228854 264.721951
82.663592 306.190843 72.916243 37.178593 95.846174 193.239030 264.648313
83.618747 318.436716 75.008887 38.198832 96.506374 193.252164 264.574587
84.573775 330.895891 77.128213 39.223909 97.166102 193.268249 264.500806
85.528691 343.633747 79.270756 40.253676 97.825366 193.287278 264.427008
86.483515 356.716932 81.432658 41.287988 98.484178 193.309246 264.353231
87.438263 10.204257 83.609722 42.326705 99.142549 193.334149 264.279515
88.392950 24.134092 85.797501 43.369691 99.800491 193.361984 264.205905
89.347587 38.509561 87.991385 44.416810 100.458016 193.392750 264.132445
90.302180 53.285031 90.186734 45.467928 101.115130 193.426442 264.059178
91.256723 68.359696 92.378932 46.522910 101.771836 193.463053 263.986146
92.211205 83.584169 94.563521 47.581621 102.428129 193.502567 263.913384
93.165604 98.781890 96.736337 48.643928 103.083996 193.544963 263.840926
94.119895 113.779858 98.893535 49.709707 103.739425 193.590215 263.768801
95.074060 128.437823 101.031662 50.778846 104.394402 193.638299 263.697041
96.028083 142.666207 103.147687 51.851248 105.048920 193.689190 263.625681
96.981962 156.429579 105.239015 52.926830 105.702979 193.742866 263.554759
97.935700 169.738949 107.303471 54.005521 106.356581 193.799310 263.484314
98.889306 182.638742 109.339274 55.087258 107.009734 193.858503 263.414388
99.842793 195.193331 111.345004 56.171982 107.662447 193.920425 263.345019
100.796178 207.475779 113.319553 57.259639 108.314728 193.985056 263.276246
101.749476 219.559579 115.262088 58.350176 108.966586 194.052375 263.208105
102.702704 231.513194 117.172000 59.443540 109.618030 194.122359 263.140628
103.655880 243.396913 119.048869 60.539682 110.269067 194.194984 263.073849
104.609022 255.261562 120.892418 61.638550 110.919705 194.270223 263.007797
105.562148 267.148725 122.702481 62.740096 111.569950 194.348051 262.942501
106.515275 279.092220 124.478974 63.844272 112.219809 194.428441 262.877987
107.468423 291.120532 126.221862 64.951030 112.869290 194.511365 262.814281
108.421611 303.259831 127.931142 66.060323 113.518398 194.596797 262.751411
109.374859 315.537062 129.606816 67.172105 114.167142 194.684710 262.689400
110.328189 327.982513 131.248881 68.286332 114.815531 194.775081 262.628277
111.281623 340.631202 132.857308 69.402961 115.463575 194.867887 262.568069
112.235184 353.522473 134.432032 70.521949 116.111286 194.963108 262.508807
113.188897 6.697213 135.972939 71.643254 116.758677 195.060726 262.450521
114.142782 20.192367 137.479856 72.766836 117.405761 195.160726 262.393245
115.096860 34.032760 138.952538 73.892651 118.052553 195.263092 262.337012
116.051147 48.221082 140.390660 75.020654 118.699061 195.367810 262.281856
117.005650 62.728101 141.793806 76.150796 119.345293 195.474860 262.227808
117.960369 77.486426 143.161458 77.283022 119.991250 195.584221 262.174894
118.915295 92.391543 144.492988 78.417272 120.636925 195.695865 262.123138
119.870408 107.312223 145.787649 79.553487 121.282307 195.809761 262.072559
120.825689 122.108881 147.044575 80.691606 121.927383 195.925875 262.023173
121.781117 136.654693 148.262772 81.831580 122.572140 196.044174 261.975002
122.736680 150.853096 149.441118 82.973366 123.216569 196.164630 261.928068
123.692369 164.647289 150.578356 84.116933 123.860669 196.287216 261.882395
124.648184 178.021102 151.673086 85.262258 124.504446 196.411909 261.838011
125.604130 190.993488 152.723755 86.409324 125.147915 196.538684 261.794941
126.560214 203.609854 153.728650 87.558116 125.791086 196.667518 261.753208
127.516444 215.932910 154.685891 88.708620 126.433965 196.798386 261.712836
128.472830 228.034579 155.593422 89.860824 127.076554 196.931260 261.673841
129.429385 239.989527 156.449011 91.014716 127.718858 197.066115 261.636243
130.386119 251.870341 157.250239 92.170281 128.360881 197.202920 261.600053
131.343046 263.744076 157.994510 93.327509 129.002628 197.341648 261.565287
132.300178 275.669933 158.679044 94.486386 129.644105 197.482269 261.531955
133.257530 287.697894 159.300895 95.646901 130.285315 197.624753 261.500066
134.215119 299.868207 159.856958 96.809042 130.926265 197.769073 261.469631
135.172961 312.211689 160.343999 97.972797 131.566962 197.915198 261.440658
136.131078 324.750751 160.758685 99.138158 132.207414 198.063105 261.413156
137.089491 337.500939 161.097632 100.305116 132.847629 198.212767 261.387136
138.048226 350.472661 161.357466 101.473662 133.487621 198.364164 261.362612
139.007309 3.672616 161.534901 102.643790 134.127403 198.517277 261.339595
139.966768 17.104410 161.626843 103.815493 134.766990 198.672089 261.318104
140.926627 30.767903 161.630509 104.988761 135.406395 198.828586 261.298153
141.886909 44.657092 161.543582 106.163581 136.045631 198.986751 261.279758
142.847630 58.756734 161.364384 107.339937 136.684708 199.146567 261.262934
143.808799 73.038418 161.092082 108.517805 137.323628 199.308012 261.247689
144.770417 87.457316 160.726915 109.697156 137.962389 199.471063 261.234032
145.732476 101.951073 160.270438 110.877954 138.600986 199.635690 261.221964
146.694963 116.442082 159.725774 112.060164 139.239408 199.801863 261.211488
147.657859 130.843563 159.097851 113.243747 139.877645 199.969551 261.202605
148.621150 145.068626 158.393606 114.428673 140.515688 200.138725 261.195318
149.584823 159.040456 157.622130 115.614915 141.153534 200.309360 261.189634
150.548867 172.701316 156.794725 116.802453 141.791182 200.481432 261.185560
151.513278 186.018507 155.924850 117.991274 142.428634 200.654922 261.183107
152.478053 198.986497 155.027934 119.181367 143.065895 200.829806 261.182281
153.443193 211.625507 154.121069 120.372722 143.702968 201.006064 261.183089
154.408698 223.977609 153.222565 121.565330 144.339858 201.183670 261.185534
155.374570 236.101568 152.351418 122.759184 144.976567 201.362601 261.189615
156.340811 248.067411 151.526716 123.954275 145.613099 201.542829 261.195333
157.307427 259.951347 150.767034 125.150594 146.249455 201.724329 261.202683
158.274422 271.831198 150.089859 126.348134 146.885640 201.907073 261.211661
159.241803 283.782318 149.511097 127.546887 147.521654 202.091035 261.222261
160.209577 295.873809 149.044686 128.746845 148.157502 202.276187 261.234478
161.177756 308.164906 148.702326 129.948002 148.793188 202.462504 261.248303
162.146352 320.701540 148.493330 131.150353 149.428718 202.649959 261.263731
163.115383 333.513312 148.424588 132.353895 150.064099 202.838531 261.280757
164.084868 346.611336 148.500610 133.558629 150.699342 203.028200 261.299376
165.054833 359.987573 148.723639 134.764554 151.334459 203.218947 261.319588
166.025306 13.616218 149.093802 135.971673 151.969466 203.410759 261.341393
166.996313 27.457328 149.609287 137.179988 152.604377 203.603623 261.364794
167.967883 41.462249 150.266536 138.389497 153.239208 203.797526 261.389791
168.940038 55.579714 151.060433 139.600196 153.873968 203.992452 261.416384
169.912791 69.761083 151.984512 140.812071 154.508663 204.188384 261.444571
170.886152 83.963440 153.031159 142.025105 155.143293 204.385300 261.474344
171.860119 98.149936 154.191827 143.239272 155.777855 204.583174 261.505694
172.834687 112.287762 155.457259 144.454543 156.412339 204.781981 261.538609
173.809845 126.344928 156.817715 145.670890 157.046737 204.981691 261.573079
174.785580 140.287392 158.263206 146.888281 157.681042 205.182280 261.609092
175.761880 154.077947 159.783710 148.106691 158.315246 205.383723 261.646642
176.738732 167.677671 161.369384 149.326096 158.949346 205.585999 261.685724
177.716127 181.049837 163.010744 150.546476 159.583343 205.789089 261.726334
178.694055 194.165346 164.698817 151.767814 160.217236 205.992974 261.768468
179.672508 207.008197 166.425253 152.990093 160.851027 206.197634 261.812121
180.651477 219.579611 168.182409 154.213298 161.484716 206.403049 261.857287
181.630954 231.899978 169.963388 155.437413 162.118305 206.609195 261.903955
182.610933 244.008539 171.762056 156.662423 162.751791 206.816050 261.952113
183.591406 255.961239 173.573028 157.888312 163.385175 207.023588 262.001748
184.572369 267.827437 175.391632 159.115065 164.018455 207.231784 262.052845
185.553818 279.685978 177.213868 160.342668 164.651631 207.440613 262.105388
186.535750 291.620881 179.036346 161.571108 165.284704 207.650049 262.159362
187.518165 303.716587 180.856232 162.800372 165.917674 207.860067 262.214750
188.501066 316.052504 182.671179 164.030448 166.550544 208.070643 262.271535
189.484459 328.696585 184.479277 165.261329 167.183319 208.281755 262.329703
190.468353 341.697964 186.278991 166.493009 167.816004 208.493383 262.389240
191.452763 355.079292 188.069112 167.725485 168.448610 208.705508 262.450134
192.437711 8.830349 189.848712 168.958759 169.081151 208.918118 262.512377
193.423222 22.905323 191.617099 170.192834 169.713642 209.131199 262.575961
194.409322 37.226159 193.373779 171.427714 170.346098 209.344741 262.640882
195.396036 51.692970 195.118432 172.663400 170.978532 209.558731 262.707130
196.383385 66.199667 196.850863 173.899885 171.610953 209.773154 262.774697
197.371381 80.650438 198.570956 175.137159 172.243363 209.987989 262.843567
198.360031 94.972031 200.278712 176.375204 172.875758 210.203212 262.913723
199.349332 109.118743 201.974209 177.613996 173.508132 210.418797 262.985147
200.339281 123.070074 203.657576 178.853511 174.140475 210.634718 263.057819
201.329867 136.823441 205.328987 180.093724 174.772779 210.850950 263.131722
202.321082 150.385120 206.988655 181.334611 175.405039 211.067470 263.206843
203.312916 163.762204 208.636820 182.576150 176.037249 211.284257 263.283169
204.305358 176.957356 210.273744 183.818321 176.669406 211.501292 263.360689
205.298395 189.967135 211.899701 185.061103 177.301509 211.718557 263.439393
206.292016 202.783756 213.514972 186.304478 177.933556 211.936032 263.519271
207.286206 215.399366 215.119841 187.548427 178.565544 212.153699 263.600309
208.280951 227.811478 216.714583 188.792931 179.197471 212.371535 263.682495
209.276233 240.028114 218.299468 190.037968 179.829333 212.589518 263.765810
210.272038 252.071565 219.874755 191.283519 180.461125 212.807623 263.850237
211.268350 263.980246 221.440685 192.529564 181.092842 213.025826 263.935755
212.265153 275.808674 222.997485 193.776084 181.724480 213.244096 264.022344
213.262435 287.625901 224.545358 195.023060 182.356035 213.462368 264.109983
214.260184 299.512713 226.084484 196.270475 182.987505 213.680623 264.198651
215.258391 311.557706 227.615016 197.518314 183.618888 213.898933 264.288327
216.257048 323.852009 229.137077 198.766564 184.250185 214.117227 264.378990
217.256153 336.482178 230.650753 200.015214 184.881397 214.335466 264.470624
218.255707 349.520758 232.156093 201.264258 185.512532 214.553631 264.563209
219.255716 3.014560 233.653105 202.513693 186.143596 214.771703 264.656733
220.256194 16.972019 235.141747 203.763520 186.774604 214.989670 264.751183
221.257158 31.352941 236.621924 205.013745 187.405570 215.207520 264.846548
222.258630 46.065653 238.093478 206.264373 188.036508 215.425241 264.942819
223.260631 60.976005 239.556176 207.515410 188.667431 215.642819 265.039984
224.263177 75.928563 241.009696 208.766853 189.298343 215.860235 265.138026
225.266278 90.774165 242.453619 210.018696 189.929244 216.077464 265.236924
226.269939 105.394217 243.887414 211.270925 190.560128 216.294479 265.336656
227.274159 119.714013 245.310426 212.523526 191.190986 216.511252 265.437197
228.278933 133.703177 246.721860 213.776483 191.821808 216.727756 265.538527
229.284258 147.366693 248.120762 215.029780 192.452588 216.943965 265.640628
230.290125 160.731868 249.505999 216.283405 193.083320 217.159859 265.743485
231.296527 173.835638 250.876231 217.537344 193.713999 217.375416 265.847084
232.303453 186.714737 252.229879 218.791585 194.344622 217.590617 265.951413
233.310890 199.399642 253.565093 220.046115 194.975185 217.805442 266.056458
234.318823 211.912300 254.879712 221.300918 195.605683 218.019868 266.162204
235.327234 224.267099 256.171218 222.555980 196.236109 218.233872 266.268635
236.336102 236.474236 257.436689 223.811284 196.866456 218.447431 266.375733
237.345406 248.544424 258.672739 225.066811 197.496717 218.660517 266.483478
238.355123 260.493840 259.875456 226.322543 198.126883 218.873102 266.591847
239.365229 272.348375 261.040334 227.578462 198.756945 219.085159 266.700819
240.375703 284.146589 262.162194 228.834550 199.386894 219.296658 266.810369
241.386523 295.941094 263.235105 230.090790 200.016724 219.507572 266.920474
242.397669 307.798361 264.252297 231.347168 200.646429 219.717871 267.031113
243.409123 319.796952 265.206080 232.603668 201.276005 219.927531 267.142261
244.420870 332.024047 266.087772 233.860281 201.905449 220.136525 267.253900
245.432900 344.569814 266.887634 235.116999 202.534762 220.344830 267.366008
246.445204 357.518970 267.594856 236.373816 203.163949 220.552426 267.478570
247.457780 10.938997 268.197583 237.630732 203.793016 220.759292 267.591569
248.470631 24.865335 268.683027 238.887750 204.421974 220.965413 267.704992
249.483765 39.285914 269.037700 240.144876 205.050835 221.170774 267.818828
250.497194 54.130068 269.247799 241.402119 205.679613 221.375359 267.933065
251.510932 69.268634 269.299808 242.659485 206.308316 221.579150 268.047686
252.524990 84.529889 269.181350 243.916978 206.936948 221.782121 268.162673
253.539373 99.729109 268.882314 245.174596 207.565506 221.984244 268.277999
254.554086 114.701824 268.396265 246.432334 208.193981 222.185487 268.393641
255.569131 129.328669 267.722043 247.690188 208.822366 222.385819 268.509572
256.584509 143.545003 266.865397 248.948154 209.450650 222.585209 268.625772
257.600218 157.336408 265.840381 250.206229 210.078828 222.783634 268.742224
258.616256 170.725969 264.670170 251.464412 210.706894 222.981069 268.858914
259.632618 183.759478 263.386952 252.722700 211.334842 223.177492 268.975829
260.649294 196.492478 262.030636 253.981089 211.962668 223.372881 269.092955
261.666272 208.980773 260.646388 255.239573 212.590363 223.567209 269.210276
262.683536 221.274565 259.281288 256.498143 213.217918 223.760452 269.327775
263.701065 233.415813 257.980644 257.756789 213.845324 223.952581 269.445435
264.718838 245.438191 256.784660 259.015498 214.472567 224.143567 269.563234
265.736829 257.369025 255.725963 260.274258 215.099637 224.333379 269.681151
266.755013 269.232541 254.828325 261.533052 215.726520 224.521985 269.799164
267.773363 281.053741 254.106530 262.791865 216.353202 224.709352 269.917250
268.791851 292.862250 253.567167 264.050683 216.979672 224.895449 270.035385
269.810452 304.695543 253.209994 265.309489 217.605919 225.080243 270.153507
270.829140 316.601110 253.029528 266.568272 218.231933 225.263703 270.271543
271.847892 328.637221 253.016608 267.827018 218.857707 225.445801 270.389658
272.866689 340.871990 253.159769 269.085720 219.483237 225.626508 270.507744
273.885512 353.380349 253.446347 270.344369 220.108521 225.805800 270.625762
274.904348 6.238410 253.863314 271.602961 220.733560 225.983652 270.743697
275.923188 19.514698 254.397876 272.861496 221.358360 226.160043 270.861535
276.942026 33.258047 255.037855 274.119974 221.982928 226.334954 270.979264
277.960861 47.483165 255.771919 275.378400 222.607272 226.508365 271.096871
278.979696 62.156874 256.589704 276.636777 223.231402 226.680256 271.214341
279.998532 77.190307 257.481843 277.895109 223.855324 226.850602 271.331659
281.017374 92.442872 258.439953 279.153398 224.479038 227.019374 271.448800
282.036225 107.740589 259.456581 280.411643 225.102540 227.186538 271.565739
283.055088 122.904840 260.525143 281.669842 225.725822 227.352059 271.682451
284.073969 137.781908 261.639848 282.927997 226.348874 227.515903 271.798910
285.092876 152.263544 262.795624 284.186113 226.971691 227.678039 271.915098
286.111815 166.294054 263.988037 285.444198 227.594264 227.838441 272.030999
287.130790 179.865675 265.213224 286.702264 228.216589 227.997084 272.146602
288.149803 193.007318 266.467822 287.960317 228.838658 228.153943 272.261892
289.168847 205.771606 267.748910 289.218354 229.460461 228.308989 272.376855
290.187914 218.223327 269.053955 290.476360 230.081986 228.462196 272.491475
291.206989 230.430581 270.380766 291.734326 230.703219 228.613532 272.605734
292.226054 242.458754 271.727450 292.992248 231.324144 228.762964 272.719610
293.245089 254.366982 273.092378 294.250116 231.944744 228.910461 272.833083
294.264070 266.206611 274.474150 295.507922 232.565001 229.055986 272.946130
295.282973 278.021266 275.871572 296.765650 233.184897 229.199506 273.058726
296.301771 289.848149 277.283626 298.023288 233.804413 229.340985 273.170848
297.320438 301.720235 278.709454 299.280818 234.423533 229.480389 273.282472
298.338946 313.668948 280.148336 300.538228 235.042240 229.617684 273.393574
299.357271 325.726909 281.599676 301.795502 235.660521 229.752838 273.504132
300.375386 337.930231 283.062990 303.052626 236.278364 229.885822 273.614126
301.393272 350.319888 284.537890 304.309591 236.895760 230.016608 273.723537
302.410907 2.941609 286.024076 305.566386 237.512706 230.145170 273.832348
303.428277 15.843821 287.521327 306.823004 238.129198 230.271485 273.940544
304.445368 29.073221 289.029489 308.079440 238.745238 230.395532 274.048111
305.462169 42.667760 290.548473 309.335690 239.360828 230.517289 274.155036
306.478673 56.647379 292.078240 310.591750 239.975972 230.636736 274.261304
307.494873 71.003747 293.618803 311.847616 240.590673 230.753850 274.366901
308.510765 85.691527 295.170211 313.103283 241.204931 230.868603 274.471807
309.526346 100.624681 296.732554 314.358744 241.818743 230.980967 274.575998
310.541614 115.681034 298.305952 315.613995 242.432103 231.090906 274.679450
311.556575 130.716079 299.890556 316.869031 243.045002 231.198388 274.782138
312.571236 145.583317 301.486547 318.123854 243.657431 231.303382 274.884041
313.585612 160.155476 303.094131 319.378472 244.269384 231.405860 274.985142
314.599718 174.340618 304.713534 320.632893 244.880853 231.505799 275.085430
315.613567 188.089657 306.344996 321.887127 245.491830 231.603175 275.184892
316.627168 201.395359 307.988764 323.141182 246.102302 231.697967 275.283518
317.640525 214.285410 309.645088 324.395061 246.712255 231.790147 275.381292
318.653633 226.812819 311.314216 325.648761 247.321668 231.879690 275.478199
319.666484 239.046272 312.996391 326.902279 247.930520 231.966566 275.574221
320.679067 251.061864 314.691846 328.155606 248.538788 232.050746 275.669335
321.691367 262.936703 316.400798 329.408731 249.146445 232.132199 275.763522
322.703365 274.744284 318.123441 330.661643 249.753467 232.210894 275.856760
323.715043 286.551334 319.859940 331.914328 250.359827 232.286803 275.949025
324.726379 298.415827 321.610421 333.166771 250.965499 232.359895 276.040295
325.737351 310.385964 323.374960 334.418957 251.570456 232.430143 276.130549
326.747938 322.500040 325.153570 335.670871 252.174676 232.497520 276.219765
327.758117 334.787117 326.946187 336.922498 252.778136 232.562004 276.307925
328.767866 347.268429 328.752651 338.173825 253.380817 232.623573 276.395011
329.777166 359.959325 330.572683 339.424837 253.982703 232.682211 276.481007
330.786000 12.871362 332.405859 340.675524 254.583783 232.737902 276.565901
331.794350 26.014048 334.251592 341.925876 255.184046 232.790634 276.649680
332.802203 39.395611 336.109092 343.175881 255.783486 232.840398 276.732334
333.809545 53.022238 337.977326 344.425530 256.382098 232.887182 276.813849
334.816366 66.895451 339.854978 345.674811 256.979874 232.930975 276.894213
335.822654 81.007701 341.740400 346.923713 257.576810 232.971765 276.973411
336.828400 95.336863 343.631562 348.172222 258.172896 233.009535 277.051423
337.833597 109.840992 345.526004 349.420325 258.768122 233.044269 277.128228
338.838244 124.455276 347.420775 350.668012 259.362475 233.075948 277.203807
339.842344 139.093191 349.312389 351.915275 259.955944 233.104557 277.278139
340.845911 153.653110 351.196774 353.162116 260.548516 233.130082 277.351208
341.848961 168.029904 353.069225 354.408541 261.140180 233.152514 277.423005
342.851518 182.129063 354.924377 355.654560 261.730924 233.171848 277.493520
343.853602 195.879632 356.756191 356.900186 262.320731 233.188080 277.562745
344.855231 209.242634 358.557954 358.145427 262.909580 233.201205 277.630673
345.856415 222.213533 0.322323 359.390288 263.497444 233.211217 277.697292
346.857162 234.819374 2.041392 0.634771 264.084291 233.218107 277.762588
347.857470 247.112554 3.706789 1.878874 264.670087 233.221867 277.826545
348.857337 259.163340 5.309807 3.122590 265.254792 233.222490 277.889145
349.856756 271.052616 6.841558 4.365913 265.838369 233.219967 277.950371
350.855718 282.865558 8.293137 5.608833 266.420775 233.214293 278.010204
351.854212 294.686314 9.655801 6.851340 267.001971 233.205465 278.068627
352.852226 306.593458 10.921138 8.093423 267.581914 233.193480 278.125622
353.849745 318.655914 12.081227 9.335072 268.160563 233.178338 278.181173
354.846757 330.929248 13.128790 10.576274 268.737879 233.160045 278.235265
355.843246 343.452455 14.057319 11.817017 269.313823 233.138608 278.287885
356.839197 356.245723 14.861198 13.057292 269.888360 233.114039 278.339022
357.834596 9.309849 15.535813 14.297086 270.461457 233.086355 278.388667
358.829428 22.627952 16.077654 15.536391 271.033086 233.055576 278.436815
359.823680 36.169672 16.484435 16.775193 271.603221 233.021726 278.483461
0.817338 49.897257 16.755206 18.013482 272.171839 232.984829 278.528598
1.810386 63.772140 16.890479 19.251243 272.738915 232.944911 278.572219
2.802811 77.760150 16.892365 20.488458 273.304426 232.901996 278.614316
3.794599 91.833829 16.764694 21.725111 273.868349 232.856105 278.654876
4.785738 105.971145 16.513135 22.961181 274.430656 232.807262 278.693887
5.776221 120.151112 16.145260 24.196653 274.991321 232.755489 278.731335
6.766048 134.347785 15.670578 25.431515 275.550320 232.700810 278.767208
7.755224 148.524823 15.100475 26.665759 276.107626 232.643252 278.801496
8.743766 162.632853 14.448081 27.899386 276.663213 232.582849 278.834196
9.731694 176.611270 13.728029 29.132401 277.217054 232.519636 278.865305
10.719033 190.394724 12.956124 30.364814 277.769120 232.453652 278.894823
11.705808 203.922823 12.148938 31.596637 278.319373 232.384937 278.922750
12.692043 217.150299 11.323341 32.827879 278.867771 232.313532 278.949085
13.677756 230.054827 10.496014 34.058548 279.414264 232.239475 278.973823
14.662961 242.640783 9.682983 35.288647 279.958794 232.162806 278.996958
15.647667 254.938825 8.899194 36.518176 280.501300 232.083563 279.018482
16.631879 267.002394 8.158171 37.747135 281.041716 232.001786 279.038386
17.615599 278.902557 7.471764 38.975520 281.579973 231.917518 279.056661
18.598829 290.722360 6.849999 40.203327 282.116002 231.830804 279.073298
19.581567 302.551257 6.301031 41.430550 282.649729 231.741692 279.088290
20.563810 314.479658 5.831177 42.657184 283.181082 231.650231 279.101630
21.545556 326.593303 5.445024 43.883223 283.709988 231.556477 279.113313
22.526799 338.967139 5.145581 45.108661 284.236373 231.460488 279.123336
23.507535 351.658587 4.934473 46.333492 284.760165 231.362326 279.131698
24.487757 4.700735 4.812138 47.557710 285.281291 231.262059 279.138400
25.467458 18.096741 4.778033 48.781309 285.799685 231.159758 279.143447
26.446629 31.817473 4.830827 50.004281 286.315279 231.055499 279.146846
27.425260 45.804374 4.968578 51.226615 286.828012 230.949361 279.148602
28.403337 59.978307 5.188890 52.448297 287.337822 230.841420 279.148723
29.380844 74.252841 5.489050 53.669308 287.844648 230.731754 279.147212
30.357762 88.548250 5.866143 54.889625 288.348428 230.620438 279.144069
31.334077 102.802001 6.317145 56.109224 288.849101 230.507544 279.139295
32.309773 116.972940 6.839002 57.328080 289.346605 230.393145 279.132887
33.284846 131.038987 7.428690 58.546173 289.840881 230.277316 279.124848
34.259296 144.990286 8.083261 59.763487 290.331868 230.160132 279.115180
35.233132 158.820690 8.799873 60.980015 290.819504 230.041674 279.103894
36.206373 172.520395 9.575818 62.195754 291.303727 229.922026 279.090999
37.179041 186.071729 10.408532 63.410705 291.784469 229.801273 279.076509
38.151160 199.449113 11.295605 64.624874 292.261655 229.679500 279.060439
39.122758 212.622951 12.234786 65.838266 292.735205 229.556793 279.042801
40.093860 225.566145 13.223981 67.050886 293.205026 229.433236 279.023607
41.064486 238.261268 14.261258 68.262738 293.671017 229.308911 279.002867
42.034657 250.706478 15.344837 69.473824 294.133067 229.183898 278.980588
43.004387 262.919000 16.473094 70.684141 294.591061 229.058279 278.956778
43.973688 274.935902 17.644557 71.893690 295.044874 228.932133 278.931441
44.942573 286.812649 18.857897 73.102465 295.494379 228.805543 278.904585
45.911049 298.620158 20.111930 74.310464 295.939444 228.678591 278.876218
46.879125 310.440962 21.405608 75.517683 296.379935 228.551362 278.846348
47.846807 322.364723 22.738013 76.724118 296.815714 228.423942 278.814986
48.814102 334.482961 24.108354 77.929764 297.246641 228.296419 278.782145
49.781015 346.882580 25.515956 79.134618 297.672574 228.168884 278.747840
50.747549 359.637804 26.960257 80.338676 298.093371 228.041430 278.712089
51.713709 12.800579 28.440798 81.541934 298.508888 227.914152 278.674910
52.679495 26.390469 29.957217 82.744386 298.918986 227.787147 278.636328
53.644906 40.386522 31.509238 83.946025 299.323522 227.660515 278.596366
54.609934 54.724664 33.096661 85.146838 299.722361 227.534353 278.555049
55.574567 69.303799 34.719350 86.346806 300.115367 227.408756 278.512400
56.538788 84.001049 36.377219 87.545901 300.502404 227.283814 278.468437
57.502575 98.692342 38.070220 88.744091 300.883341 227.159611 278.423178
58.465909 113.271745 39.798331 89.941340 301.258045 227.036229 278.376639
59.428774 127.663571 41.561534 91.137614 301.626389 226.913748 278.328836
60.391165 141.825032 43.359798 92.332882 301.988245 226.792247 278.279791
61.353083 155.741077 45.193048 93.527121 302.343487 226.671807 278.229529
62.314540 169.415139 47.061136 94.720313 302.691985 226.552513 278.178080
63.275554 182.859423 48.963799 95.912447 303.033603 226.434446 278.125473
64.236146 196.087188 50.900620 97.103512 303.368197 226.317686 278.071741
65.196341 209.108258 52.870980 98.293500 303.695616 226.202312 278.016914
66.156164 221.927914 54.874013 99.482405 304.015694 226.088400 277.961023
67.115638 234.548634 56.908555 100.670217 304.328258 225.976019 277.904094
68.074785 246.973697 58.973100 101.856928 304.633121 225.865239 277.846155
69.033626 259.211477 61.065760 103.042528 304.930087 225.756123 277.787228
69.992179 271.279376 63.184233 104.227006 305.218955 225.648735 277.727338
70.950461 283.206667 65.325788 105.410351 305.499513 225.543136 277.666508
71.908490 295.035950 67.487258 106.592552 305.771547 225.439386 277.604763
72.866279 306.823216 69.665070 107.773597 306.034837 225.337544 277.542128
73.823845 318.636695 71.855277 108.953476 306.289164 225.237671 277.478630
74.781201 330.554568 74.053636 110.132178 306.534302 225.139826 277.414298
75.738362 342.661459 76.255740 111.309693 306.770030 225.044069 277.349163
76.695340 355.043381 78.456925 112.486012 306.996124 224.950460 277.283257
77.652150 7.780657 80.652663 113.661125 307.212362 224.859061 277.216617
78.608801 20.938494 82.838488 114.835022 307.418528 224.769932 277.149278
79.565303 34.555554 85.010139 116.007693 307.614408 224.683134 277.081281
80.521660 48.632235 87.163649 117.179122 307.799797 224.598727 277.012665
81.477870 63.122088 89.295401 118.349288 307.974500 224.516768 276.943470
82.433925 77.930834 91.402178 119.518164 308.138332 224.437308 276.873731
83.389804 92.926224 93.481172 120.685707 308.291121 224.360390 276.803482
84.345487 107.957934 95.529990 121.851871 308.432706 224.286054 276.732751
85.300949 122.881793 97.546639 123.016602 308.562946 224.214331 276.661569
86.256175 137.580461 99.529497 124.179848 308.681713 224.145256 276.589967
87.211154 151.974826 101.477283 125.341562 308.788890 224.078862 276.517981
88.165891 166.025107 103.389003 126.501699 308.884373 224.015185 276.445653
89.120394 179.724471 105.263912 127.660224 308.968060 223.954257 276.373026
90.074681 193.089240 107.101462 128.817102 309.039854 223.896114 276.300142
91.028769 206.149072 108.901257 129.972300 309.099658 223.840784 276.227045
91.982679 218.939071 110.663013 131.125786 309.147374 223.788294 276.153774
92.936432 231.494540 112.386525 132.277528 309.182909 223.738666 276.080369
93.890049 243.848355 114.071630 133.427493 309.206174 223.691919 276.006863
94.843549 256.030521 115.718185 134.575646 309.217083 223.648069 275.933292
95.796952 268.069326 117.326042 135.721955 309.215561 223.607128 275.859688
96.750276 279.993456 118.895027 136.866385 309.201544 223.569108 275.786082
97.703542 291.834497 120.424925 138.008903 309.174981 223.534019 275.712506
98.656767 303.629304 121.915466 139.149476 309.135841 223.501871 275.638993
99.609971 315.421884 123.366311 140.288071 309.084109 223.472673 275.565575
100.563173 327.264486 124.777039 141.424656 309.019796 223.446435 275.492286
101.516394 339.217704 126.147143 142.559202 308.942937 223.423166 275.419163
102.469652 351.349339 127.476016 143.691678 308.853594 223.402879 275.346241
103.422967 3.731711 128.762945 144.822053 308.751863 223.385584 275.273562
104.376359 16.437000 130.007105 145.950300 308.637870 223.371293 275.201163
105.329843 29.530234 131.207547 147.076386 308.511779 223.360019 275.129088
106.283436 43.059798 132.363196 148.200279 308.373793 223.351773 275.057377
107.237146 57.046154 133.472838 149.321944 308.224156 223.346564 274.986072
108.190975 71.470824 134.535118 150.441335 308.063159 223.344401 274.915212
109.144919 86.269160 135.548526 151.558399 307.891140 223.345284 274.844833
110.098960 101.331034 136.511401 152.673069 307.708485 223.349209 274.774966
111.053076 116.511966 137.421921 153.785269 307.515633 223.356165 274.705639
112.007244 131.653353 138.278114 154.894914 307.313068 223.366142 274.636881
112.961444 146.606280 139.077867 156.001917 307.101320 223.379129 274.568724
113.915668 161.251728 139.818931 157.106192 306.880956 223.395119 274.501205
114.869914 175.512039 140.498937 158.207654 306.652573 223.414106 274.434362
115.824187 189.352566 141.115410 159.306221 306.416785 223.436085 274.368237
116.778500 202.775837 141.665790 160.401810 306.174225 223.461048 274.302870
117.732864 215.811932 142.147458 161.494339 305.925533 223.488985 274.238295
118.687295 228.508286 142.557774 162.583722 305.671364 223.519884 274.174546
119.641807 240.920918 142.894129 163.669872 305.412382 223.553727 274.111653
120.596415 253.107892 143.154004 164.752701 305.149262 223.590497 274.049644
121.551136 265.125093 143.335049 165.832119 304.882690 223.630173 273.988544
122.505986 277.024011 143.435173 166.908034 304.613360 223.672735 273.928378
123.460981 288.851138 143.452655 167.980355 304.341977 223.718162 273.869169
124.416139 300.648575 143.386270 169.048989 304.069250 223.766431 273.810941
125.371481 312.455459 143.235431 170.113842 303.795898 223.817524 273.753718
126.327025 324.309860 143.000344 171.174821 303.522644 223.871421 273.697523
127.282793 336.250772 142.682175 172.231832 303.250214 223.928103 273.642382
128.238808 348.319843 142.283213 173.284779 302.979338 223.987553 273.588321
129.195094 0.562427 141.807032 174.333569 302.710746 224.049758 273.535368
130.151672 13.027572 141.258628 175.378104 302.445169 224.114703 273.483551
131.108565 25.766476 140.644524 176.418285 302.183335 224.182376 273.432900
132.065795 38.829026 139.972832 177.454009 301.925966 224.252764 273.383443
133.023378 52.258074 139.253239 178.485169 301.673782 224.325854 273.335209
133.981327 66.081509 138.496938 179.511649 301.427492 224.401632 273.288224
134.939647 80.302792 137.716465 180.533324 301.187797 224.480079 273.242512
135.898334 94.891732 136.925466 181.550054 300.955387 224.561174 273.198093
136.857376 109.778358 136.138395 182.561687 300.730935 224.644890 273.154982
137.816753 124.853320 135.370166 183.568051 300.515097 224.731199 273.113193
138.776445 139.977183 134.635770 184.568965 300.308507 224.820071 273.072741
139.736433 154.998170 133.949902 185.564233 300.111766 224.911480 273.033645
140.696705 169.774199 133.326592 186.553654 299.925439 225.005405 272.995927
141.657255 184.192877 132.778895 187.537016 299.750044 225.101825 272.959612
142.618085 198.183939 132.318624 188.514102 299.586045 225.200721 272.924725
143.579196 211.722076 131.956167 189.484684 299.433852 225.302072 272.891288
144.540593 224.821731 131.700367 190.448525 299.293820 225.405852 272.859317
145.502283 237.527407 131.558473 191.405381 299.166256 225.512033 272.828828
146.464271 249.902931 131.536156 192.354996 299.051419 225.620587 272.799832
147.426567 262.021896 131.637560 193.297110 298.949529 225.731483 272.772337
148.389180 273.960204 131.865386 194.231453 298.860766 225.844690 272.746352
149.352121 285.790790 132.220989 195.157746 298.785276 225.960179 272.721883
150.315403 297.580176 132.704484 196.075701 298.723173 226.077917 272.698936
151.279039 309.386506 133.314836 196.985023 298.674540 226.197878 272.677517
152.243046 321.258743 134.049949 197.885407 298.639436 226.320032 272.657635
153.207443 333.236868 134.906739 198.776541 298.617895 226.444355 272.639295
154.172252 345.352939 135.881200 199.658101 298.609929 226.570822 272.622507
155.137493 357.632886 136.968461 200.529757 298.615534 226.699411 272.607281
156.103192 10.098783 138.162848 201.391168 298.634689 226.830102 272.593628
157.069374 22.771208 139.457953 202.241979 298.667361 226.962877 272.581558
158.036060 35.671114 140.846720 203.081826 298.713503 227.097718 272.571085
159.003274 48.820580 142.321545 203.910325 298.773061 227.234607 272.562218
159.971032 62.241752 143.874406 204.727079 298.845971 227.373525 272.554967
160.939347 75.953482 145.497000 205.531665 298.932160 227.514449 272.549338
161.908224 89.965504 147.180906 206.323639 299.031548 227.657357 272.545335
162.877660 104.270626 148.917741 207.102529 299.144049 227.802219 272.542959
163.847646 118.836359 150.699322 207.867834 299.269570 227.949006 272.542206
164.818168 133.598560 152.517806 208.619019 299.408011 228.097687 272.543074
165.789209 148.460374 154.365815 209.355520 299.559266 228.248233 272.545564
166.760753 163.299229 156.236531 210.076736 299.723217 228.400618 272.549677
167.732787 177.982115 158.123754 210.782036 299.899736 228.554821 272.555421
168.705302 192.385704 160.021939 211.470756 300.088675 228.710821 272.562805
169.678291 206.415203 161.926195 212.142195 300.289866 228.868597 272.571836
170.651747 220.016344 163.832273 212.795622 300.503119 229.028126 272.582516
171.625665 233.178208 165.736526 213.430275 300.728228 229.189380 272.594845
172.600040 245.928299 167.635873 214.045359 300.964970 229.352332 272.608820
173.574870 258.323312 169.527743 214.640057 301.213112 229.516949 272.624433
174.550154 270.438859 171.410025 215.213522 301.472418 229.683202 272.641676
175.525893 282.360228 173.281012 215.764882 301.742644 229.851060 272.660541
176.502090 294.174919 175.139355 216.293244 302.023549 230.020492 272.681020
177.478752 305.966896 176.984009 216.797689 302.314889 230.191470 272.703103
178.455887 317.812166 178.814191 217.277277 302.616424 230.363967 272.726782
179.433505 329.775320 180.629324 217.731053 302.927915 230.537956 272.752050
180.411621 341.906905 182.429025 218.158042 303.249128 230.713414 272.778901
181.390253 354.241783 184.213075 218.557263 303.579834 230.890320 272.807330
182.369420 6.798825 185.981380 218.927725 303.919811 231.068653 272.837334
183.349145 19.582337 187.733946 219.268438 304.268843 231.248397 272.868911
184.329450 32.585365 189.470865 219.578411 304.626724 231.429534 272.902059
185.310359 45.794481 191.192291 219.856664 304.993255 231.612048 272.936776
186.291890 59.195091 192.898428 220.102226 305.368247 231.795921 272.973058
187.274060 72.775828 194.589515 220.314145 305.751516 231.981134 273.010899
188.256879 86.530589 196.265814 220.491493 306.142887 232.167664 273.050290
189.240349 100.457230 197.927602 220.633372 306.542192 232.355484 273.091220
190.224470 114.552701 199.575163 220.738926 306.949269 232.544569 273.133674
191.209233 128.805426 201.208783 220.807348 307.363963 232.734889 273.177639
192.194627 143.186824 202.828743 220.837897 307.786126 232.926418 273.223102
193.180642 157.644783 204.435320 220.829912 308.215617 233.119132 273.270053
194.167263 172.102268 206.028780 220.782826 308.652296 233.313009 273.318487
195.154480 186.463253 207.609372 220.696189 309.096025 233.508031 273.368399
196.142279 200.625675 209.177329 220.569687 309.546661 233.704180 273.419787
197.130646 214.498008 210.732854 220.403170 310.004054 233.901436 273.472645
198.119568 228.014312 212.276124 220.196676 310.468046 234.099775 273.526963
199.109027 241.143461 213.807279 219.950464 310.938471 234.299174 273.582730
200.099010 253.891080 215.326424 219.665036 311.415156 234.499602 273.639929
201.089503 266.295503 216.833624 219.341167 311.897927 234.701031 273.698543
202.080494 278.420398 218.328902 218.979926 312.386612 234.903431 273.758553
203.071975 290.346512 219.812232 218.582695 312.881038 235.106774 273.819941
204.063941 302.163970 221.283536 218.151180 313.381036 235.311032 273.882689
205.056389 313.965602 222.742676 217.687418 313.886443 235.516180 273.946780
206.049320 325.841104 224.189451 217.193785 314.397097 235.722192 274.012199
207.042736 337.871652 225.623584 216.672984 314.912844 235.929047 274.078929
208.036646 350.124640 227.044719 216.128038 315.433534 236.136722 274.146958
209.031058 2.648666 228.452406 215.562272 315.959020 236.345201 274.216275
210.025989 15.469360 229.846095 214.979281 316.489167 236.554465 274.286868
211.021454 28.587205 231.225120 214.382895 317.023842 236.764499 274.358728
212.017474 41.978613 232.588682 213.777135 317.562921 236.975290 274.431846
213.014067 55.600994 233.935834 213.166155 318.106285 237.186822 274.506213
214.011250 69.401300 235.265456 212.554187 318.653823 237.399076 274.581815
215.009034 83.326051 236.576235 211.945476 319.205429 237.612032 274.658637
216.007427 97.329965 237.866638 211.344217 319.761003 237.825667 274.736661
217.006430 111.380665 239.134881 210.754496 320.320451 238.039955 274.815866
218.006042 125.458267 240.378900 210.180237 320.883686 238.254868 274.896231
219.006256 139.550349 241.596314 209.625152 321.450628 238.470382 274.977739
220.007065 153.644165 242.784384 209.092707 322.021203 238.686474 275.060372
221.008461 167.718667 243.939960 208.586085 322.595344 238.903124 275.144119
222.010434 181.739037 245.059438 208.108172 323.172984 239.120314 275.228968
223.012973 195.655847 246.138688 207.661533 323.754058 239.338027 275.314911
224.016061 209.409646 247.173000 207.248416 324.338498 239.556245 275.401938
225.019682 222.939969 248.157008 206.870748 324.926228 239.774949 275.490035
226.023814 236.196140 249.084624 206.530145 325.517168 239.994115 275.579188
227.028432 249.146734 249.948971 206.227920 326.111230 240.213717 275.669376
228.033515 261.785369 250.742320 205.965104 326.708321 240.433727 275.760578
229.039038 274.132151 251.456046 205.742463 327.308346 240.654116 275.852771
230.044981 286.231505 252.080610 205.560512 327.911209 240.874855 275.945931
231.051326 298.147813 252.605575 205.419539 328.516816 241.095917 276.040037
232.058058 309.960127 253.019694 205.319625 329.125072 241.317275 276.135066
233.065167 321.756745 253.311085 205.260662 329.735888 241.538906 276.230999
234.072644 333.629816 253.467535 205.242380 330.349175 241.760785 276.327815
235.080482 345.669749 253.476981 205.264359 330.964847 241.982893 276.425497
236.088682 357.959042 253.328191 205.326058 331.582823 242.205209 276.524030
237.097244 10.565291 253.011699 205.426829 332.203023 242.427716 276.623398
238.106175 23.533655 252.520998 205.565937 332.825372 242.650399 276.723589
239.115484 36.879885 251.853942 205.742576 333.449797 242.873243 276.824589
240.125183 50.585879 251.014265 205.955877 334.076232 243.096234 276.926386
241.135286 64.600092 250.013014 206.204920 334.704609 243.319358 277.028966
242.145803 78.844247 248.869608 206.488743 335.334867 243.542600 277.132311
243.156743 93.225669 247.612183 206.806343 335.966946 243.765928 277.236401
244.168109 107.652044 246.276936 207.156688 336.600792 243.989172 277.341211
245.179905 122.044206 244.906324 207.538722 337.236355 244.212539 277.446718
246.192127 136.343469 243.546228 207.951375 337.873595 244.435972 277.552898
247.204775 150.512465 242.242487 208.393577 338.512476 244.659380 277.659733
248.217846 164.530777 241.037397 208.864260 339.152971 244.882746 277.767207
249.231334 178.387947 239.966783 209.362370 339.795055 245.106055 277.875308
250.245233 192.076500 239.058084 209.886871 340.438706 245.329290 277.984023
251.259529 205.586974 238.329618 210.436748 341.083897 245.552434 278.093341
252.274208 218.905989 237.790911 211.011015 341.730601 245.775469 278.203247
253.289247 232.017453 237.443795 211.608713 342.378782 245.998370 278.313724
254.304624 244.906175 237.283937 212.228913 343.028400 246.221114 278.424753
255.320309 257.562639 237.302475 212.870723 343.679412 246.443671 278.536310
256.336275 269.987598 237.487551 213.533283 344.331767 246.666013 278.648372
257.352492 282.195469 237.825606 214.215772 344.985415 246.888109 278.760914
258.368933 294.216052 238.302397 214.917404 345.640303 247.109931 278.873910
259.385574 306.094593 238.903743 215.637428 346.296377 247.331450 278.987338
260.402394 317.890511 239.616032 216.375129 346.953587 247.552639 279.101173
261.419372 329.675146 240.426538 217.129826 347.611881 247.773474 279.215397
262.436495 341.528743 241.323591 217.900870 348.271211 247.993932 279.329988
263.453749 353.536633 242.296649 218.687641 348.931529 248.213990 279.444928
264.471126 5.784338 243.336294 219.489552 349.592789 248.433629 279.560202
265.488618 18.351259 244.434187 220.306043 350.254947 248.652830 279.675793
266.506224 31.302701 245.582997 221.136582 350.917960 248.871576 279.791687
267.523943 44.680561 246.776315 221.980665 351.581788 249.089850 279.907871
268.541780 58.493941 248.008558 222.837810 352.246390 249.307637 280.024329
269.559740 72.712161 249.274884 223.707556 352.911726 249.524915 280.141046
270.577826 87.263272 250.571102 224.589456 353.577756 249.741664 280.258000
271.596043 102.040486 251.893592 225.483076 354.244443 249.957855 280.375169
272.614394 116.916381 253.239238 226.387992 354.911750 250.173461 280.492525
273.632882 131.761524 254.605363 227.303787 355.579652 250.388451 280.610043
274.651510 146.462157 255.989672 228.230054 356.248127 250.602799 280.727703
275.670283 160.932244 257.390210 229.166400 356.917166 250.816482 280.845486
276.689206 175.117900 258.805313 230.112441 357.586765 251.029482 280.963380
277.708278 188.995076 260.233570 231.067805 358.256922 251.241779 281.081374
278.727495 202.563086 261.673788 232.032131 358.927634 251.453356 281.199458
279.746848 215.836732 263.124965 233.005071 359.598896 251.664189 281.317625
280.766320 228.839125 264.586261 233.986286 0.270696 251.874256 281.435871
281.785892 241.596335 266.056982 234.975449 0.943020 252.083529 281.553888
282.805539 254.134274 267.536557 235.972247 1.615849 252.291978 281.672139
283.825232 266.477658 269.024528 236.976379 2.289158 252.499572 281.790406
284.844944 278.650618 270.520532 237.987558 2.962923 252.706280 281.908617
285.864645 290.678401 272.024295 239.005510 3.637114 252.912069 282.026758
286.884306 302.589569 273.535616 240.029977 4.311703 253.116907 282.144810
287.903901 314.418205 275.054367 241.060715 4.986660 253.320766 282.262750
288.923405 326.205714 276.580475 242.097492 5.661956 253.523616 282.380557
289.942795 338.001957 278.113925 243.140093 6.337563 253.725431 282.498210
290.962054 349.865500 279.654747 244.188313 7.013453 253.926186 282.615691
291.981164 1.862837 281.203013 245.241959 7.689601 254.125858 282.732984
293.000111 14.066319 282.758832 246.300853 8.365979 254.324425 282.850071
294.018884 26.550513 284.322345 247.364822 9.042563 254.521867 282.966938
295.037474 39.386596 285.893720 248.433709 9.719328 254.718162 283.083570
296.055875 52.634511 287.473150 249.507363 10.396249 254.913291 283.199952
297.074082 66.333036 289.060847 250.585643 11.073301 255.107233 283.316069
298.092092 80.488787 290.657037 251.668413 11.750456 255.299965 283.431902
299.109903 95.066538 292.261959 252.755542 12.427685 255.491460 283.547430
300.127515 109.984412 293.875857 253.846901 13.104960 255.681687 283.662628
301.144928 125.117640 295.498983 254.942365 13.782256 255.870614 283.777468
302.162149 140.312569 297.131593 256.041808 14.459554 256.058211 283.891927
303.179188 155.408698 298.773945 257.145109 15.136847 256.244448 284.005986
304.196059 170.262705 300.426294 258.252150 15.814135 256.429305 284.119628
305.212776 184.767304 302.088885 259.362813 16.491428 256.612762 284.232845
306.229346 198.860273 303.761943 260.476980 17.168734 256.794797 284.345625
307.245774 212.523305 305.445665 261.594529 17.846061 256.975388 284.457956
308.262054 225.773765 307.140213 262.715338 18.523414 257.154509 284.569822
309.278174 238.653476 308.845702 263.839287 19.200790 257.332130 284.681203
310.294117 251.217789 310.562194 264.966252 19.878184 257.508219 284.792080
311.309863 263.526772 312.289682 266.096118 20.555587 257.682743 284.902427
312.325388 275.639054 314.028083 267.228768 21.232988 257.855666 285.012221
313.340668 287.608216 315.777224 268.364094 21.910372 258.026953 285.121437
314.355676 299.481324 317.536819 269.501990 22.587725 258.196571 285.230052
315.370390 311.299143 319.306449 270.642356 23.265032 258.364487 285.338042
316.384783 323.097619 321.085537 271.785100 23.942278 258.530668 285.445385
317.398835 334.910187 322.873314 272.930134 24.619447 258.695085 285.552063
318.412524 346.770497 324.668790 274.077377 25.296524 258.857709 285.658055
319.425832 358.715100 326.470710 275.226754 25.973496 259.018515 285.763345
320.438741 10.785642 328.277511 276.378196 26.650347 259.177476 285.867917
321.451237 23.030117 330.087273 277.531638 27.327065 259.334571 285.971757
322.463306 35.502706 331.897660 278.687023 28.003634 259.489775 286.074850
323.474937 48.261767 333.705862 279.844294 28.680040 259.643065 286.177182
324.486119 61.365471 335.508532 281.003401 29.356267 259.794420 286.278739
325.496844 74.864685 337.301721 282.164297 30.032297 259.943812 286.379503
326.507102 88.793022 339.080815 283.326935 30.708109 260.091217 286.479457
327.516886 103.154799 340.840478 284.491273 31.383682 260.236605 286.578579
328.526192 117.913115 342.574609 285.657267 32.058993 260.379941 286.676844
329.535020 132.982084 344.276313 286.824880 32.734022 260.521195 286.774228
330.543379 148.228262 345.937901 287.994074 33.408758 260.660334 286.870710
331.551284 163.484738 347.550909 289.164821 34.083198 260.797333 286.966274
332.558758 178.576456 349.106158 290.337090 34.757349 260.932171 287.060910
333.565825 193.349408 350.593846 291.510854 35.431225 261.064827 287.154610
334.572503 207.693791 352.003678 292.686077 36.104841 261.195281 287.247366
335.578805 221.554444 353.325044 293.862718 36.778210 261.323506 287.339164
336.584734 234.928256 354.547231 295.040731 37.451340 261.449474 287.429990
337.590284 247.853049 355.659665 296.220064 38.124233 261.573153 287.519822
338.595447 260.393513 356.652183 297.400663 38.796890 261.694506 287.608641
339.600208 272.628180 357.515315 298.582475 39.469307 261.813500 287.696423
340.604551 284.639201 358.240573 299.765447 40.141479 261.930100 287.783146
341.608461 296.505189 358.820748 300.949527 40.813402 262.044270 287.868788
342.611920 308.296661 359.250203 302.134667 41.485069 262.155978 287.953328
343.614909 320.073547 359.525164 303.320820 42.156475 262.265194 288.036746
344.617411 331.884349 359.644005 304.507943 42.827611 262.371886 288.119024
345.619411 343.766718 359.607516 305.695996 43.498474 262.476029 288.200145
346.620892 355.749312 359.419139 306.884941 44.169057 262.577596 288.280095
347.621840 7.854719 359.085152 308.074745 44.839355 262.676565 288.358861
348.622239 20.103108 358.614771 309.265376 45.509360 262.772914 288.436429
349.622078 32.516012 358.020145 310.456808 46.179068 262.866622 288.512789
350.621344 45.119543 357.316208 311.649013 46.848470 262.957670 288.587929
351.620023 57.946179 356.520374 312.841968 47.517556 263.046037 288.661837
352.618105 71.034358 355.652075 314.035650 48.186316 263.131703 288.734501
353.615576 84.425160 354.732151 315.230039 48.854734 263.214646 288.805904
354.612426 98.155604 353.782140 316.425112 49.522796 263.294842 288.876030
355.608645 112.248561 352.823517 317.620852 50.190482 263.372266 288.944861
356.604227 126.700248 351.876950 318.817241 50.857777 263.446891 289.012376
357.599174 141.467973 350.961639 320.014267 51.524665 263.518692 289.078556
358.593494 156.462671 350.094777 321.211924 52.191140 263.587649 289.143388
359.587208 171.551600 349.291178 322.410212 52.857203 263.653745 289.206863
0.580344 186.574198 348.563071 323.609135 53.522866 263.716966 289.268975
1.572931 201.368419 347.920053 324.808696 54.188143 263.777301 289.329721
2.564997 215.799013 347.369181 326.008894 54.853050 263.834737 289.389096
3.556562 229.777901 346.915171 327.209718 55.517602 263.889254 289.447090
4.547637 243.271325 346.560671 328.411152 56.181807 263.940832 289.503691
5.538228 256.294942 346.306564 329.613173 56.845670 263.989445 289.558881
6.528334 268.901942 346.152290 330.815755 57.509195 264.035067 289.612642
7.517951 281.169442 346.096145 332.018870 58.172382 264.077675 289.664956
8.507072 293.186374 346.135561 333.222491 58.835232 264.117245 289.715807
9.495691 305.044082 346.267340 334.426590 59.497745 264.153757 289.765177
10.483799 316.829487 346.487866 335.631142 60.159921 264.187191 289.813052
11.471388 328.620266 346.793264 336.836122 60.821759 264.217533 289.859420
12.458450 340.481544 347.179541 338.041508 61.483261 264.244770 289.904269
13.444976 352.463857 347.642687 339.247278 62.144427 264.268890 289.947590
14.430957 4.602455 348.178752 340.453412 62.805258 264.289887 289.989375
15.416385 16.918187 348.783910 341.659893 63.465754 264.307757 290.029619
16.401249 29.420119 349.454495 342.866702 64.125915 264.322497 290.068317
17.385541 42.109758 350.187029 344.073825 64.785739 264.334106 290.105463
18.369249 54.986221 350.978240 345.281246 65.445222 264.342585 290.141054
19.352360 68.051256 351.825070 346.488948 66.104358 264.347934 290.175084
20.334861 81.312766 352.724677 347.696917 66.763136 264.350154 290.207543
21.316738 94.785578 353.674433 348.905138 67.421546 264.349242 290.238425
22.297978 108.488625 354.671923 350.113595 68.079571 264.345199 290.267717
23.278571 122.438329 355.714935 351.322277 68.737198 264.338023 290.295408
24.258513 136.638836 356.801455 352.531175 69.394415 264.327716 290.321490
25.237805 151.070948 357.929659 353.740288 70.051212 264.314282 290.345955
26.216461 165.682959 359.097906 354.949620 70.707588 264.297730 290.368801
27.194501 180.387545 0.304724 356.159181 71.363548 264.278074 290.390029
28.171954 195.068150 1.548802 357.368988 72.019105 264.255332 290.409644
29.148852 209.595146 2.828972 358.579054 72.674272 264.229520 290.427651
30.125226 223.847559 4.144200 359.789391 73.329065 264.200653 290.444054
31.101100 237.733201 5.493572 1.000005 73.983496 264.168744 290.458849
32.076493 251.201073 6.876289 2.210892 74.637573 264.133802 290.472033
33.051418 264.243933 8.291658 3.422046 75.291304 264.095834 290.483596
34.025884 276.892971 9.739089 4.633457 75.944692 264.054850 290.493531
34.999895 289.208374 11.218090 5.845111 76.597741 264.010861 290.501828
35.973457 301.269094 12.728263 7.056997 77.250455 263.963882 290.508483
36.946570 313.163731 14.269296 8.269102 77.902839 263.913930 290.513491
37.919238 324.983087 15.840957 9.481416 78.554896 263.861030 290.516850
38.891462 336.814216 17.443088 10.693927 79.206631 263.805205 290.518560
39.863242 348.735524 19.075598 11.906625 79.858051 263.746487 290.518622
40.834578 0.812602 20.738452 13.119501 80.509159 263.684909 290.517040
41.805470 13.094805 22.431663 14.332546 81.159962 263.620509 290.513821
42.775915 25.612946 24.155281 15.545752 81.810465 263.553327 290.508971
43.745910 38.378733 25.909379 16.759111 82.460671 263.483406 290.502499
44.715448 51.386562 27.694035 17.972613 83.110582 263.410794 290.494413
45.684519 64.617787 29.509320 19.186248 83.760196 263.335537 290.484721
46.653111 78.046820 31.355271 20.400002 84.409507 263.257682 290.473430
47.621209 91.647614 33.231870 21.613863 85.058507 263.177276 290.460543
48.588797 105.398658 35.139017 22.827816 85.707182 263.094365 290.446064
49.555859 119.284929 37.076501 24.041850 86.355520 263.008999 290.429995
50.522387 133.296042 39.043965 25.255956 87.003509 262.921227 290.412340
51.488375 147.420995 41.040867 26.470131 87.651140 262.831102 290.393108
52.453830 161.640957 43.066442 27.684379 88.298411 262.738684 290.372309
53.418765 175.922379 45.119656 28.898712 88.945323 262.644036 290.349960
54.383201 190.213086 47.199160 30.113144 89.591886 262.547224 290.326078
55.347167 204.443480 49.303246 31.327696 90.238111 262.448315 290.300684
56.310692 218.533559 51.429811 32.542385 90.884012 262.347377 290.273797
57.273804 232.404229 53.576326 33.757229 91.529599 262.244474 290.245432
58.236528 245.989700 55.739827 34.972239 92.174884 262.139670 290.215601
59.198888 259.247424 57.916918 36.187422 92.819873 262.033023 290.184314
60.160900 272.163333 60.103835 37.402780 93.464574 261.924593 290.151579
61.122581 284.752118 62.296454 38.618315 94.108990 261.814442 290.117402
62.083942 297.053778 64.490297 39.834026 94.753129 261.702634 290.081793
63.044998 309.128186 66.680839 41.049913 95.396995 261.589236 290.044764
64.005758 321.049117 68.863430 42.265976 96.040597 261.474320 290.006327
64.966235 332.898526 71.033465 43.482215 96.683941 261.357962 289.966500
65.926437 344.761307 73.186489 44.698629 97.327038 261.240239 289.925301
66.886375 356.720374 75.318296 45.915221 97.969894 261.121233 289.882750
67.846055 8.851806 77.425004 47.131991 98.612519 261.001030 289.838869
68.805485 21.219904 79.503111 48.348940 99.254922 260.879716 289.793682
69.764670 33.872304 81.549529 49.566067 99.897111 260.757381 289.747216
70.723611 46.835745 83.561592 50.783371 100.539091 260.634118 289.699496
71.682305 60.113427 85.537043 52.000849 101.180867 260.510017 289.650549
72.640746 73.685037 87.474009 53.218493 101.822438 260.385171 289.600398
73.598920 87.510060 89.370959 54.436293 102.463799 260.259669 289.549068
74.556810 101.534064 91.226663 55.654235 103.104940 260.133599 289.496578
75.514398 115.696553 93.040142 56.872305 103.745849 260.007047 289.442949
76.471667 129.938323 94.810624 58.090491 104.386512 259.880100 289.388201
77.428606 144.206503 96.537498 59.308787 105.026920 259.752847 289.332359
78.385211 158.456366 98.220276 60.527193 105.667069 259.625379 289.275450
79.341489 172.650247 99.858550 61.745716 106.306961 259.497792 289.217507
80.297454 186.754755 101.451959 62.964370 106.946600 259.370181 289.158567
81.253126 200.737865 103.000155 64.183171 107.585997 259.242643 289.098665
82.208529 214.567216 104.502776 65.402138 108.225162 259.115272 289.037839
83.163687 228.210386 105.959422 66.621289 108.864106 258.988157 288.976120
84.118625 241.637126 107.369633 67.840638 109.502838 258.861385 288.913540
85.073366 254.822894 108.732876 69.060197 110.141365 258.735037 288.850126
86.027930 267.752705 110.048528 70.279977 110.779693 258.609192 288.785902
86.982338 280.424318 111.315867 71.499984 111.417828 258.483929 288.720893
87.936609 292.850171 112.534067 72.720225 112.055775 258.359324 288.655123
88.890760 305.057885 113.702186 73.940706 112.693542 258.235456 288.588620
89.844811 317.089493 114.819164 75.161435 113.331136 258.112406 288.521411
90.798779 328.999735 115.883822 76.382417 113.968566 257.990256 288.453527
91.752682 340.853716 116.894853 77.603660 114.605843 257.869088 288.385002
92.706536 352.724110 117.850831 78.825172 115.242978 257.748987 288.315870
93.660358 4.687904 118.750206 80.046959 115.879981 257.630037 288.246168
94.614162 16.822564 119.591316 81.269028 116.516864 257.512325 288.175934
95.567961 29.201386 120.372391 82.491385 117.153637 257.395934 288.105207
96.521765 41.887926 121.091567 83.714034 117.790309 257.280951 288.034028
97.475581 54.929588 121.746902 84.936978 118.426890 257.167458 287.962435
98.429412 68.350976 122.336395 86.160215 119.063383 257.055537 287.890468
99.383251 82.148173 122.858018 87.383738 119.699788 256.945266 287.818163
100.337088 96.285615 123.309747 88.607537 120.336100 256.836717 287.745555
101.290905 110.697213 123.689608 89.831595 120.972310 256.729960 287.672675
102.244680 125.292613 123.995741 91.055896 121.608404 256.625060 287.599554
103.198395 139.967949 124.226461 92.280424 122.244370 256.522083 287.526226
104.152037 154.618853 124.380353 93.505170 122.880203 256.421094 287.452727
105.105602 169.152594 124.456354 94.730132 123.515899 256.322161 287.379099
106.059096 183.496593 124.453865 95.955316 124.151464 256.225353 287.305387
107.012528 197.601960 124.372853 97.180731 124.786904 256.130735 287.231637
107.965916 211.442406 124.213971 98.406389 125.422229 256.038371 287.157895
108.919277 225.010047 123.978677 99.632300 126.057448 255.948316 287.084201
109.872628 238.309983 123.669345 100.858475 126.692567 255.860623 287.010594
110.825989 251.355221 123.289380 102.084921 127.327592 255.775338 286.937107
111.779378 264.162912 122.843301 103.311644 127.962528 255.692503 286.863774
112.732813 276.752255 122.336807 104.538651 128.597380 255.612156 286.790623
113.686313 289.143983 121.776804 105.765945 129.232153 255.534335 286.717686
114.639898 301.361061 121.171392 106.993533 129.866853 255.459077 286.644992
115.593587 313.430111 120.529791 108.221420 130.501488 255.386417 286.572574
116.547403 325.383095 119.862232 109.449614 131.136067 255.316394 286.500464
117.501367 337.258827 119.179779 110.678122 131.770599 255.249044 286.428699
118.455500 349.104005 118.494118 111.906950 132.405098 255.184405 286.357314
119.409823 0.973551 117.817308 113.136109 133.039574 255.122515 286.286348
120.364357 12.930092 117.161507 114.365604 133.674041 255.063412 286.215839
121.319121 25.042406 116.538706 115.595444 134.308511 255.007131 286.145826
122.274132 37.382618 115.960462 116.825633 134.942995 254.953708 286.076349
123.229404 50.021833 115.437668 118.056175 135.577504 254.903178 286.007446
124.184948 63.023919 114.980360 119.287072 136.212045 254.855570 285.939155
125.140770 76.437324 114.597571 120.518321 136.846623 254.810915 285.871513
126.096866 90.285348 114.297242 121.749912 137.481238 254.769236 285.804552
127.053228 104.556315 114.086171 122.981833 138.115886 254.730552 285.738302
128.009840 119.196295 113.970023 124.214064 138.750555 254.694879 285.672790
128.966679 134.107997 113.953368 125.446584 139.385235 254.662229 285.608044
129.923728 149.158817 114.039752 126.679372 140.019915 254.632617 285.544093
130.880972 164.198291 114.231785 127.912416 140.654591 254.606056 285.480970
131.838403 179.080999 114.531233 129.145707 141.289263 254.582566 285.418715
132.796023 193.687977 114.939100 130.379244 141.923937 254.562163 285.357367
133.753836 207.940244 115.455713 131.613028 142.558619 254.544861 285.296964
134.711852 221.801913 116.080780 132.847058 143.193317 254.530670 285.237543
135.670079 235.274600 116.813449 134.081336 143.828035 254.519593 285.179132
136.628528 248.387124 117.652338 135.315860 144.462776 254.511629 285.121758
137.587210 261.184364 118.595561 136.550627 145.097545 254.506773 285.065443
138.546136 273.717750 119.640729 137.785638 145.732343 254.505016 285.010209
139.505322 286.038413 120.784948 139.020890 146.367174 254.506352 284.956074
140.464782 298.193126 122.024803 140.256383 147.002042 254.510770 284.903060
141.424535 310.222691 123.356342 141.492115 147.636954 254.518263 284.851185
142.384599 322.162277 124.775064 142.728088 148.271918 254.528822 284.800471
143.344996 334.043206 126.275919 143.964303 148.906944 254.542443 284.750942
144.305748 345.895637 127.853327 145.200764 149.542042 254.559120 284.702621
145.266878 357.751616 129.501217 146.437479 150.177226 254.578847 284.655532
146.228409 9.647987 131.213094 147.674453 150.812508 254.601622 284.609700
147.190362 21.628661 132.982136 148.911693 151.447901 254.627441 284.565152
148.152759 33.745861 134.801305 150.149205 152.083418 254.656299 284.521912
149.115618 46.059928 136.663485 151.386994 152.719070 254.688192 284.480004
150.078955 58.637305 138.561612 152.625059 153.354867 254.723113 284.439453
151.042782 71.546200 140.488816 153.863402 153.990815 254.761055 284.400278
152.007106 84.849411 142.438536 155.102018 154.626920 254.802007 284.362499
152.971928 98.593986 144.404628 156.340896 155.263179 254.845955 284.326131
153.937240 112.798144 146.381435 157.580024 155.899589 254.892882 284.291189
154.903029 127.437492 148.363845 158.819381 156.536140 254.942768 284.257682
155.869277 142.434857 150.347313 160.058947 157.172822 254.995594 284.225622
156.835966 157.659700 152.327869 161.298703 157.809626 255.051343 284.195024
157.803082 172.941794 154.302102 162.538633 158.446546 255.110000 284.165906
158.770615 188.098297 156.267133 163.778728 159.083580 255.171555 284.138292
159.738559 202.965995 158.220568 165.018978 159.720734 255.235996 284.112206
160.706910 217.427125 160.160452 166.259376 160.358021 255.303308 284.087666
161.675666 231.420902 162.085218 167.499915 160.995453 255.373472 284.064688
162.644826 244.940447 163.993620 168.740583 161.633028 255.446462 284.043282
163.614390 258.020437 165.884715 169.981370 162.270744 255.522249 284.023451
164.584360 270.721834 167.757815 171.222266 162.908598 255.600802 284.005199
165.554740 283.118034 169.612440 172.463263 163.546588 255.682092 283.988529
166.525540 295.284313 171.448286 173.704353 164.184717 255.766088 283.973442
167.496769 307.290757 173.265192 174.945532 164.822989 255.852762 283.959942
168.468442 319.198187 175.063119 176.186800 165.461410 255.942087 283.948031
169.440572 331.056502 176.842123 177.428154 166.099989 256.034038 283.937715
170.413180 342.904972 178.602334 178.669599 166.738734 256.128590 283.929000
171.386283 354.774135 180.343942 179.911138 167.377659 256.225723 283.921893
172.359905 6.688932 182.067180 181.152777 168.016774 256.325416 283.916401
173.334065 18.672636 183.772312 182.394521 168.656093 256.427650 283.912531
174.308785 30.750993 185.459619 183.636379 169.295630 256.532404 283.910293
175.284085 42.955898 187.129394 184.878355 169.935395 256.639661 283.909692
176.259983 55.327926 188.781929 186.120455 170.575401 256.749400 283.910736
177.236494 67.917049 190.417512 187.362683 171.215654 256.861601 283.913427
178.213628 80.780903 192.036416 188.605038 171.856160 256.976240 283.917769
179.191393 93.979976 193.638895 189.847518 172.496921 257.093292 283.923760
180.169788 107.569130 195.225180 191.090116 173.137937 257.212731 283.931399
181.148809 121.585298 196.795473 192.332824 173.779202 257.334528 283.940680
182.128446 136.032349 198.349942 193.575629 174.420708 257.458654 283.951599
183.108685 150.866323 199.888720 194.818518 175.062450 257.585081 283.964151
184.089513 165.986889 201.411904 196.061479 175.704421 257.713785 283.978337
185.070916 181.241832 202.919548 197.304504 176.346622 257.844745 283.994161
186.052882 196.447913 204.411661 198.547583 176.989054 257.977944 284.011631
187.035398 211.423568 205.888197 199.790711 177.631722 258.113362 284.030754
188.018452 226.021752 207.349049 201.033876 178.274625 258.250977 284.051531
189.002029 240.151086 208.794044 202.277065 178.917764 258.390760 284.073958
189.986116 253.780490 210.222935 203.520262 179.561133 258.532677 284.098028
190.970700 266.930541 211.635397 204.763452 180.204728 258.676692 284.123726
191.955774 279.658430 213.031023 206.006621 180.848546 258.822770 284.151040
192.941333 292.042448 214.409313 207.249758 181.492586 258.970876 284.179957
193.927377 304.169145 215.769664 208.492856 182.136849 259.120977 284.210466
194.913911 316.123945 217.111360 209.735910 182.781339 259.273042 284.242555
195.900940 327.984871 218.433554 210.978918 183.426062 259.427043 284.276216
196.888475 339.818694 219.735260 212.221882 184.071025 259.582953 284.311440
197.876527 351.679016 221.015327 213.464803 184.716238 259.740747 284.348221
198.865113 3.606016 222.272426 214.707688 185.361713 259.900402 284.386554
199.854247 15.627815 223.505023 215.950544 186.007460 260.061896 284.426433
200.843947 27.763330 224.711358 217.193378 186.653494 260.225209 284.467853
201.834231 40.026365 225.889411 218.436200 187.299826 260.390319 284.510810
202.825115 52.430336 227.036875 219.679017 187.946467 260.557205 284.555297
203.816614 64.992794 228.151115 220.921838 188.593426 260.725846 284.601307
204.808741 77.738752 229.229133 222.164668 189.240710 260.896218 284.648829
205.801502 90.701842 230.267520 223.407509 189.888322 261.068295 284.697853
206.794902 103.922493 231.262414 224.650364 190.536262 261.242050 284.748364
207.788942 117.442550 232.209445 225.893230 191.184527 261.417454 284.800347
208.783617 131.296133 233.103688 227.136105 191.833114 261.594480 284.853788
209.778920 145.497355 233.939608 228.378985 192.482016 261.773099 284.908671
210.774842 160.026947 234.711013 229.621867 193.131231 261.953287 284.964984
211.771374 174.821795 235.411011 230.864750 193.780756 262.135023 285.022721
212.768505 189.772770 236.031980 232.107632 194.430592 262.318287 285.081876
213.766220 204.735079 236.565558 233.350511 195.080741 262.503063 285.142446
214.764504 219.550666 237.002674 234.593383 195.731204 262.689332 285.204426
215.763336 234.075999 237.333631 235.836236 196.381977 262.877069 285.267808
216.762690 248.205533 237.548264 237.079055 197.033055 263.066246 285.332574
217.762541 261.883793 237.636209 238.321820 197.684429 263.256828 285.398705
218.762867 275.105095 237.587306 239.564511 198.336091 263.448780 285.466178
219.763646 287.904694 237.392173 240.807111 198.988035 263.642068 285.534971
220.764866 300.346471 237.042963 242.049605 199.640257 263.836658 285.605063
221.766517 312.510912 236.534341 243.291984 200.292757 264.032522 285.676434
222.768594 324.485178 235.864631 244.534241 200.945539 264.229630 285.749069
223.771096 336.355571 235.037085 245.776370 201.598607 264.427958 285.822949
224.774026 348.202031 234.061121 247.018371 202.251969 264.627482 285.898063
225.777386 0.094182 232.953331 248.260242 202.905634 264.828181 285.974395
226.781186 12.088628 231.737988 249.501988 203.559611 265.030033 286.051935
227.785434 24.227467 230.446799 250.743611 204.213913 265.233019 286.130670
228.790141 36.538216 229.117717 251.985116 204.868550 265.437120 286.210590
229.795319 49.035325 227.792823 253.226510 205.523535 265.642317 286.291681
230.800980 61.723293 226.515486 254.467797 206.178876 265.848590 286.373930
231.807132 74.600969 225.327234 255.708981 206.834582 266.055918 286.457323
232.813785 87.666180 224.264843 256.950066 207.490657 266.264277 286.541841
233.820942 100.919528 223.358107 258.191052 208.147102 266.473641 286.627465
234.828606 114.366184 222.628567 259.431940 208.803916 266.683984 286.714175
235.836776 128.014816 222.089242 260.672728 209.461096 266.895280 286.801948
236.845449 141.873347 221.745213 261.913415 210.118639 267.107502 286.890765
237.854622 155.942020 221.594787 263.154002 210.776542 267.320628 286.980610
238.864290 170.205096 221.630954 264.394492 211.434804 267.534638 287.071468
239.874447 184.623527 221.842886 265.634886 212.093426 267.749514 287.163329
240.885084 199.131474 222.217317 266.875186 212.752410 267.965240 287.256183
241.896188 213.639204 222.739692 268.115390 213.411755 268.181802 287.350022
242.907739 228.043033 223.395076 269.355492 214.071459 268.399178 287.444835
243.919712 242.240216 224.168811 270.595475 214.731515 268.617345 287.540603
244.932076 256.144515 225.046959 271.835320 215.391914 268.836274 287.637305
245.944798 269.697985 226.016588 273.075001 216.052643 269.055931 287.734915
246.957846 282.876494 227.065913 274.314490 216.713690 269.276284 287.833408
247.971191 295.689079 228.184344 275.553761 217.375048 269.497299 287.932756
248.984810 308.173012 229.362478 276.792792 218.036710 269.718948 288.032935
249.998686 320.386864 230.592036 278.031564 218.698676 269.941202 288.133925
251.012805 332.403324 231.865781 279.270059 219.360947 270.164037 288.235706
252.027159 344.302703 233.177426 280.508263 220.023527 270.387430 288.338259
253.041740 356.167364 234.521533 281.746165 220.686423 270.611361 288.441569
254.056546 8.076960 235.893423 282.983753 221.349643 270.835810 288.545619
255.071576 20.104215 237.289080 284.221018 222.013194 271.060759 288.650395
256.086831 32.311112 238.705072 285.457953 222.677089 271.286188 288.755883
257.102315 44.745523 240.138476 286.694549 223.341336 271.512081 288.862068
258.118031 57.438598 241.586810 287.930799 224.005946 271.738420 288.968935
259.133985 70.403391 243.047973 289.166697 224.670927 271.965184 289.076466
260.150181 83.635202 244.520195 290.402232 225.336286 272.192352 289.184643
261.166623 97.113860 246.001989 291.637397 226.002025 272.419900 289.293443
262.183313 110.807671 247.492111 292.872182 226.668146 272.647803 289.402843
263.200252 124.678234 248.989532 294.106576 227.334645 272.876034 289.512820
264.217441 138.684994 250.493406 295.340574 228.001522 273.104568 289.623350
265.234882 152.788466 252.003048 296.574168 228.668775 273.333383 289.734414
266.252575 166.951503 253.517911 297.807358 229.336405 273.562459 289.845996
267.270521 181.138632 255.037569 299.040143 230.004413 273.791782 289.958082
268.288719 195.314123 256.561699 300.272520 230.672802 274.021336 290.070663
269.307162 209.439874 258.090065 301.504487 231.341572 274.251107 290.183727
270.325836 223.474245 259.622505 302.736033 232.010722 274.481076 290.297260
271.344723 237.372682 261.158919 303.967143 232.680244 274.711224 290.411247
272.363796 251.090368 262.699262 305.197791 233.350129 274.941527 290.525666
273.383022 264.586455 264.243532 306.427949 234.020364 275.171958 290.640491
274.402367 277.828948 265.791774 307.657580 234.690933 275.402507 290.755697
275.421796 290.799119 267.344067 308.886647 235.361824 275.633389 290.871254
276.441277 303.494610 268.900528 310.115113 236.033027 275.863349 290.987138
277.460782 315.930760 270.461305 311.342941 236.704534 276.094034 291.103323
278.480287 328.140218 272.026571 312.570099 237.376343 276.324613 291.219789
279.499775 340.171191 273.596527 313.796554 238.048453 276.555125 291.336515
280.519229 352.084759 275.171389 315.022276 238.720869 276.785557 291.453485
281.538638 3.951678 276.751390 316.247237 239.393594 277.015894 291.570681
282.557991 15.848839 278.336772 317.471409 240.066635 277.246117 291.688088
283.577282 27.855415 279.927787 318.694763 240.740000 277.476209 291.805689
284.596503 40.048557 281.524691 319.917274 241.413697 277.706150 291.923470
285.615653 52.498443 283.127738 321.138913 242.087734 277.935925 292.041415
286.634727 65.262614 284.737182 322.359652 242.762119 278.165512 292.159507
287.653725 78.379802 286.353267 323.579464 243.436860 278.394891 292.277728
288.672645 91.863936 287.976228 324.798318 244.111961 278.624041 292.396057
289.691488 105.699589 289.606277 326.016186 244.787424 278.852934 292.514474
290.710252 119.840518 291.243605 327.233039 245.463251 279.081545 292.632959
291.728942 134.212832 292.888377 328.448851 246.139441 279.309847 292.751511
292.747562 148.723286 294.540726 329.663602 246.815993 279.537815 292.870735
293.766121 163.271525 296.200749 330.877277 247.492912 279.765431 292.988253
294.784628 177.763386 297.868493 332.089866 248.170199 279.992677 293.106820
295.803092 192.121768 299.543942 333.301360 248.847861 280.219540 293.225299
296.821518 206.292515 301.227001 334.511749 249.525899 280.446004 293.343725
297.839901 220.244697 302.917479 335.721017 250.204313 280.672054 293.462094
298.858233 233.966512 304.615070 336.929140 250.883096 280.897666 293.580390
299.876494 247.458997 306.319331 338.136088 251.562237 281.122815 293.698595
300.894662 260.729697 308.029663 339.341825 252.241724 281.347473 293.816686
301.912706 273.787829 309.745278 340.546306 252.921540 281.571607 293.934636
302.930597 286.641695 311.465173 341.749484 253.601669 281.795186 294.052419
303.948303 299.298452 313.188093 342.951310 254.282098 282.018176 294.170008
304.965794 311.765795 314.912486 344.151731 254.962814 282.240548 294.287380
305.983043 324.054821 316.636462 345.350696 255.643810 282.462274 294.404510
307.000027 336.183230 318.357732 346.548156 256.325080 282.683328 294.521380
308.016725 348.178116 320.073548 347.744058 257.006625 282.903687 294.637971
309.033121 0.077839 321.780639 348.938353 257.688443 283.123329 294.754266
310.049199 11.932731 323.475134 350.130990 258.370539 283.342234 294.870249
311.064946 23.804607 325.152489 351.321919 259.052917 283.560382 294.985905
312.080352 35.765129 326.807414 352.511087 259.735581 283.777751 295.101218
313.095406 47.892962 328.433798 353.698441 260.418537 283.994323 295.216172
314.110100 60.269552 330.024646 354.883926 261.101791 284.210075 295.330752
315.124426 72.973162 331.572036 356.067486 261.785348 284.424987 295.444939
316.138377 86.070769 333.067091 357.249062 262.469214 284.639035 295.558714
317.151948 99.607805 334.499994 358.428595 263.153390 284.852194 295.672055
318.165135 113.596575 335.860039 359.606024 263.837880 285.064435 295.784939
319.177937 128.005801 337.135741 0.781289 264.522683 285.275730 295.897341
320.190359 142.755319 338.315003 1.954338 265.207802 285.486053 296.009238
321.202411 157.720477 339.385354 3.125124 265.893241 285.695378 296.120610
322.214111 172.748322 340.334251 4.293609 266.579005 285.903688 296.231443
323.225479 187.682584 341.149450 5.459764 267.265103 286.110968 296.341728
324.236533 202.389557 341.819440 6.623558 267.951542 286.317202 296.451456
325.247287 216.776240 342.333926 7.784961 268.638323 286.522374 296.560617
326.257745 230.796250 342.684366 8.943931 269.325441 286.726462 296.669197
327.267901 244.444724 342.864530 10.100422 270.012886 286.929439 296.777176
328.277741 257.746854 342.871070 11.254375 270.700641 287.131274 296.884533
329.287248 270.744908 342.704048 12.405725 271.388689 287.331933 296.991241
330.296400 283.486985 342.367400 13.554404 272.077011 287.531383 297.097275
331.305173 296.018944 341.869265 14.700336 272.765591 287.729589 297.202610
332.313544 308.379807 341.222133 15.843443 273.454411 287.926518 297.307222
333.321489 320.600295 340.442744 16.983643 274.143460 288.122140 297.411089
334.328990 332.703958 339.551709 18.120853 274.832726 288.316426 297.514192
335.336025 344.710178 338.572834 19.254986 275.522204 288.509350 297.616512
336.342579 356.638252 337.532183 20.385953 276.211888 288.700887 297.718034
337.348636 8.511722 336.456950 21.513661 276.901776 288.891013 297.818742
338.354182 20.362200 335.374250 22.638017 277.591867 289.079705 297.918622
339.359204 32.232146 334.309949 23.758919 278.282162 289.266941 298.017660
340.363691 44.176231 333.287653 24.876266 278.972661 289.452698 298.115841
341.367631 56.261081 332.327948 25.989949 279.663367 289.636953 298.213151
342.371013 68.563189 331.447925 27.099855 280.354279 289.819680 298.309573
343.373828 81.164624 330.661000 28.205867 281.045400 290.000854 298.405089
344.376065 94.145958 329.976983 29.307861 281.736729 290.180449 298.499681
345.377717 107.575801 329.402357 30.405710 282.428268 290.358436 298.593329
346.378778 121.496818 328.940667 31.499283 283.120016 290.534784 298.686009
347.379245 135.909640 328.592993 32.588448 283.811974 290.709464 298.777701
348.379125 150.758740 328.358426 33.673077 284.504145 290.882449 298.868385
349.378433 165.927007 328.234524 34.753048 285.196534 291.053713 298.958044
350.377192 181.245719 328.217722 35.828249 285.889154 291.223239 299.046670
351.375433 196.521289 328.303672 36.898575 286.582013 291.391013 299.134258
352.373183 211.571182 328.487533 37.963922 287.275120 291.557016 299.220801
353.370466 226.255524 328.764190 39.024179 287.968472 291.721229 299.306290
354.367294 240.493640 329.128436 40.079226 288.662061 291.883624 299.390710
355.363669 254.263476 329.575106 41.128930 289.355869 292.044168 299.474042
356.359584 267.589289 330.099178 42.173146 290.049874 292.202826 299.556260
357.355032 280.525053 330.695841 43.211718 290.744052 292.359559 299.637343
358.349997 293.138972 331.360544 44.244481 291.438382 292.514332 299.717267
359.344468 305.501567 332.089022 45.271260 292.132840 292.667109 299.796010
0.338431 317.677774 332.877307 46.291872 292.827408 292.817857 299.873552
1.331872 329.722589 333.721730 47.306124 293.522069 292.966545 299.949878
2.324779 341.679632 334.618918 48.313816 294.216809 293.113144 300.024971
3.317141 353.582049 335.565781 49.314735 294.911615 293.257627 300.098817
4.308946 5.455252 336.559499 50.308660 295.606478 293.399968 300.171406
5.300184 17.320901 337.597511 51.295358 296.301388 293.540142 300.242724
6.290844 29.201490 338.677492 52.274583 296.996338 293.678125 300.312761
7.280916 41.124809 339.797343 53.246077 297.691322 293.813893 300.381507
8.270390 53.127590 340.955172 54.209568 298.386334 293.947420 300.448950
9.259254 65.257765 342.149278 55.164768 299.081367 294.078682 300.515076
10.247497 77.574853 343.378140 56.111376 299.776415 294.207652 300.579874
11.235108 90.148026 344.640401 57.049075 300.471472 294.334302 300.643327
12.222077 103.051313 345.934855 57.977532 301.166531 294.458604 300.705421
13.208394 116.355292 347.260440 58.896398 301.861588 294.580529 300.766137
14.194053 130.114849 348.616227 59.805313 302.556638 294.700047 300.825460
15.179052 144.353468 350.001408 60.703901 303.251679 294.817130 300.883373
16.163398 159.046717 351.415297 61.591783 303.946712 294.931753 300.939863
17.147108 174.110504 352.857315 62.468574 304.641745 295.043896 300.994924
18.130210 189.401578 354.326990 63.333889 305.336786 295.153543 301.048551
19.112736 204.735304 355.823940 64.187339 306.031847 295.260680 301.100746
20.094723 219.918021 357.347864 65.028527 306.726930 295.365292 301.151507
21.076198 234.782725 358.898529 65.857043 307.422030 295.467357 301.200828
22.057181 249.214791 0.475763 66.672453 308.117130 295.566845 301.248695
23.037683 263.160757 2.079451 67.474301 308.812204 295.663724 301.295093
24.017709 276.622083 3.709529 68.262105 309.507223 295.757956 301.340000
24.997256 289.640734 5.365984 69.035359 310.202153 295.849505 301.383400
25.976325 302.283207 7.048851 69.793529 310.896963 295.938339 301.425274
26.954911 314.626843 8.758203 70.536056 311.591626 296.024427 301.465609
27.933012 326.749744 10.494144 71.262354 312.286112 296.107740 301.504394
28.910624 338.724128 12.256801 71.971809 312.980398 296.188253 301.541620
29.887744 350.612518 14.046311 72.663778 313.674461 296.265943 301.577280
30.864369 2.466179 15.862809 73.337588 314.368277 296.340788 301.611367
31.840494 14.325407 17.706409 73.992535 315.061827 296.412770 301.643879
32.816114 26.221357 19.577191 74.627880 315.755091 296.481868 301.674810
33.791224 38.179105 21.475171 75.242854 316.448050 296.548065 301.704157
34.765816 50.221495 23.400284 75.836652 317.140684 296.611343 301.731917
35.739881 62.373190 25.352350 76.408433 317.832976 296.671684 301.758086
36.713409 74.664200 27.331042 76.957321 318.524905 296.729070 301.782658
37.686390 87.132185 29.335850 77.482407 319.216454 296.783482 301.805627
38.658810 99.822811 31.366044 77.982747 319.907605 296.834900 301.826984
39.630659 112.787556 33.420627 78.457370 320.598338 296.883306 301.846724
40.601927 126.078407 35.498297 78.905276 321.288639 296.928681 301.864837
41.572608 139.739173 37.597407 79.325445 321.978496 296.971008 301.881318
42.542701 153.793742 39.715924 79.716843 322.667898 297.010274 301.896162
43.512216 168.232918 41.851404 80.078432 323.356843 297.046469 301.909371
44.481169 183.003393 44.000947 80.409177 324.045330 297.079589 301.920948
45.449587 198.003931 46.161422 80.708060 324.733363 297.109632 301.930902
46.417504 213.093266 48.328843 80.974081 325.420945 297.136599 301.939243
47.384953 228.110205 50.499256 81.206270 326.108070 297.160487 301.945979
48.351965 242.900534 52.668215 81.403685 326.794722 297.181286 301.951110
49.318564 257.341592 54.831046 81.565422 327.480873 297.198983 301.954634
50.284767 271.357004 56.982936 81.690618 328.166486 297.213558 301.956540
51.250586 284.919368 59.119039 81.778462 328.851518 297.224992 301.956822
52.216032 298.043706 61.234595 81.828211 329.535923 297.233268 301.955472
53.181112 310.776380 63.325037 81.839201 330.219657 297.238374 301.952486
54.145833 323.183438 65.386081 81.810860 330.902676 297.240302 301.947864
55.110204 335.340582 67.413800 81.742734 331.584940 297.239046 301.941609
56.074228 347.325476 69.404667 81.634499 332.266407 297.234605 301.933726
57.037912 359.212264 71.355584 81.485983 332.947038 297.226983 301.924222
58.001260 11.067938 73.263877 81.297191 333.626793 297.216182 301.913105
58.964274 22.950168 75.127280 81.068317 334.305634 297.202210 301.900385
59.926955 34.906397 76.943897 80.799776 334.983522 297.185076 301.886072
60.889301 46.974086 78.712159 80.492214 335.660417 297.164789 301.870176
61.851308 59.182011 80.430771 80.146530 336.336281 297.141361 301.852707
62.812970 71.552420 82.098664 79.763894 337.011072 297.114803 301.833675
63.774276 84.103716 83.714934 79.345760 337.684751 297.085127 301.813087
64.735216 96.853067 85.278803 78.893876 338.357278 297.052347 301.790951
65.695775 109.818284 86.789566 78.410296 339.028614 297.016475 301.767274
66.655942 123.018222 88.246561 77.897381 339.698722 296.977528 301.742063
67.615706 136.471149 89.649129 77.357798 340.367569 296.935524 301.715327
68.575061 150.190780 90.996593 76.794512 341.035126 296.890486 301.687077
69.534010 164.180258 92.288231 76.210775 341.701371 296.842439 301.657328
70.492560 178.425046 93.523262 75.610097 342.366285 296.791417 301.626100
71.450728 192.886571 94.700835 74.996218 343.029854 296.737457 301.593416
72.408540 207.499083 95.820010 74.373067 343.692065 296.680597 301.559300
73.366022 222.171947 96.879760 73.744712 344.352901 296.620877 301.523777
74.323206 236.798246 97.878963 73.115301 345.012338 296.558333 301.486868
75.280117 251.268220 98.816401 72.489005 345.670340 296.492995 301.448588
76.236779 265.484093 99.690768 71.869946 346.326859 296.424890 301.408947
77.193214 279.372340 100.500682 71.262149 346.981838 296.354044 301.367955
78.149438 292.890743 101.244698 70.669475 347.635213 296.280484 301.325619
79.105470 306.029704 101.921334 70.095583 348.286917 296.204239 301.281951
80.061326 318.809010 102.529093 69.543887 348.936882 296.125348 301.236965
81.017022 331.271975 103.066499 69.017526 349.585041 296.043851 301.190682
81.972574 343.478724 103.532137 68.519338 350.231324 295.959794 301.143122
82.927996 355.499764 103.924696 68.051848 350.875664 295.873230 301.094310
83.883299 7.410413 104.243032 67.617260 351.517991 295.784211 301.044272
84.838495 19.286163 104.486226 67.217455 352.158237 295.692794 300.993034
85.793591 31.198868 104.653662 66.853996 352.796330 295.599039 300.940624
86.748594 43.213566 104.745105 66.528135 353.432198 295.503008 300.887071
87.703506 55.385843 104.760788 66.240834 354.065767 295.404763 300.832401
88.658326 67.759706 104.701501 65.992773 354.696962 295.304370 300.776643
89.613049 80.366125 104.568685 65.784380 355.325707 295.201894 300.719822
90.567666 93.222384 104.364523 65.615847 355.951923 295.097401 300.661965
91.522165 106.332431 104.092017 65.487159 356.575534 294.990958 300.603095
92.476530 119.688225 103.755065 65.398120 357.196465 294.882632 300.543236
93.430748 133.271882 103.358508 65.348377 357.814645 294.772497 300.482415
94.384808 147.058203 102.908161 65.337451 358.430006 294.660625 300.420658
95.338703 161.016995 102.410806 65.364756 359.042491 294.547096 300.357998
96.292435 175.114643 101.874149 65.429622 359.652047 294.431996 300.294470
97.246011 189.314625 101.306739 65.531310 0.258626 294.315411 300.230114
98.199448 203.577035 100.717843 65.669027 0.862181 294.197433 300.164970
99.152763 217.857625 100.117292 65.841933 1.462664 294.078150 300.099079
100.105978 232.107162 99.515286 66.049152 2.060021 293.957650 300.032479
101.059116 246.271935 98.922189 66.289775 2.654188 293.836015 299.965201
102.012197 260.295988 98.348312 66.562864 3.245091 293.713323 299.897277
102.965242 274.125108 97.803702 66.867464 3.832641 293.589649 299.828729
103.918270 287.712013 97.297945 67.202601 4.416743 293.465067 299.759583
104.871303 301.021711 96.840001 67.567295 4.997293 293.339652 299.689864
105.824361 314.035920 96.438071 67.960564 5.574181 293.213484 299.619599
106.777468 326.755658 96.099497 68.381430 6.147295 293.086645 299.548820
107.730645 339.201722 95.830713 68.828926 6.716518 292.959224 299.477563
108.683914 351.413236 95.637221 69.302096 7.281733 292.831312 299.405863
109.637294 3.444831 95.523609 69.800004 7.842819 292.703000 299.333761
110.590804 15.363053 95.493592 70.321733 8.399652 292.574385 299.261296
111.544458 27.242445 95.550078 70.866389 8.952105 292.445562 299.188508
112.498270 39.161530 95.695244 71.433101 9.500047 292.316626 299.115437
113.452249 51.198641 95.930619 72.021025 10.043345 292.187675 299.042123
114.406401 63.427466 96.257174 72.629340 10.581862 292.058803 298.968605
115.360728 75.912134 96.675402 73.257252 11.115456 291.930106 298.894921
116.315227 88.701854 97.185398 73.903990 11.643984 291.801678 298.821108
117.269890 101.825479 97.786925 74.568811 12.167301 291.673610 298.747199
118.224706 115.286859 98.479473 75.250997 12.685261 291.545993 298.673229
119.179657 129.062335 99.262305 75.949863 13.197719 291.418918 298.599232
120.134729 143.101840 100.134489 76.664753 13.704539 291.292476 298.525241
121.089909 157.334477 101.094918 77.395050 14.205591 291.166761 298.451295
122.045190 171.678085 102.142315 78.140175 14.700755 291.041870 298.377437
123.000571 186.050669 103.275220 78.899588 15.189915 290.917901 298.303712
123.956056 200.380600 104.491966 79.672781 15.672963 290.794953 298.230167
124.911656 214.612919 105.790641 80.459281 16.149786 290.673122 298.156848
125.867382 228.710623 107.169041 81.258635 16.620269 290.552498 298.083798
126.823247 242.651633 108.624621 82.070416 17.084284 290.433165 298.011055
127.779265 256.423349 110.154447 82.894212 17.541692 290.315200 297.938653
128.735449 270.016973 111.755152 83.729627 17.992344 290.198676 297.866621
129.691815 283.423380 113.422899 84.576282 18.436077 290.083661 297.794987
130.648380 296.631543 115.153374 85.433807 18.872718 289.970222 297.723777
131.605164 309.629660 116.941789 86.301851 19.302086 289.858427 297.653021
132.562190 322.408391 118.782912 87.180073 19.723991 289.748345 297.582749
133.519481 334.965115 120.671135 88.068144 20.138238 289.640045 297.512995
134.477062 347.308007 122.600550 88.965749 20.544625 289.533602 297.443796
135.434959 359.458989 124.565066 89.872582 20.942944 289.429086 297.375189
136.393193 11.455082 126.558523 90.788347 21.332984 289.326571 297.307211
137.351785 23.348152 128.574828 91.712758 21.714527 289.226127 297.239901
138.310754 35.203310 130.608068 92.645538 22.087350 289.127823 297.173296
139.270114 47.096264 132.652631 93.586416 22.451227 289.031729 297.107432
140.229879 59.109754 134.703288 94.535133 22.805925 288.937908 297.042345
141.190055 71.328964 136.755263 95.491433 23.151208 288.846424 296.978068
142.150647 83.835569 138.804277 96.455069 23.486838 288.757336 296.914634
143.111656 96.700074 140.846561 97.425797 23.812571 288.670700 296.852071
144.073073 109.972399 142.878856 98.403382 24.128166 288.586571 296.790409
145.034889 123.671534 144.898396 99.387592 24.433382 288.504998 296.729672
145.997089 137.776456 146.902866 100.378204 24.727986 288.426030 296.669888
146.959657 152.221875 148.890365 101.375007 25.011756 288.349717 296.611085
147.922579 166.902540 150.859388 102.377806 25.284483 288.276110 296.553294
148.885845 181.687603 152.808762 103.386421 25.545979 288.205261 296.496551
149.849452 196.442177 154.737604 104.400693 25.796066 288.137223 296.440894
150.813397 211.049344 156.645276 105.420475 26.034574 288.072046 296.386360
151.777682 225.425452 158.531344 106.445632 26.261335 288.009773 296.332982
152.742308 239.525052 160.395543 107.476036 26.476177 287.950439 296.280789
153.707279 253.336455 162.237746 108.511565 26.678922 287.894072 296.229802
154.672597 266.871779 164.057933 109.552101 26.869383 287.840694 296.180039
155.638270 280.155654 165.856176 110.597531 27.047370 287.790323 296.131515
156.604306 293.215573 167.632613 111.647745 27.212687 287.742975 296.084246
157.570718 306.075400 169.387435 112.702640 27.365134 287.698665 296.038245
158.537525 318.752452 171.120870 113.762118 27.504515 287.657410 295.993532
159.504744 331.257870 172.833171 114.826083 27.630631 287.619228 295.950124
160.472400 343.599491 174.524606 115.894443 27.743290 287.584136 295.908043
161.440516 355.786200 176.195443 116.967110 27.842302 287.552155 295.867311
162.409115 7.832618 177.845946 118.043996 27.927487 287.523304 295.827950
163.378221 19.763169 179.476366 119.125014 27.998670 287.497600 295.789984
164.347853 31.614882 181.086929 120.210079 28.055687 287.475062 295.753434
165.318031 43.438664 182.677838 121.299103 28.098388 287.455703 295.718322
166.288769 55.299041 184.249263 122.392001 28.126636 287.439537 295.684665
167.260080 67.272447 185.801332 123.488684 28.140310 287.426574 295.652483
168.231973 79.443959 187.334135 124.589065 28.139309 287.416824 295.621790
169.204452 91.902187 188.847712 125.693053 28.123552 287.410291 295.592600
170.177519 104.731707 190.342048 126.800558 28.092984 287.406978 295.564925
171.151168 118.002507 191.817073 127.911487 28.047577 287.406887 295.538775
172.125392 131.756544 193.272649 129.025747 27.987338 287.410016 295.514159
173.100179 145.993119 194.708572 130.143245 27.912317 287.416365 295.491086
174.075514 160.657251 196.124561 131.263892 27.822607 287.425933 295.469568
175.051384 175.637217 197.520256 132.387605 27.718357 287.438725 295.449621
176.027777 190.776406 198.895210 133.514312 27.599769 287.454745 295.431264
177.004685 205.899173 200.248877 134.643948 27.467095 287.473999 295.414518
177.982097 220.842763 201.580601 135.776455 27.320629 287.496490 295.399400
178.960003 235.483635 202.889605 136.911777 27.160697 287.522210 295.385923
179.938392 249.750006 204.174976 138.049863 26.987650 287.551146 295.374093
180.917255 263.619901 205.435655 139.190660 26.801864 287.583278 295.363908
181.896584 277.109734 206.670424 140.334121 26.603737 287.618583 295.355365
182.876376 290.259640 207.877893 141.480199 26.393693 287.657037 295.348462
183.856635 303.120061 209.056478 142.628853 26.172183 287.698616 295.343195
184.837368 315.741682 210.204382 143.780047 25.939688 287.743299 295.339563
185.818587 328.169196 211.319569 144.933745 25.696718 287.791067 295.337569
186.800307 340.438603 212.399742 146.089914 25.443814 287.841902 295.337214
187.782546 352.577419 213.442306 147.248523 25.181546 287.895789 295.338503
188.765323 4.607074 214.444342 148.409543 24.910516 287.952712 295.341441
189.748658 16.546726 215.402566 149.572941 24.631354 288.012656 295.346034
190.732571 28.417637 216.313301 150.738687 24.344719 288.075608 295.352287
191.717078 40.247349 217.172430 151.906748 24.051298 288.141551 295.360202
192.702195 52.073035 217.975366 153.077087 23.751802 288.210468 295.369783
193.687937 63.943592 218.717015 154.249667 23.446968 288.282342 295.381030
194.674312 75.920245 219.391745 155.424447 23.137557 288.357152 295.393943
195.661329 88.075432 219.993370 156.601384 22.824349 288.434877 295.408518
196.648991 100.489669 220.515139 157.780432 22.508144 288.515494 295.424752
197.637298 113.245862 220.949762 158.961543 22.189757 288.598980 295.442638
198.626249 126.420408 221.289458 160.144665 21.870023 288.685309 295.462171
199.615835 140.070680 221.526060 161.329746 21.549790 288.774456 295.483343
200.606050 154.219595 221.651177 162.516732 21.229922 288.866400 295.506149
201.596882 168.840196 221.656446 163.705571 20.911296 288.961118 295.530586
202.588321 183.845946 221.533894 164.896214 20.594803 289.058594 295.556657
203.580354 199.093633 221.276423 166.088616 20.281339 289.158815 295.584367
204.572969 214.402609 220.878442 167.282735 19.971793 289.261766 295.613720
205.566146 229.586449 220.336647 168.478531 19.667031 289.367426 295.644718
206.559865 244.485908 219.650934 169.675961 19.367883 289.475771 295.677354
207.554100 258.991425 218.825382 170.874983 19.075132 289.586765 295.711616
208.548828 273.049873 217.869215 172.075556 18.789511 289.700370 295.747485
209.544030 286.658017 216.797581 173.277644 18.511702 289.816544 295.784943
210.539694 299.848983 215.631974 174.481214 18.242341 289.935251 295.823973
211.535814 312.677587 214.400100 175.686241 17.982017 290.056455 295.864559
212.532391 325.207887 213.135061 176.892701 17.731278 290.180125 295.906689
213.529430 337.504168 211.873828 178.100577 17.490626 290.306231 295.950355
214.526939 349.625281 210.655113 179.309850 17.260525 290.434746 295.995546
215.524929 1.621841 209.516906 180.520505 17.041396 290.565645 296.042257
216.523414 13.535706 208.494035 181.732527 16.833623 290.698904 296.090480
217.522406 25.401225 207.616086 182.945900 16.637549 290.834497 296.140209
218.521917 37.247766 206.905978 184.160607 16.453480 290.972402 296.191435
219.521962 49.103023 206.379286 185.376631 16.281686 291.112592 296.244150
220.522550 60.996549 206.044296 186.593951 16.122402 291.255043 296.298345
221.523690 72.962981 205.902655 187.812545 15.975831 291.399728 296.354007
222.525390 85.044422 205.950399 189.032388 15.842144 291.546618 296.411123
223.527653 97.291517 206.179172 190.253452 15.721486 291.695684 296.469678
224.530482 109.762762 206.577466 191.475707 15.613974 291.846897 296.529657
225.533875 122.521566 207.131755 192.699122 15.519701 292.000226 296.591044
226.537832 135.630558 207.827471 193.923663 15.438743 292.155643 296.653821
227.542347 149.142758 208.649775 195.149295 15.371155 292.313119 296.717975
228.547415 163.089825 209.584142 196.375985 15.316980 292.472628 296.783491
229.553030 177.468817 210.616769 197.603700 15.276249 292.634149 296.850362
230.559185 192.230863 211.734832 198.832407 15.248982 292.797662 296.918580
231.565870 207.276726 212.926631 200.062077 15.235187 292.963150 296.988142
232.573067 222.463893 214.181645 201.292678 15.234851 293.130594 297.059043
233.580755 237.626032 215.490517 202.524174 15.247938 293.299971 297.131272
234.588903 252.599905 216.845009 203.756527 15.274377 293.471249 297.204813
235.597474 267.250882 218.237926 204.989694 15.314064 293.644391 297.279641
236.606433 281.489279 219.663030 206.223637 15.366861 293.819353 297.355729
237.615751 295.274733 221.114949 207.458320 15.432609 293.996095 297.433051
238.625405 308.610826 222.589083 208.693716 15.511127 294.174579 297.511582
239.635380 321.534465 224.081515 209.929804 15.602220 294.354772 297.591303
240.645670 334.104121 225.588923 211.166569 15.705684 294.536644 297.672195
241.656271 346.389429 227.108505 212.403999 15.821307 294.720167 297.754245
242.667184 358.463129 228.637905 213.642083 15.948870 294.905317 297.837439
243.678412 10.395423 230.175155 214.880814 16.088149 295.092069 297.921764
244.689961 22.250397 231.718619 216.120183 16.238917 295.280399 298.007207
245.701835 34.084122 233.266949 217.360183 16.400943 295.470284 298.093755
246.714040 45.944110 234.819038 218.600806 16.573997 295.661700 298.181393
247.726583 57.869882 236.373992 219.842044 16.757845 295.854623 298.270108
248.739468 69.894417 237.931093 221.083885 16.952254 296.049026 298.359881
249.752699 82.046232 239.489780 222.326318 17.156994 296.244884 298.450696
250.766279 94.351733 241.049618 223.569329 17.371834 296.442168 298.542531
251.780209 106.837402 242.610289 224.812902 17.596550 296.640849 298.635367
252.794490 119.531274 244.171566 226.057020 17.830921 296.840899 298.729183
253.809122 132.463172 245.733308 227.301665 18.074736 297.042289 298.823956
254.824102 145.663181 247.295444 228.546820 18.327789 297.244995 298.919669
255.839431 159.157989 248.857964 229.792468 18.589888 297.448990 299.016303
256.855107 172.965092 250.420912 231.038592 18.860848 297.654255 299.113844
257.871128 187.085347 251.984375 232.285177 19.140498 297.860770 299.212281
258.887491 201.495253 253.548480 233.532208 19.428672 298.068521 299.311604
259.904186 216.141149 255.113381 234.779668 19.725215 298.277490 299.411805
260.921199 230.938010 256.679255 236.027537 20.029968 298.487660 299.512871
261.938504 245.774897 258.246291 237.275789 20.342770 298.699005 299.614787
262.956068 260.527191 259.814692 238.524392 20.663450 298.911494 299.717529
263.973850 275.073177 261.384666 239.773310 20.991829 299.125091 299.821068
264.991810 289.310635 262.956432 241.022508 21.327718 299.339756 299.925373
266.009909 303.169145 264.530221 242.271958 21.670926 299.555451 300.030416
267.028117 316.615679 266.106274 243.521635 22.021260 299.772144 300.136172
268.046414 329.653564 267.684839 244.771526 22.378529 299.989804 300.242618
269.064785 342.316750 269.266163 246.021619 22.742548 300.208408 300.349736
270.083218 354.661840 270.850486 247.271910 23.113132 300.427932 300.457512
271.101709 6.759928 272.438047 248.522394 23.490103 300.648353 300.565929
272.120252 18.689377 274.029077 249.773070 23.873284 300.869652 300.674973
273.138845 30.529968 275.623788 251.023936 24.262504 301.091807 300.784628
274.157486 42.358327 277.222372 252.274989 24.657593 301.314797 300.894878
275.176174 54.244376 278.824992 253.526229 25.058387 301.538599 301.005707
276.194909 66.248580 280.431778 254.777653 25.464724 301.763191 301.117097
277.213690 78.419854 282.042821 256.029258 25.876446 301.988548 301.229028
278.232517 90.794185 283.658163 257.281041 26.293399 302.214647 301.341479
279.251389 103.394126 285.277789 258.532996 26.715433 302.441460 301.454427
280.270305 116.229367 286.901619 259.785117 27.142405 302.668961 301.567850
281.289266 129.298466 288.529492 261.037399 27.574179 302.897124 301.681724
282.308274 142.591589 290.161159 262.289836 28.010626 303.125923 301.796029
283.327332 156.093755 291.796259 263.542426 28.451629 303.355338 301.910744
284.346445 169.787800 293.434307 264.795165 28.897084 303.585349 302.025854
285.365617 183.656163 295.074667 266.048053 29.346892 303.815940 302.141345
286.384851 197.680778 296.716526 267.301090 29.800968 304.047097 302.257207
287.404150 211.840873 298.358857 268.554272 30.259230 304.278807 302.373430
288.423506 226.109119 300.000385 269.807595 30.721599 304.511053 302.490000
289.442906 240.447305 301.639544 271.061047 31.187997 304.743816 302.606903
290.462328 254.803247 303.274422 272.314609 31.658339 304.977070 302.724116
291.481738 269.110715 304.902713 273.568257 32.132537 305.210785 302.841613
292.501099 283.293546 306.521658 274.821963 32.610496 305.444924 302.959365
293.520372 297.273830 308.127973 276.075700 33.092118 305.679454 303.077341
294.539519 310.982424 309.717788 277.329445 33.577304 305.914341 303.195513
295.558510 324.369062 311.286560 278.583178 34.065957 306.149555 303.313858
296.577319 337.409418 312.828992 279.836887 34.557979 306.385072 303.432354
297.595927 350.107777 314.338943 281.090566 35.053276 306.620870 303.550986
298.614320 2.495502 315.809348 282.344210 35.551757 306.856928 303.669738
299.632487 14.626601 317.232133 283.597817 36.053330 307.093229 303.788595
300.650416 26.571922 318.598166 284.851387 36.557906 307.329751 303.907543
301.668101 38.413144 319.897218 286.104919 37.065396 307.566477 304.026569
302.685535 50.237135 321.117982 287.358411 37.575714 307.803386 304.145664
303.702711 62.130731 322.248138 288.611864 38.088773 308.040458 304.264832
304.719624 74.175701 323.274497 289.865275 38.604490 308.277670 304.383675
305.736268 86.443589 324.183238 291.118642 39.122780 308.515000 304.502851
306.752640 98.990358 324.960253 292.371965 39.643562 308.752428 304.621981
307.768738 111.851137 325.591612 293.625240 40.166755 308.989934 304.741046
308.784560 125.035959 326.064162 294.878465 40.692283 309.227484 304.860033
309.800109 138.527860 326.366244 296.131640 41.220075 309.464824 304.978924
310.815391 152.284756 326.488522 297.384767 41.750067 309.702373 305.097700
311.830415 166.245771 326.424879 298.637851 42.282205 309.939912 305.216344
312.845195 180.341196 326.173319 299.890900 42.816444 310.177401 305.334845
313.859744 194.503625 325.736789 301.143922 43.352747 310.414835 305.453191
314.874074 208.677068 325.123825 302.396927 43.891084 310.652205 305.571372
315.888191 222.821516 324.348881 303.649918 44.431424 310.889498 305.689378
316.902094 236.912131 323.432249 304.902893 44.973737 311.126697 305.807194
317.915772 250.934065 322.399489 306.155843 45.517989 311.363779 305.924798
318.929207 264.875104 321.280362 307.408755 46.064143 311.600717 306.042167
319.942372 278.718688 320.107330 308.661607 46.612155 311.837479 306.159273
320.955236 292.439557 318.913803 309.914379 47.161981 312.074032 306.276088
321.967770 306.003421 317.732323 311.167049 47.713575 312.310344 306.392584
322.979942 319.370883 316.592928 312.419597 48.266889 312.546386 306.508735
323.991726 332.504485 315.521863 313.672008 48.821878 312.782131 306.624520
325.003101 345.376804 314.540754 314.924271 49.378497 313.017557 306.739922
326.014047 357.977351 313.666264 316.176379 49.936703 313.252642 306.854925
327.024549 10.316719 312.910169 317.428325 50.496452 313.487370 306.969513
328.034594 22.427555 312.279756 318.680106 51.057699 313.721719 307.083672
329.044171 34.362865 311.778433 319.931717 51.620399 313.955672 307.197388
330.053267 46.192576 311.406418 321.183153 52.184508 314.189209 307.310644
331.061875 57.999192 311.161453 322.434412 52.749978 314.422307 307.423423
332.069983 69.872969 311.039447 323.685487 53.316765 314.654946 307.535707
333.077585 81.906599 311.035054 324.936375 53.884820 314.887102 307.647476
334.084672 94.189035 311.142133 326.187069 54.454099 315.118752 307.758710
335.091239 106.798050 311.354128 327.437565 55.024554 315.349871 307.869387
336.097282 119.791395 311.664344 328.687859 55.596139 315.580433 307.979485
337.102799 133.197267 312.066163 329.937946 56.168811 315.810414 308.088982
338.107797 147.006027 312.553183 331.187826 56.742530 316.039790 308.197857
339.112284 161.166365 313.119318 332.437505 57.317264 316.268541 308.306092
340.116278 175.589159 313.758854 333.686991 57.892987 316.496652 308.413675
341.119802 190.160309 314.466481 334.936299 58.469685 316.724110 308.520596
342.122879 204.760002 315.237297 336.185443 59.047349 316.950905 308.626847
343.125531 219.282459 316.066802 337.434437 59.625974 317.177024 308.732419
344.127771 233.649864 316.950881 338.683288 60.205551 317.402452 308.837299
345.129603 247.817052 317.885785 339.931995 60.786072 317.627165 308.941471
346.131023 261.767630 318.868110 341.180551 61.367522 317.851136 309.044909
347.132018 275.504811 319.894776 342.428944 61.949883 318.074333 309.147589
348.132570 289.040834 320.963004 343.677157 62.533137 318.296722 309.249483
349.132659 302.387922 322.070295 344.925174 63.117260 318.518272 309.350565
350.132266 315.552560 323.214411 346.172980 63.702235 318.738952 309.450812
351.131371 328.533694 324.393354 347.420561 64.288040 318.958734 309.550203
352.129957 341.324609 325.605341 348.667907 64.874656 319.177592 309.648719
353.128009 353.917442 326.848795 349.915008 65.462065 319.395506 309.746346
354.125511 6.308900 328.122316 351.161859 66.050249 319.612452 309.843071
355.122453 18.505688 329.424673 352.408451 66.639186 319.828413 309.938879
356.118823 30.528517 330.754783 353.654780 67.228857 320.043365 310.033759
357.114608 42.414183 332.111700 354.900839 67.819238 320.257289 310.127695
358.109798 54.215729 333.494603 356.146620 68.410304 320.470162 310.220673
359.104383 66.001051 334.902786 357.392117 69.002031 320.681959 310.312676
0.098353 77.850258 336.335644 358.637322 69.594390 320.892657 310.403687
1.091697 89.851907 337.792671 359.882226 70.187354 321.102230 310.493687
2.084408 102.097889 339.273448 1.126822 70.780894 321.310652 310.582657
3.076479 114.676481 340.777636 2.371102 71.374982 321.517896 310.670578
4.067905 127.663046 342.304975 3.615061 71.969589 321.723935 310.757430
5.058687 141.108415 343.855273 4.858693 72.564688 321.928744 310.843194
6.048829 155.026198 345.428406 6.101998 73.160256 322.132299 310.927853
7.038345 169.382241 347.024314 7.344978 73.756276 322.334579 311.011393
8.027258 184.091042 348.642994 8.587646 74.352738 322.535571 311.093807
9.015595 199.023527 350.284496 9.830018 74.949640 322.735260 311.175088
10.003390 214.026705 351.948912 11.072114 75.546987 322.933638 311.255233
10.990671 228.949952 353.636365 12.313952 76.144782 323.130687 311.334235
11.977460 243.668928 355.347001 13.555543 76.743028 323.326386 311.412080
12.963768 258.099671 357.080980 14.796889 77.341723 323.520707 311.488748
13.949597 272.200689 358.838469 16.037988 77.940861 323.713614 311.564217
14.934943 285.965907 0.619638 17.278830 78.540434 323.905073 311.638460
15.919798 299.413307 2.424655 18.519408 79.140434 324.095046 311.711454
16.904155 312.573430 4.253670 19.759712 79.740854 324.283502 311.783178
17.888005 325.480193 6.106808 20.999737 80.341689 324.470409 311.853613
18.871340 338.164983 7.984150 22.239475 80.942934 324.655739 311.922746
19.854153 350.654019 9.885711 23.478925 81.544583 324.839467 311.990564
20.836436 2.968506 11.811419 24.718080 82.146632 325.021569 312.057055
21.818182 15.126815 13.761089 25.956939 82.749076 325.202021 312.122211
22.799383 27.147835 15.734389 27.195497 83.351907 325.380800 312.186023
23.780032 39.054652 17.730805 28.433749 83.955115 325.557881 312.248478
24.760118 50.877841 19.749606 29.671690 84.558690 325.733240 312.309568
25.739633 62.657886 21.789804 30.909311 85.162617 325.906849 312.369280
26.718566 74.446472 23.850104 32.146605 85.766882 326.078682 312.427600
27.696907 86.306516 25.928870 33.383563 86.371466 326.248711 312.484515
28.674647 98.310852 28.024079 34.620175 86.976353 326.416906 312.540010
29.651777 110.539351 30.133359 35.856432 87.581523 326.583237 312.594070
30.628290 123.074092 32.253695 37.092325 88.186956 326.747677 312.646681
31.604182 135.992067 34.381821 38.327847 88.792635 326.910196 312.697829
32.579454 149.355090 36.513945 39.562993 89.398543 327.070767 312.747501
33.554110 163.197288 38.645853 40.797762 90.004666 327.229367 312.795688
34.528165 177.512103 40.772961 42.032160 90.610997 327.385974 312.842384
35.501642 192.242662 42.890387 43.266199 91.217533 327.540575 312.887588
36.474573 207.280636 44.993042 44.499898 91.824279 327.693154 312.931301
37.446993 222.477266 47.075734 45.733277 92.431245 327.843698 312.973525
38.418934 237.665665 49.133276 46.966354 93.038436 327.992187 313.014256
39.390423 252.687875 51.160602 48.199142 93.645858 328.138595 313.053483
40.361477 267.417773 53.152868 49.431646 94.253510 328.282885 313.091191
41.332107 281.773508 55.105540 50.663866 94.861391 328.425019 313.127359
42.302317 295.718497 57.014469 51.895801 95.469499 328.564957 313.161967
43.272112 309.254182 58.875922 53.127450 96.077832 328.702661 313.195000
44.241494 322.409098 60.686609 54.358812 96.686393 328.838099 313.226445
45.210467 335.227855 62.443665 55.589889 97.295186 328.971240 313.256295
46.179033 347.762075 64.144629 56.820682 97.904215 329.102057 313.284544
47.147194 0.063980 65.787396 58.051195 98.513483 329.230523 313.311190
48.114949 12.182592 67.370173 59.281427 99.122994 329.356613 313.336231
49.082298 24.162150 68.891420 60.511379 99.732749 329.480302 313.359664
50.049239 36.042264 70.349796 61.741050 100.342747 329.601564 313.381488
51.015765 47.859305 71.744107 62.970435 100.952986 329.720375 313.401700
51.981872 59.648563 73.073261 64.199529 101.563459 329.836705 313.420298
52.947551 71.446700 74.336224 65.428324 102.174160 329.950529 313.437278
53.912794 83.294063 75.531989 66.656812 102.785079 330.061816 313.452634
54.877589 95.236480 76.659548 67.884982 103.396204 330.170538 313.466361
55.841929 107.326135 77.717874 69.112822 104.007522 330.276666 313.478455
56.805803 119.621178 78.705911 70.340320 104.619019 330.380170 313.488910
57.769205 132.183653 79.622573 71.567466 105.230684 330.481024 313.497722
58.732131 145.075327 80.466746 72.794251 105.842503 330.579200 313.504889
59.694581 158.351060 81.237304 74.020668 106.454467 330.674677 313.510412
60.656561 172.049705 81.933130 75.246714 107.066570 330.767435 313.514295
61.618085 186.183308 82.553148 76.472392 107.678809 330.857456 313.516544
62.579175 200.726613 83.096358 77.697710 108.291188 330.944730 313.517171
63.539860 215.610285 83.561887 78.922682 108.903714 331.029245 313.516188
64.500171 230.721696 83.949037 80.147321 109.516395 331.110989 313.513607
65.460139 245.915684 84.257345 81.371641 110.129238 331.189942 313.509434
66.419791 261.034108 84.486652 82.595648 110.742246 331.266079 313.503666
67.379149 275.929109 84.637177 83.819347 111.355420 331.339365 313.496298
68.338228 290.483272 84.709596 85.042739 111.968757 331.409764 313.487320
69.297044 304.621499 84.705126 86.265826 112.582262 331.477241 313.476726
70.255611 318.313198 84.625611 87.488610 113.195938 331.541767 313.464515
71.213942 331.566800 84.473595 88.711098 113.809793 331.603316 313.450691
72.172051 344.420170 84.252395 89.933297 114.423839 331.661865 313.435261
73.129949 356.930164 83.966148 91.155211 115.038084 331.717397 313.418237
74.087645 9.163404 83.619853 92.376846 115.652538 331.769893 313.399630
75.045146 21.189160 83.219375 93.598203 116.267208 331.819337 313.379452
76.002456 33.074419 82.771430 94.819283 116.882100 331.865712 313.357718
76.959576 44.880869 82.283527 96.040084 117.497216 331.909002 313.334438
77.916506 56.663444 81.763884 97.260600 118.112557 331.949190 313.309625
78.873241 68.470070 81.221308 98.480824 118.728121 331.986261 313.283290
79.829775 80.342369 80.665043 99.700745 119.343903 332.020197 313.255444
80.786099 92.317041 80.104602 100.920352 119.959897 332.050982 313.226098
81.742205 104.427669 79.549577 102.139628 120.576095 332.078600 313.195261
82.698082 116.706594 79.009455 103.358558 121.192487 332.103037 313.162946
83.653720 129.186466 78.493431 104.577127 121.809062 332.124280 313.129162
84.609113 141.900989 78.010242 105.795316 122.425813 332.142318 313.093925
85.564255 154.884363 77.568027 107.013114 123.042731 332.157147 313.057250
86.519148 168.168962 77.174209 108.230509 123.659812 332.168762 313.019158
87.473796 181.780956 76.835418 109.447493 124.277054 332.177167 312.979672
88.428213 195.733922 76.557448 110.664061 124.894459 332.182367 312.938818
89.382415 210.021079 76.345235 111.880214 125.512034 332.184371 312.896625
90.336427 224.607660 76.202876 113.095954 126.129784 332.183188 312.853120
91.290272 239.425813 76.133659 114.311283 126.747718 332.178826 312.808330
92.243977 254.374851 76.140122 115.526201 127.365837 332.171285 312.762275
93.197563 269.328939 76.224115 116.740705 127.984144 332.160560 312.714967
94.151051 284.152055 76.386880 117.954792 128.602638 332.146641 312.666417
95.104462 298.717043 76.629134 119.168459 129.221318 332.129519 312.616634
96.057817 312.923458 76.951154 120.381708 129.840191 332.109188 312.565631
97.011139 326.709309 77.352859 121.594541 130.459264 332.085648 312.513426
97.964450 340.054467 77.833882 122.806968 131.078550 332.058904 312.460045
98.917772 352.976738 78.393638 124.018995 131.698064 332.028969 312.405515
99.871124 5.523511 79.031386 125.230630 132.317820 331.995855 312.349865
100.824521 17.762044 79.746276 126.441875 132.937828 331.959579 312.293127
101.777973 29.770465 80.537389 127.652733 133.558099 331.920159 312.235331
102.731490 41.630442 81.403773 128.863202 134.178641 331.877613 312.176507
103.685077 53.421615 82.344463 130.073276 134.799457 331.831962 312.116686
104.638734 65.217535 83.358494 131.282949 135.420551 331.783227 312.055896
105.592460 77.082748 84.444905 132.492209 136.041922 331.731430 311.994166
106.546250 89.070814 85.602737 133.701043 136.663567 331.676594 311.931524
107.500097 101.223207 86.831016 134.909434 137.285483 331.618745 311.867997
108.453991 113.569175 88.128734 136.117363 137.907661 331.557911 311.803615
109.407921 126.126702 89.494819 137.324810 138.530095 331.494121 311.738405
110.361878 138.904566 90.928094 138.531753 139.152778 331.427410 311.672397
111.315852 151.905256 92.427236 139.738172 139.775703 331.357815 311.605624
112.269839 165.128171 93.990721 140.944048 140.398866 331.285382 311.538122
113.223837 178.572237 95.616772 142.149363 141.022267 331.210158 311.469929
114.177851 192.236989 97.303300 143.354104 141.645907 331.132199 311.401088
115.131890 206.121346 99.047850 144.558257 142.269790 331.051560 311.331641
116.085965 220.219776 100.847553 145.761814 142.893923 330.968302 311.261632
117.040092 234.516270 102.699092 146.964762 143.518310 330.882482 311.191103
117.994288 248.977475 104.598687 148.167091 144.142955 330.794155 311.120089
118.948567 263.547243 106.542101 149.368785 144.767858 330.703371 311.048621
119.902947 278.145346 108.524677 150.569830 145.393018 330.610176 310.976727
120.857445 292.672544 110.541401 151.770215 146.018433 330.514615 310.904428
121.812082 307.022240 112.586991 152.969929 146.644106 330.416735 310.831752
122.766881 321.096123 114.656004 154.168971 147.270042 330.316587 310.758726
123.721871 334.819257 116.742960 155.367343 147.896255 330.214229 310.685386
124.677079 348.150233 118.842454 156.565051 148.522758 330.109727 310.611768
125.632532 1.084377 120.949275 157.762103 149.149569 330.003149 310.537916
126.588255 13.650707 123.058506 158.958503 149.776703 329.894568 310.463872
127.544265 25.905051 125.165598 160.154257 150.404173 329.784057 310.389676
128.500579 37.921827 127.266435 161.349363 151.031991 329.671691 310.315371
129.457208 49.786179 129.357368 162.543817 151.660163 329.557548 310.240997
130.414157 61.587194 131.435205 163.737615 152.288696 329.441705 310.166592
131.371432 73.412183 133.497221 164.930746 152.917593 329.324241 310.092194
132.329032 85.341721 135.541148 166.123197 153.546855 329.205235 310.017840
133.286954 97.445114 137.565125 167.314954 154.176479 329.084768 309.943566
134.245190 109.776230 139.567657 168.505998 154.806463 328.962922 309.869407
135.203733 122.369996 141.547581 169.696307 155.436802 328.839783 309.795398
136.162571 135.240270 143.504015 170.885860 156.067488 328.715437 309.721575
137.121694 148.379993 145.436322 172.074632 156.698519 328.589976 309.647975
138.081091 161.764290 147.344072 173.262598 157.329888 328.463493 309.574637
139.040756 175.356453 149.227001 174.449736 157.961596 328.336090 309.501604
140.000684 189.115629 151.084988 175.636024 158.593645 328.207869 309.428922
140.960878 203.004185 152.918017 176.821440 159.226036 328.078937 309.356637
141.921338 216.992543 154.726158 178.005962 159.858776 327.949400 309.284795
142.882071 231.059994 156.509538 179.189566 160.491868 327.819362 309.213438
143.843080 245.191279 158.268326 180.372228 161.125312 327.688922 309.142605
144.804373 259.370045 160.002717 181.553920 161.759109 327.558175 309.072329
145.765956 273.571320 161.712915 182.734611 162.393256 327.427208 309.002637
146.727837 287.755647 163.399129 183.914276 163.027749 327.296108 308.933555
147.690030 301.867384 165.061561 185.092891 163.662588 327.164958 308.865106
148.652552 315.838601 166.700403 186.270436 164.297777 327.033846 308.797317
149.615428 329.598119 168.315827 187.446902 164.933324 326.902859 308.730217
150.578684 343.083240 169.907978 188.622284 165.569242 326.772092 308.663841
151.542351 356.250676 171.476969 189.796581 166.205547 326.641643 308.598223
152.506455 9.083746 173.022870 190.969794 166.842256 326.511608 308.533403
153.471023 21.594643 174.545701 192.141922 167.479386 326.382089 308.469418
154.436076 33.822390 176.045426 193.312963 168.116949 326.253181 308.406305
155.401630 45.828059 177.521944 194.482910 168.754956 326.124983 308.344096
156.367697 57.688852 178.975089 195.651755 169.393416 325.997588 308.282826
157.334285 69.492104 180.404619 196.819484 170.032333 325.871091 308.222525
158.301400 81.329536 181.810210 197.986082 170.671712 325.745584 308.163222
159.269042 93.291658 183.191453 199.151530 171.311552 325.621158 308.104945
160.237210 105.461917 184.547844 200.315806 171.951854 325.497902 308.047720
161.205898 117.910331 185.878775 201.478887 172.592614 325.375905 307.991573
162.175098 130.686725 187.183525 202.640745 173.233829 325.255254 307.936529
163.144801 143.814403 188.461253 203.801350 173.875495 325.136040 307.882614
164.114995 157.285869 189.710983 204.960671 174.517609 325.018351 307.829856
165.085670 171.062640 190.931595 206.118675 175.160168 324.902279 307.778284
166.056816 185.080615 192.121811 207.275327 175.803174 324.787918 307.727931
167.028428 199.260730 193.280178 208.430594 176.446630 324.675363 307.678831
168.000498 213.522352 194.405052 209.584434 177.090540 324.564706 307.631018
168.973021 227.795418 195.494575 210.736805 177.734906 324.456035 307.584523
169.945991 242.027764 196.546658 211.887657 178.379727 324.349429 307.539370
170.919402 256.186162 197.558957 213.036936 179.025001 324.244961 307.495579
171.893248 270.251895 198.528856 214.184586 179.670722 324.142694 307.453164
172.867526 284.213301 199.453440 215.330548 180.316884 324.042689 307.412135
173.842237 298.058110 200.329476 216.474769 180.963485 323.944999 307.372502
174.817389 311.767985 201.153394 217.617197 181.610524 323.849681 307.334275
175.792997 325.316776 201.921260 218.757789 182.258007 323.756790 307.297468
176.769079 338.672825 202.628755 219.896507 182.905944 323.666382 307.262098
177.745660 351.804455 203.271164 221.033317 183.554348 323.578517 307.228182
178.722765 4.686924 203.843363 222.168190 184.203235 323.493253 307.195743
179.700419 17.308847 204.339821 223.301096 184.852622 323.410648 307.164800
180.678646 29.676617 204.754624 224.432005 185.502523 323.330756 307.135374
181.657465 41.816211 205.081517 225.560885 186.152951 323.253631 307.107482
182.636891 53.772595 205.313991 226.687698 186.803915 323.179322 307.081140
183.616936 65.607425 205.445404 227.812404 187.455423 323.107876 307.056361
184.597607 77.395707 205.469171 228.934958 188.107479 323.039335 307.033157
185.578910 89.221859 205.379014 230.055312 188.760087 322.973741 307.011538
186.560846 101.175211 205.169308 231.173413 189.413248 322.911131 306.991512
187.543412 113.344699 204.835510 232.289207 190.066960 322.851542 306.973088
188.526606 125.812333 204.374701 233.402634 190.721224 322.795008 306.956272
189.510422 138.645208 203.786204 234.513632 191.376036 322.741563 306.941073
190.494850 151.886364 203.072279 235.622133 192.031395 322.691241 306.927496
191.479882 165.545856 202.238824 236.728069 192.687299 322.644074 306.915554
192.465507 179.594568 201.296022 237.831365 193.343748 322.600099 306.905257
193.451715 193.963889 200.258817 238.931942 194.000739 322.559353 306.896622
194.438495 208.553404 199.147103 240.029714 194.658257 322.521871 306.889665
195.425834 223.245926 197.985529 241.124585 195.316292 322.487687 306.884400
196.413716 237.925826 196.802826 242.216445 195.974899 322.456825 306.880835
197.402122 252.495047 195.630663 243.305174 196.634085 322.429300 306.878975
198.391032 266.882437 194.502105 244.390641 197.293820 322.405121 306.878813
199.380428 281.045269 193.449836 245.472707 197.954083 322.384288 306.880342
200.370296 294.964709 192.504364 246.551235 198.614863 322.366799 306.883553
201.360631 308.638276 191.692414 247.626086 199.276159 322.352651 306.888438
202.351435 322.072149 191.035727 248.697127 199.937971 322.341846 306.894993
203.342715 335.275211 190.550323 249.764226 200.600308 322.334383 306.903216
204.334485 348.255672 190.246286 250.827255 201.263179 322.330265 306.913108
205.326763 1.020327 190.127983 251.886084 201.926599 322.329497 306.924673
206.319567 13.575928 190.194643 252.940584 202.590582 322.332082 306.937913
207.312917 25.931852 190.441138 253.990623 203.255142 322.338022 306.952831
208.306829 38.103180 190.858888 255.036063 203.920292 322.347317 306.969429
209.301319 50.113475 191.436772 256.076762 204.586043 322.359965 306.987706
210.296397 61.996754 192.161985 257.112569 205.252402 322.375961 307.007659
211.292073 73.798465 193.020788 258.143328 205.919376 322.395299 307.029283
212.288353 85.575445 193.999145 259.168874 206.586968 322.417970 307.052574
213.285238 97.394913 195.083222 260.189034 207.255181 322.443964 307.077523
214.282730 109.332470 196.259757 261.203627 207.924016 322.473268 307.104123
215.280828 121.468933 197.516322 262.212464 208.593471 322.505870 307.132365
216.279527 133.885686 198.841484 263.215349 209.263547 322.541759 307.162240
217.278825 146.658119 200.224889 264.212075 209.934243 322.580920 307.193743
218.278714 159.846950 201.657279 265.202427 210.605559 322.623345 307.226865
219.279189 173.487810 203.130472 266.186181 211.277494 322.669022 307.261604
220.280240 187.580633 204.637306 267.163101 211.950052 322.717946 307.297959
221.281859 202.081768 206.171565 268.132936 212.623236 322.770112 307.335930
222.284032 216.902546 207.727895 269.095416 213.297048 322.825514 307.375520
223.286741 231.917139 209.301713 270.050247 213.971490 322.884143 307.416728
224.289960 246.979434 210.889115 270.997108 214.646555 322.945982 307.459545
225.293657 261.944758 212.486800 271.935645 215.322231 323.011006 307.503956
226.297798 276.690034 214.091990 272.865485 215.998504 323.079181 307.549940
227.302353 291.126915 215.702369 273.786231 216.675360 323.150469 307.597473
228.307297 305.205871 217.316021 274.697477 217.352789 323.224837 307.646534
229.312618 318.912582 218.931376 275.598808 218.030787 323.302250 307.697104
230.318309 332.259834 220.547166 276.489799 218.709358 323.382681 307.749170
231.324374 345.278130 222.162374 277.370019 219.388510 323.466104 307.802721
232.330817 358.007248 223.776198 278.239023 220.068254 323.552496 307.857749
233.337649 10.489877 225.388019 279.096352 220.748600 323.641832 307.914246
234.344881 22.767598 226.997373 279.941532 221.429563 323.734090 307.972203
235.352522 34.879035 228.603925 280.774073 222.111153 323.829247 308.031612
236.360582 46.859745 230.207446 281.593463 222.793381 323.927276 308.092461
237.369070 58.743364 231.807803 282.399171 223.476254 324.028152 308.154739
238.377992 70.563528 233.404935 283.190644 224.159779 324.131845 308.218432
239.387351 82.356099 234.998849 283.967308 224.843960 324.238326 308.283523
240.397151 94.161298 236.589604 284.728563 225.528799 324.347566 308.349996
241.407392 106.025379 238.177304 285.473786 226.214298 324.459533 308.417835
242.418073 118.001545 239.762092 286.202330 226.900458 324.574196 308.487020
243.429193 130.149773 241.344140 286.913522 227.587278 324.691526 308.557535
244.440751 142.535235 242.923647 287.606665 228.274759 324.811494 308.629364
245.452742 155.224903 244.500834 288.281033 228.962902 324.934072 308.702492
246.465165 168.281923 246.075952 288.935874 229.651707 325.059236 308.776906
247.478015 181.757505 247.649274 289.570407 230.341179 325.186962 308.852596
248.491288 195.680568 249.220995 290.183822 231.031319 325.317232 308.929553
249.504977 210.046378 250.791390 290.775272 231.722133 325.450027 309.007772
250.519070 224.806878 252.360734 291.343868 232.413622 325.585327 309.087244
251.533545 239.866656 253.929282 291.888676 233.105782 325.723111 309.167960
252.548372 255.088423 255.497272 292.408707 233.798605 325.863346 309.249901
253.563511 270.309392 257.064928 292.902922 234.492073 326.005995 309.333043
254.578918 285.365520 258.632456 293.370236 235.186166 326.151012 309.417355
255.594551 300.116548 260.200049 293.809532 235.880866 326.298352 309.502806
256.610379 314.464202 261.767889 294.219677 236.576162 326.447973 309.589369
257.626380 328.359267 263.336143 294.599526 237.272050 326.599836 309.677022
258.642540 341.798149 264.904958 294.947940 237.968534 326.753910 309.765750
259.658857 354.812819 266.474454 295.263784 238.665621 326.910166 309.855538
260.675328 7.458572 268.044717 295.545934 239.363321 327.068577 309.946374
261.691955 19.802763 269.615786 295.793290 240.061644 327.229114 310.038245
262.708740 31.916000 271.187649 296.004779 240.760600 327.391750 310.131136
263.725687 43.866060 272.760234 296.179369 241.460198 327.556456 310.225033
264.742797 55.714231 274.333392 296.316082 242.160444 327.723202 310.319919
265.760071 67.513610 275.906893 296.414008 242.861344 327.891957 310.415776
266.777511 79.308966 277.480407 296.472322 243.562901 328.062690 310.512584
267.795116 91.137811 279.053489 296.490305 244.265119 328.235367 310.610323
268.812887 103.032428 280.625562 296.467362 244.967999 328.409956 310.708971
269.830821 115.022506 282.195893 296.403043 245.671541 328.586424 310.808506
270.848920 127.138017 283.763571 296.297068 246.375746 328.764740 310.908908
271.867181 139.411836 285.327475 296.149345 247.080615 328.944873 311.010155
272.885605 151.881581 286.886243 295.960002 247.786149 329.126795 311.112231
273.904194 164.590069 288.438230 295.729400 248.492349 329.310481 311.215118
274.922948 177.583806 289.981463 295.458158 249.199221 329.495906 311.318802
275.941868 190.908957 291.513588 295.147174 249.906767 329.683049 311.423270
276.960953 204.604401 293.031808 294.797634 250.614992 329.871893 311.528512
277.980201 218.691917 294.532818 294.411024 251.323898 330.062417 311.634518
278.999601 233.164468 296.012722 293.989136 252.033487 330.254603 311.741276
280.019134 247.975105 297.466945 293.534063 252.743750 330.448424 311.848770
281.038770 263.030700 298.890146 293.048195 253.454674 330.643849 311.956975
282.058469 278.195355 300.276118 292.534218 254.166239 330.840838 312.065863
283.078184 293.306143 301.617699 291.995108 254.878421 331.039349 312.175400
284.097872 308.198691 302.906685 291.434127 255.591200 331.239339 312.285555
285.117495 322.734701 304.133758 290.854811 256.304562 331.440769 312.396300
286.137026 336.822118 305.288430 290.260945 257.018503 331.643609 312.507615
287.156448 350.422610 306.359031 289.656524 257.733025 331.847830 312.619482
288.175749 3.547171 307.332748 289.045709 258.448134 332.053409 312.731889
289.194923 16.244578 308.195751 288.432764 259.163838 332.260322 312.844822
290.213965 28.587852 308.933428 287.821997 259.880143 332.468543 312.958265
291.232869 40.662103 309.530764 287.217701 260.597057 332.678047 313.072202
292.251632 52.555058 309.972892 286.624092 261.314583 332.888807 313.186616
293.270251 64.350309 310.245832 286.045252 262.032726 333.100796 313.301487
294.288723 76.122753 310.337428 285.485080 262.751489 333.313985 313.416795
295.307043 87.935690 310.238467 284.947241 263.470872 333.528344 313.532519
296.325209 99.839295 309.943908 284.435132 264.190877 333.743845 313.648635
297.343220 111.870371 309.454129 283.951850 264.911503 333.960457 313.765122
298.361075 124.053483 308.776022 283.500170 265.632751 334.178152 313.881957
299.378774 136.403481 307.923744 283.082528 266.354621 334.396902 313.999118
300.396320 148.929251 306.918920 282.701018 267.077115 334.616682 314.116586
301.413719 161.638135 305.790131 282.357388 267.800235 334.837469 314.234343
302.430976 174.540153 304.571628 282.053048 268.523986 335.059243 314.352374
303.448099 187.650952 303.301362 281.789083 269.248372 335.281987 314.470666
304.465095 200.992403 302.018568 281.566266 269.973397 335.505683 314.589206
305.481970 214.590020 300.761247 281.385081 270.699066 335.730318 314.707985
306.498724 228.466776 299.563919 281.245737 271.425380 335.955873 314.826990
307.515352 242.633592 298.455925 281.148201 272.152333 336.182331 314.946204
308.531839 257.077843 297.460446 281.092213 272.879915 336.409664 315.065608
309.548158 271.752745 296.594227 281.077323 273.608109 336.637844 315.185176
310.564276 286.571938 295.867897 281.102913 274.336890 336.866833 315.304877
311.580152 301.413634 295.286693 281.168235 275.066236 337.096594 315.424680
312.595750 316.136071 294.851410 281.272445 275.796123 337.327091 315.544556
313.611033 330.600966 294.559396 281.414625 276.526539 337.558294 315.664483
314.625976 344.697324 294.405502 281.593813 277.257475 337.790176 315.784442
315.640560 358.357718 294.382897 281.809013 277.988931 338.022717 315.904370
316.654768 11.563308 294.483737 282.059204 278.720909 338.255895 316.024218
317.668591 24.339018 294.699690 282.343352 279.453413 338.489692 316.144166
318.682017 36.743153 295.022317 282.660408 280.186446 338.724086 316.264092
319.695039 48.855663 295.443351 283.009322 280.920009 338.959054 316.383967
320.707647 60.767605 295.954876 283.389043 281.654102 339.194571 316.503772
321.719836 72.572704 296.549448 283.798528 282.388727 339.430612 316.623490
322.731598 84.360842 297.220150 284.236742 283.123880 339.667152 316.743099
323.742928 96.212976 297.960625 284.702667 283.859562 339.904165 316.862579
324.753822 108.197031 298.765071 285.195306 284.595769 340.141624 316.981908
325.764279 120.364669 299.628228 285.713682 285.332502 340.379503 317.101064
326.774298 132.749184 300.545351 286.256842 286.069757 340.617778 317.220024
327.783884 145.365102 301.512173 286.823861 286.807537 340.856425 317.338771
328.793044 158.210035 302.524873 287.413839 287.545842 341.095424 317.457284
329.801789 171.269013 303.580039 288.025905 288.284676 341.334758 317.575550
330.810133 184.520709 304.674630 288.659213 289.024046 341.574412 317.693556
331.818092 197.944227 305.805941 289.312942 289.763956 341.814374 317.811291
332.825682 211.524613 306.971566 289.986294 290.504411 342.054631 317.928744
333.832914 225.255360 308.169374 290.678491 291.245413 342.295171 318.045904
334.839796 239.136886 309.397471 291.388771 291.986958 342.535977 318.162756
335.846325 253.170957 310.654181 292.116393 292.729037 342.777029 318.279282
336.852492 267.352117 311.938020 292.860631 293.471632 343.018300 318.395457
337.858279 281.658251 313.247677 293.620780 294.214721 343.259761 318.511253
338.863661 296.043283 314.582002 294.396158 294.958281 343.501380 318.626643
339.868611 310.435256 315.939991 295.186108 295.702285 343.743125 318.741595
340.873102 324.741973 317.320774 295.990010 296.446713 343.984966 318.856086
341.877109 338.863814 318.723610 296.807276 297.191548 344.226880 318.970095
342.880611 352.710240 320.147871 297.637356 297.936781 344.468846 319.083605
343.883591 6.214850 321.593034 298.479733 298.682406 344.710838 319.196604
344.886036 19.344754 323.058667 299.333923 299.428420 344.952792 319.309080
345.887933 32.102831 324.544424 300.199467 300.174819 345.194729 319.421019
346.889269 44.524121 326.050032 301.075933 300.921602 345.436703 319.532405
347.890034 56.668925 327.575287 301.962908 301.668763 345.678640 319.643221
348.890216 68.614940 329.120047 302.860000 302.416298 345.920505 319.753448
349.889808 80.449852 330.684224 303.766836 303.164200 346.162275 319.863066
350.888800 92.264843 332.267785 304.683058 303.912463 346.403925 319.972053
351.887187 104.148871 333.870744 305.608327 304.661083 346.645432 320.080390
352.884966 116.183354 335.493156 306.542319 305.410053 346.886771 320.188055
353.882134 128.436979 337.135117 307.484728 306.159370 347.127920 320.295028
354.878694 140.960700 338.796757 308.435260 306.909030 347.368855 320.401288
355.874652 153.783502 340.478238 309.393639 307.659033 347.609558 320.506819
356.870019 166.909949 342.179747 310.359602 308.409379 347.850012 320.611606
357.864814 180.320694 343.901494 311.332900 309.160074 348.090201 320.715636
358.859056 193.976653 345.643702 312.313296 309.911122 348.330116 320.818900
359.852771 207.826443 347.406599 313.300561 310.662531 348.569746 320.921390
0.845982 221.815389 349.190409 314.294468 311.414304 348.809081 321.023097
1.838709 235.893561 350.995335 315.294795 312.166437 349.048109 321.124008
2.830963 250.020620 352.821548 316.301314 312.918923 349.286810 321.224107
3.822751 264.166360 354.669175 317.313797 313.671744 349.525159 321.323371
4.814067 278.307362 356.538279 318.332017 314.424877 349.763130 321.421775
5.804904 292.421380 358.428847 319.355745 315.178297 350.000692 321.519292
6.795247 306.481629 0.340766 320.384763 315.931976 350.237814 321.615895
7.785083 320.453106 2.273805 321.418860 316.685888 350.474468 321.711560
8.774399 334.292415 4.227585 322.457836 317.440012 350.710629 321.806267
9.763180 347.951438 6.201545 323.501504 318.194331 350.946276 321.900000
10.751416 1.383911 8.194910 324.549691 318.948829 351.181390 321.992747
11.739096 14.553009 10.206643 325.602235 319.703497 351.415953 322.084497
12.726210 27.437896 12.235412 326.658981 320.458323 351.649949 322.175238
13.712746 40.037784 14.279552 327.719788 321.213297 351.883358 322.264958
14.698692 52.373066 16.336937 328.784517 321.968408 352.116158 322.353642
15.684038 64.483975 18.405080 329.853040 322.723644 352.348326 322.441272
16.668771 76.427591 20.481021 330.925231 323.478993 352.579839 322.527832
17.652882 88.274023 22.561307 332.000974 324.234442 352.810671 322.613303
18.636362 100.102263 24.641995 333.080156 324.989980 353.040796 322.697665
19.619206 111.995871 26.718667 334.162673 325.745596 353.270190 322.780899
20.601409 124.038372 28.786462 335.248425 326.501279 353.498829 322.862988
21.582971 136.308093 30.840136 336.337319 327.257022 353.726689 322.943914
22.563895 148.872279 32.874148 337.429267 328.012819 353.953749 323.023661
23.544189 161.780617 34.882757 338.524192 328.768666 354.179989 323.102216
24.523866 175.058835 36.860145 339.622020 329.524563 354.405395 323.179569
25.502947 188.703703 38.800534 340.722687 330.280513 354.629951 323.255711
26.481456 202.681132 40.698308 341.826134 331.036521 354.853649 323.330637
27.459425 216.928835 42.548114 342.932304 331.792594 355.076479 323.404342
28.436883 231.363843 44.344946 344.041139 332.548731 355.298428 323.476819
29.413854 245.893497 46.084205 345.152573 333.304928 355.519479 323.548057
30.390358 260.427203 47.761727 346.266534 334.061168 355.739610 323.618038
31.366404 274.886020 49.373794 347.382942 334.817429 355.958791 323.686739
32.341996 289.208175 50.917123 348.501709 335.573682 356.176990 323.754135
33.317137 303.350192 52.388836 349.622749 336.329896 356.394174 323.820202
34.291823 317.284638 53.786419 350.745977 337.086043 356.610315 323.884918
35.266054 330.996123 55.107676 351.871314 337.842095 356.825385 323.948268
36.239829 344.477162 56.350676 352.998683 338.598030 357.039361 324.010239
37.213146 357.725029 57.513710 354.128015 339.353828 357.252222 324.070821
38.186003 10.740148 58.595245 355.259243 340.109468 357.463949 324.130006
39.158394 23.526033 59.593896 356.392305 340.864933 357.674521 324.187788
40.130315 36.090398 60.508403 357.527140 341.620206 357.883918 324.244156
41.101757 48.446893 61.337620 358.663692 342.375266 358.092116 324.299103
42.072711 60.616905 62.080526 359.801904 343.130095 358.299090 324.352616
43.043164 72.630994 62.736233 0.941722 343.884672 358.504814 324.404681
44.013108 84.529708 63.304022 2.083096 344.638978 358.709260 324.455287
44.982532 96.363663 63.783387 3.225977 345.392993 358.912401 324.504417
45.951427 108.192855 64.174083 4.370320 346.146698 359.114207 324.552058
46.919787 120.085213 64.476199 5.516085 346.900076 359.314651 324.598197
47.887609 132.114276 64.690227 6.663233 347.653113 359.513708 324.642822
48.854892 144.355841 64.817149 7.811733 348.405795 359.711353 324.685922
49.821640 156.883322 64.858520 8.961554 349.158113 359.907563 324.727489
50.787860 169.761587 64.816562 10.112675 349.910061 0.102317 324.767517
51.753565 183.039302 64.694241 11.265078 350.661634 0.295597 324.806002
52.718776 196.740319 64.495352 12.418751 351.412834 0.487390 324.842945
53.683519 210.855506 64.224565 13.573688 352.163665 0.677682 324.878347
54.647824 225.337294 63.887470 14.729885 352.914129 0.866461 324.912209
55.611721 240.099624 63.490570 15.887334 353.664224 1.053711 324.944531
56.575238 255.025251 63.041256 17.046022 354.413942 1.239408 324.975303
57.538397 269.980162 62.547730 18.205927 355.163262 1.423522 325.004512
58.501214 284.832098 62.018902 19.367019 355.912156 1.606019 325.032138
59.463701 299.468183 61.464249 20.529264 356.660591 1.786861 325.058164
60.425869 313.807004 60.893640 21.692627 357.408535 1.966014 325.082574
61.387729 327.802872 60.317149 22.857076 358.155958 2.143446 325.105357
62.349291 341.442973 59.744845 24.022580 358.902829 2.319130 325.126509
63.310564 354.740042 59.186585 25.189112 359.649125 2.493043 325.146028
64.271556 7.723553 58.651823 26.356645 0.394821 2.665161 325.163915
65.232272 20.431665 58.149432 27.525152 1.139890 2.835461 325.180171
66.192711 32.905123 57.687561 28.694609 1.884308 3.003917 325.194797
67.152873 45.183470 57.273529 29.864987 2.628049 3.170503 325.207792
68.112751 57.303427 56.913748 31.036260 3.371085 3.335191 325.219155
69.072339 69.299012 56.613696 32.208400 4.113388 3.497950 325.228882
70.031628 81.202919 56.377913 33.381382 4.854929 3.658751 325.236971
70.990607 93.048621 56.210031 34.555179 5.595680 3.817559 325.243416
71.949267 104.872688 56.112832 35.729768 6.335616 3.974345 325.248215
72.907601 116.716903 56.088315 36.905127 7.074709 4.129076 325.251364
73.865602 128.629767 56.137779 38.081238 7.812937 4.281722 325.252862
74.823265 140.667091 56.261916 39.258085 8.550279 4.432255 325.252710
75.780590 152.891368 56.460901 40.435657 9.286716 4.580647 325.250909
76.737580 165.369609 56.734477 41.613946 10.022236 4.726875 325.247466
77.694241 178.169263 57.082044 42.792950 10.756826 4.870917 325.242387
78.650586 191.351821 57.502738 43.972669 11.490479 5.012752 325.235683
79.606632 204.963899 57.995494 45.153111 12.223194 5.152365 325.227367
80.562400 219.026174 58.559117 46.334286 12.954968 5.289740 325.217454
81.517918 233.521715 59.192323 47.516207 13.685800 5.424859 325.205955
82.473211 248.386945 59.893788 48.698884 14.415684 5.557702 325.192881
83.428305 263.509759 60.662178 49.882322 15.144607 5.688241 325.178233
84.383221 278.738848 61.496178 51.066520 15.872545 5.816439 325.162009
85.337979 293.904649 62.394517 52.251472 16.599466 5.942259 325.144201
86.292598 308.846807 63.355988 53.437170 17.325337 6.065659 325.124806
87.247099 323.439133 64.379467 54.623606 18.050123 6.186606 325.103824
88.201503 337.604256 65.463918 55.810776 18.773791 6.305068 325.081262
89.155832 351.315435 66.608397 56.998677 19.496311 6.421019 325.057134
90.110103 4.588441 67.812051 58.187305 20.217652 6.534434 325.031455
91.064331 17.468749 69.074108 59.376654 20.937783 6.645290 325.004243
92.018524 30.018511 70.393869 60.566717 21.656671 6.753560 324.975513
92.972687 42.305842 71.770684 61.757484 22.374282 6.859216 324.945281
93.926821 54.397204 73.203940 62.948943 23.090578 6.962230 324.913562
94.880924 66.352758 74.693022 64.141082 23.805523 7.062571 324.880368
95.834989 78.224177 76.237292 65.333885 24.519078 7.160209 324.845712
96.789010 90.054447 77.836037 66.527338 25.231205 7.255110 324.809607
97.742977 101.879217 79.488434 67.721425 25.941867 7.347245 324.772065
98.696883 113.729293 81.193496 68.916135 26.651028 7.436582 324.733102
99.650719 125.633848 82.950018 70.111454 27.358651 7.523093 324.692731
100.604478 137.623838 84.756522 71.307373 28.064707 7.606749 324.650969
101.558156 149.735079 86.611203 72.503883 28.769165 7.687525 324.607837
102.511751 162.010407 88.511879 73.700983 29.472000 7.765400 324.563357
103.465264 174.500367 90.455952 74.898671 30.173191 7.840355 324.517552
104.418700 187.261880 92.440382 76.096951 30.872719 7.912372 324.470450
105.372070 200.354302 94.461679 77.295830 31.570570 7.981439 324.422081
106.325384 213.832342 96.515917 78.495318 32.266734 8.047544 324.372476
107.278660 227.735555 98.598783 79.695428 32.961200 8.110674 324.321665
108.231916 242.074968 100.705635 80.896173 33.653957 8.170817 324.269678
109.185170 256.819121 102.831591 82.097565 34.344991 8.227954 324.216538
110.138441 271.884143 104.971638 83.299611 35.034279 8.282063 324.162264
111.091747 287.134027 107.120747 84.502315 35.721792 8.333113 324.106868
112.045108 302.395621 109.273987 85.705680 36.407494 8.381073 324.050363
112.998548 317.486775 111.426644 86.909711 37.091348 8.425913 323.992764
113.952094 332.248759 113.574313 88.114415 37.773314 8.467611 323.934094
114.905777 346.571169 115.712959 89.319803 38.453355 8.506147 323.874380
115.859625 0.402050 117.838947 90.525883 39.131433 8.541508 323.813656
116.813663 13.743632 119.949113 91.732664 39.807506 8.573681 323.751959
117.767911 26.639426 122.040731 92.940150 40.481531 8.602654 323.689322
118.722381 39.158904 124.111504 94.148339 41.153461 8.628412 323.625779
119.677079 51.383877 126.159538 95.357228 41.823245 8.650940 323.561363
120.632008 63.398124 128.183310 96.566809 42.490832 8.670224 323.496104
121.587168 75.280287 130.181627 97.777073 43.156167 8.686247 323.430033
122.542555 87.099472 132.153582 98.988009 43.819197 8.698996 323.363180
123.498162 98.912966 134.098516 100.199604 44.479865 8.708456 323.295575
124.453983 110.765703 136.015972 101.411846 45.138119 8.714616 323.227247
125.410008 122.691292 137.905664 102.624723 45.793904 8.717466 323.158230
126.366230 134.714451 139.767439 103.838223 46.447170 8.716999 323.088555
127.322642 146.854598 141.601249 105.052337 47.097867 8.713212 323.018258
128.279238 159.130113 143.407125 106.267057 47.745950 8.706106 322.947376
129.236015 171.562555 145.185153 107.482378 48.391377 8.695686 322.875948
130.192971 184.179985 146.935457 108.698298 49.034111 8.681961 322.804018
131.150110 197.018479 148.658179 109.914818 49.674117 8.664943 322.731629
132.107435 210.121040 150.353466 111.131941 50.311363 8.644648 322.658826
133.064953 223.533194 152.021457 112.349671 50.945820 8.621094 322.585653
134.022672 237.294874 153.662267 113.568013 51.577458 8.594298 322.512152
134.980601 251.428758 155.275986 114.786970 52.206245 8.564275 322.438363
135.938750 265.926491 156.862659 116.006545 52.832147 8.531037 322.364321
136.897127 280.736218 158.422291 117.226737 53.455121 8.494592 322.290052
137.855745 295.756824 159.954831 118.447547 54.075121 8.454945 322.215583
138.814621 310.844365 161.460180 119.668974 54.692096 8.412104 322.140940
139.773778 325.832363 162.938181 120.891024 55.305992 8.366077 322.066151
140.733248 340.560927 164.388614 122.113709 55.916756 8.316884 321.991253
141.693065 354.904471 165.811191 123.337042 56.524331 8.264549 321.916288
142.653262 8.788676 167.205542 124.561036 57.128657 8.209099 321.841301
143.613869 22.193492 168.571204 125.785702 57.729668 8.150564 321.766336
144.574906 35.145248 169.907612 127.011043 58.327292 8.088976 321.691438
145.536388 47.703582 171.214089 128.237058 58.921452 8.024364 321.616646
146.498325 59.947977 172.489837 129.463742 59.512065 7.956758 321.541999
147.460719 71.966436 173.733934 130.691085 60.099047 7.886191 321.467536
148.423572 83.846932 174.945315 131.919076 60.682310 7.812695 321.393290
149.386880 95.671321 176.122771 133.147702 61.261766 7.736307 321.319300
150.350638 107.511145 177.264932 134.376948 61.837325 7.657065 321.245599
151.314840 119.424934 178.370255 135.606798 62.408896 7.575011 321.172223
152.279478 131.456863 179.437012 136.837238 62.976389 7.490191 321.099210
153.244545 143.636891 180.463273 138.068253 63.539716 7.402655 321.026596
154.210032 155.982525 181.446893 139.299829 64.098791 7.312458 320.954420
155.175933 168.502172 182.385496 140.531953 64.653528 7.219660 320.882725
156.142241 181.199686 183.276459 141.764617 65.203848 7.124327 320.811552
157.108954 194.079249 184.116893 142.997811 65.749674 7.026528 320.740947
158.076069 207.149414 184.903633 144.231529 66.290932 6.926339 320.670953
159.043582 220.425101 185.633222 145.465766 66.827548 6.823835 320.601615
160.011494 233.926549 186.301904 146.700515 67.359450 6.719092 320.532972
160.979801 247.674708 186.905617 147.935769 67.886565 6.612186 320.465064
161.948503 261.683231 187.440007 149.171518 68.408813 6.503189 320.397921
162.917597 275.948174 187.900437 150.407753 68.926114 6.392172 320.331571
163.887084 290.437782 188.282031 151.644461 69.438381 6.279202 320.266037
164.856970 305.085940 188.579727 152.881636 69.945522 6.164347 320.201341
165.827266 319.793150 188.788361 154.119273 70.447443 6.047678 320.137507
166.797993 334.437143 188.902787 155.357374 70.944046 5.929271 320.074563
167.769180 348.891379 188.918031 156.595947 71.435231 5.809206 320.012539
168.740859 3.045921 188.829491 157.835004 71.920890 5.687572 319.951474
169.713065 16.823975 188.633198 159.074558 72.400908 5.564457 319.891405
170.685825 30.189873 188.326128 160.314616 72.875163 5.439952 319.832368
171.659161 43.148323 187.906586 161.555180 73.343519 5.314146 319.774397
172.633089 55.737664 187.374639 162.796249 73.805833 5.187129 319.717521
173.607617 68.020578 186.732595 164.037814 74.261957 5.058989 319.661768
174.582750 80.074818 185.985479 165.279866 74.711737 4.929816 319.607164
175.558488 91.985219 185.141481 166.522390 75.155013 4.799699 319.553733
176.534829 103.837223 184.212293 167.765374 75.591626 4.668733 319.501499
177.511769 115.711702 183.213292 169.008802 76.021412 4.537011 319.450486
178.489304 127.680684 182.163484 170.252658 76.444204 4.404631 319.400717
179.467425 139.803840 181.085168 171.496927 76.859838 4.271692 319.352217
180.446125 152.125762 180.003304 172.741593 77.268146 4.138297 319.305010
181.425397 164.674420 178.944593 173.986641 77.668963 4.004553 319.259124
182.405232 177.461215 177.936366 175.232060 78.062125 3.870568 319.214585
183.385623 190.482983 177.005353 176.477836 78.447472 3.736456 319.171424
184.366561 203.725794 176.176492 177.723960 78.824846 3.602331 319.129670
185.348038 217.169839 175.471873 178.970419 79.194091 3.468310 319.089351
186.330044 230.794146 174.909926 180.217202 79.555054 3.334505 319.050495
187.312566 244.579764 174.504896 181.464294 79.907579 3.201026 319.013122
188.295591 258.510374 174.266620 182.711679 80.251507 3.067977 318.977249
189.279104 272.570052 174.200572 183.959338 80.586677 2.935457 318.942886
190.263094 286.738772 174.308135 185.207253 80.912924 2.803562 318.910041
191.247552 300.987096 174.587024 186.455408 81.230077 2.672382 318.878719
192.232476 315.271992 175.031820 187.703790 81.537965 2.542010 318.848927
193.217873 329.535728 175.634545 188.952396 81.836412 2.412538 318.820673
194.203760 343.709054 176.385259 190.201227 82.125236 2.284062 318.793972
195.190157 357.718470 177.272620 191.450289 82.404254 2.156679 318.768838
196.177093 11.495868 178.284417 192.699595 82.673270 2.030489 318.745292
197.164593 24.987972 179.408037 193.949153 82.932081 1.905589 318.723351
198.152683 38.163255 180.630865 195.198973 83.180472 1.782073 318.703032
199.141379 51.015136 181.940611 196.449057 83.418218 1.660032 318.684348
200.130697 63.561607 183.325571 197.699406 83.645085 1.539554 318.667307
201.120642 75.842247 184.774809 198.950015 83.860836 1.420724 318.651917
202.111220 87.913862 186.278278 200.200876 84.065229 1.303624 318.638184
203.102430 99.845672 187.826884 201.451982 84.258019 1.188335 318.626112
204.094271 111.714608 189.412505 202.703323 84.438966 1.074939 318.615706
205.086739 123.600844 191.027969 203.954889 84.607830 0.963515 318.606969
206.079830 135.583473 192.667012 205.206670 84.764373 0.854144 318.599907
207.073538 147.736128 194.324215 206.458659 84.908364 0.746906 318.594526
208.067857 160.122432 195.994930 207.710848 85.039577 0.641881 318.590832
209.062779 172.791360 197.675206 208.963228 85.157795 0.539150 318.588834
210.058297 185.772939 199.361710 210.215791 85.262813 0.438794 318.588540
211.054400 199.075026 201.051656 211.468526 85.354438 0.340894 318.589962
212.051077 212.682072 202.742731 212.721423 85.432490 0.245532 318.593111
213.048315 226.556629 204.433030 213.974471 85.496808 0.152783 318.597995
214.046093 240.643791 206.121004 215.227660 85.547241 0.062721 318.604620
215.044388 254.877918 207.805399 216.480974 85.583654 359.975407 318.612984
216.043174 269.190259 209.485221 217.734391 85.605924 359.890897 318.623081
217.042424 283.515799 211.159692 218.987891 85.613939 359.809239 318.634899
218.042113 297.797951 212.828224 220.241452 85.607602 359.730475 318.648425
219.042226 311.990516 214.490392 221.495058 85.586830 359.654647 318.663648
220.042755 326.057167 216.145908 222.748701 85.551554 359.581797 318.680560
221.043701 339.969401 217.794603 224.002378 85.501722 359.511966 318.699155
222.045072 353.704097 219.436406 225.256095 85.437293 359.445197 318.719433
223.046884 7.241710 221.071327 226.509858 85.358243 359.381535 318.741395
224.049154 20.565687 222.699438 227.763679 85.264559 359.321019 318.765041
225.051900 33.663226 224.320857 229.017568 85.156243 359.263687 318.790373
226.055137 46.527079 225.935661 230.271534 85.033311 359.209573 318.817387
227.058877 59.157861 227.544539 231.525582 84.895798 359.158706 318.846079
228.063130 71.566241 229.147016 232.779714 84.743762 359.111112 318.876439
229.067899 83.774565 230.743675 234.033931 84.577285 359.066811 318.908458
230.073187 95.817605 232.334740 235.288231 84.396481 359.025826 318.942125
231.078994 107.742372 233.920471 236.542611 84.201495 358.988173 318.977429
232.085318 119.607066 235.501133 237.797069 83.992512 358.953870 319.014359
233.092156 131.479255 237.076997 239.051603 83.769755 358.922936 319.052904
234.099505 143.433335 238.648332 240.306209 83.533487 358.895386 319.093056
235.107361 155.547179 240.215404 241.560886 83.284014 358.871239 319.134807
236.115719 167.897805 241.778472 242.815634 83.021689 358.850511 319.178150
237.124573 180.555789 243.337785 244.070452 82.746910 358.833221 319.223079
238.133917 193.578313 244.893578 245.325340 82.460122 358.819385 319.269592
239.143741 207.001088 246.446067 246.580298 82.161823 358.809023 319.317686
240.154035 220.830118 247.995447 247.835325 81.852559 358.802152 319.367358
241.164778 235.035200 249.541883 249.090413 81.532925 358.798783 319.418602
242.175947 249.547816 251.085504 250.345553 81.203559 358.798925 319.471409
243.187508 264.265866 252.626400 251.600723 80.865141 358.802573 319.525761
244.199421 279.066034 254.164614 252.855901 80.518386 358.809720 319.581636
245.211650 293.821552 255.700144 254.111059 80.164036 358.820349 319.639008
246.224159 308.420524 257.232937 255.366174 79.802862 358.834444 319.697852
247.236926 322.779474 258.762892 256.621232 79.435659 358.851988 319.758147
248.249935 336.848970 260.289842 257.876222 79.063236 358.872971 319.819877
249.263184 350.611489 261.813554 259.131146 78.686417 358.897381 319.883032
250.276673 4.074119 263.333708 260.386006 78.306034 358.925210 319.947601
251.290409 17.259366 264.849881 261.640808 77.922921 358.956449 320.013577
252.304401 30.196656 266.361532 262.895561 77.537913 358.991085 320.080949
253.318655 42.916003 267.867981 264.150269 77.151841 359.029104 320.149706
254.333180 55.444366 269.368388 265.404938 76.765531 359.070488 320.219835
255.347978 67.804612 270.861724 266.659570 76.379802 359.115218 320.291318
256.363054 80.016586 272.346746 267.914166 75.995467 359.163270 320.364138
257.378408 92.099661 273.821963 269.168727 75.613325 359.214621 320.438275
258.394041 104.075991 275.285598 270.423250 75.234170 359.269245 320.513709
259.409951 115.973783 276.735544 271.677736 74.858779 359.327119 320.590422
260.426137 127.829980 278.169313 272.932184 74.487919 359.388219 320.668395
261.442598 139.691984 279.583978 274.186594 74.122337 359.452522 320.747610
262.459332 151.618161 280.976109 275.440967 73.762765 359.520007 320.828053
263.476338 163.677016 282.341697 276.695306 73.409914 359.590653 320.909708
264.493614 175.944818 283.676071 277.949612 73.064470 359.664442 320.992563
265.511157 188.501370 284.973811 279.203890 72.727098 359.741357 321.076608
266.528964 201.423434 286.228651 280.458142 72.398436 359.821380 321.161831
267.547028 214.775331 287.433379 281.712371 72.079095 359.904497 321.248224
268.565340 228.596722 288.579741 282.966578 71.769658 359.990690 321.335776
269.583882 242.888797 289.658352 284.220757 71.470674 0.079940 321.424474
270.602627 257.602239 290.658632 285.474895 71.182660 0.172220 321.514299
271.621538 272.632381 291.568777 286.728970 70.906086 0.267497 321.605227
272.640570 287.827118 292.375802 287.982953 70.641383 0.365732 321.697227
273.659679 303.009162 293.065670 289.236813 70.388934 0.466881 321.790266
274.678823 318.007135 293.623557 290.490522 70.149075 0.570905 321.884316
275.697972 332.684592 294.034273 291.744059 69.922101 0.677766 321.979353
276.717108 346.957140 294.282903 292.997411 69.708257 0.787434 322.075361
277.736221 0.794476 294.355669 294.250572 69.507750 0.899880 322.172327
278.755307 14.210926 294.241061 295.503540 69.320738 1.015077 322.270239
279.774365 27.250808 293.931196 296.756312 69.147340 1.132997 322.369084
280.793395 39.973863 293.423318 298.008886 68.987639 1.253608 322.468847
281.812395 52.443552 292.721298 299.261258 68.841679 1.376877 322.569509
282.831365 64.719057 291.836873 300.513422 68.709476 1.502770 322.671053
283.850305 76.850775 290.790353 301.765374 68.591017 1.631251 322.773456
284.869212 88.878779 289.610507 303.017106 68.486267 1.762282 322.876697
285.888085 100.833689 288.333445 304.268613 68.395166 1.895826 322.980752
286.906922 112.739367 287.000509 305.519888 68.317640 2.031847 323.085599
287.925724 124.616844 285.655420 306.770926 68.253597 2.170310 323.191216
288.944490 136.488772 284.341113 308.021724 68.202934 2.311180 323.297584
289.963221 148.383706 283.096791 309.272279 68.165536 2.454428 323.404683
290.981921 160.339559 281.955646 310.522590 68.141279 2.600022 323.512496
292.000590 172.405725 280.943501 311.772657 68.130034 2.747936 323.621008
293.019233 184.643461 280.078422 313.022483 68.131662 2.898145 323.730205
294.037851 197.124143 279.371120 314.272069 68.146022 3.050623 323.840075
295.056447 209.924887 278.825904 315.521417 68.172966 3.205349 323.950604
296.075017 223.120885 278.441910 316.770527 68.212344 3.362298 324.061782
297.093556 236.773838 278.214384 318.019398 68.264001 3.521447 324.173593
298.112051 250.916593 278.135863 319.268022 68.327776 3.682769 324.286020
299.130479 265.536000 278.197184 320.516384 68.403503 3.846230 324.399041
300.148807 280.559011 278.388280 321.764460 68.491005 4.011792 324.512627
301.166992 295.849711 278.698791 323.012217 68.590097 4.179410 324.626746
302.184990 311.223819 279.118492 324.259623 68.700584 4.349041 324.741364
303.202761 326.480168 279.637586 325.506644 68.822267 4.520644 324.856454
304.220273 341.438879 280.246888 326.753256 68.954942 4.694185 324.971994
305.237505 355.971536 280.937913 327.999440 69.098399 4.869633 325.087969
306.254444 10.013819 281.702919 329.245181 69.252420 5.046962 325.204368
307.271078 23.560916 282.534895 330.490465 69.416783 5.226145 325.321178
308.287402 36.652713 283.427534 331.735279 69.591259 5.407153 325.438384
309.303409 49.356363 284.375192 332.979608 69.775614 5.589954 325.555968
310.319092 61.751036 285.372835 334.223437 69.969614 5.774514 325.673910
311.334447 73.916610 286.415993 335.466750 70.173026 5.960798 325.792189
312.349467 85.926246 287.500702 336.709531 70.385619 6.148770 325.910782
313.364150 97.842177 288.623461 337.951764 70.607165 6.338396 326.029665
314.378494 109.714060 289.781177 339.193435 70.837441 6.529640 326.148816
315.392497 121.579412 290.971131 340.434531 71.076231 6.722469 326.268213
316.406161 133.465802 292.190930 341.675041 71.323324 6.916851 326.387834
317.419490 145.394430 293.438479 342.914957 71.578517 7.112758 326.507661
318.432488 157.384593 294.711943 344.154271 71.841616 7.310160 326.627676
319.445163 169.458384 296.009724 345.392980 72.112432 7.509034 326.747863
320.457524 181.644856 297.330429 346.631082 72.390788 7.709357 326.868207
321.469581 193.982894 298.672853 347.868576 72.676513 7.911108 326.988698
322.481342 206.522144 300.035952 349.105461 72.969444 8.114266 327.109321
323.492814 219.321346 301.418830 350.341739 73.269426 8.318813 327.230066
324.504003 232.443504 302.820720 351.577406 73.576306 8.524726 327.350918
325.514907 245.947327 304.240967 352.812458 73.889939 8.731984 327.471861
326.525518 259.874776 305.679019 354.046885 74.210181 8.940559 327.592869
327.535822 274.235698 307.134410 355.280671 74.536889 9.150421 327.713885
328.545793 288.992700 308.606755 356.513793 74.869921 9.361534 327.834895
329.555399 304.052075 310.095738 357.746221 75.209134 9.573860 327.955937
330.564605 319.267499 311.601120 358.977924 75.554390 9.787362 328.076946
331.573380 334.459888 313.122725 0.208874 75.905550 10.002006 328.197884
332.581696 349.449082 314.660446 1.439045 76.262483 10.217766 328.318731
333.589534 4.086139 316.214233 2.668414 76.625056 10.434621 328.439475
334.596879 18.274737 317.784090 3.896962 76.993136 10.652548 328.560106
335.603717 31.976820 319.370063 5.124664 77.366585 10.871526 328.680612
336.610037 45.205297 320.972238 6.351499 77.745262 11.091530 328.800977
337.615828 58.010194 322.590733 7.577439 78.129026 11.312529 328.921181
338.621078 70.463932 324.225693 8.802459 78.517734 11.534494 329.041205
339.625781 82.648876 325.877292 10.026532 78.911248 11.757394 329.161025
340.629931 94.648068 327.545723 11.249634 79.309432 11.981198 329.280618
341.633522 106.538906 329.231199 12.471741 79.712155 12.205876 329.399964
342.636554 118.389180 330.933944 13.692832 80.119291 12.431399 329.519039
343.639028 130.254965 332.654190 14.912886 80.530720 12.657739 329.637824
344.640948 142.180089 334.392173 16.131887 80.946327 12.884872 329.756299
345.642320 154.197052 336.148123 17.349820 81.366003 13.112774 329.874447
346.643156 166.329287 337.922257 18.566674 81.789646 13.341424 329.992253
347.643468 178.594496 339.714768 19.782442 82.217162 13.570804 330.109703
348.643273 191.008594 341.525817 20.997116 82.648461 13.800898 330.226785
349.642585 203.589515 343.355514 22.210694 83.083462 14.031690 330.343488
350.641423 216.360051 345.203906 23.423174 83.522086 14.263165 330.459801
351.639801 229.348842 347.070954 24.634551 83.964261 14.495308 330.575710
352.637728 242.588813 348.956508 25.844821 84.409916 14.728101 330.691200
353.635211 256.112573 350.860289 27.053974 84.858980 14.961522 330.806253
354.632248 269.944732 352.781852 28.261997 85.311386 15.195547 330.920846
355.628831 284.091868 354.720559 29.468873 85.767065 15.430147 331.034954
356.624947 298.532011 356.675545 30.674578 86.225948 15.665291 331.148546
357.620575 313.206901 358.645659 31.879089 86.687969 15.900948 331.261596
358.615697 328.020941 0.629437 33.082378 87.153064 16.137089 331.374078
359.610292 342.849642 2.625081 34.284420 87.621174 16.373689 331.485973
0.604345 357.556933 4.630386 35.485193 88.092243 16.610729 331.597264
1.597842 12.016593 6.642698 36.684670 88.566212 16.848193 331.707944
2.590768 26.131059 8.658875 37.882825 89.043024 17.086063 331.817999
3.583111 39.842450 10.675252 39.079626 89.522612 17.324322 331.927419
4.574855 53.134492 12.687623 40.275038 90.004907 17.562944 332.036187
5.565987 66.027427 14.691236 41.469021 90.489835 17.801906 332.144282
6.556495 78.569299 16.680822 42.661535 90.977321 18.041177 332.251683
7.546368 90.826526 18.650633 43.852540 91.467292 18.280732 332.358369
8.535600 102.875466 20.594516 45.041998 91.959676 18.520542 332.464317
9.524186 114.795594 22.506007 46.229873 92.454404 18.760583 332.569507
10.512127 126.664262 24.378443 47.416129 92.951413 19.000829 332.673919
11.499425 138.552751 26.205091 48.600733 93.450640 19.241258 332.777536
12.486087 150.523362 27.979276 49.783655 93.952029 19.481851 332.880340
13.472123 162.627402 29.694511 50.964868 94.455527 19.722589 332.982317
14.457546 174.904074 31.344604 52.144345 94.961085 19.963456 333.083454
15.442375 187.380369 32.923752 53.322066 95.468661 20.204438 333.183741
16.426631 200.072018 34.426599 54.498012 95.978214 20.445525 333.283168
17.410336 212.985396 35.848282 55.672165 96.489711 20.686705 333.381726
18.393512 226.120009 37.184438 56.844508 97.003118 20.927966 333.479404
19.376182 239.470994 38.431200 58.015026 97.518406 21.169295 333.576189
20.358360 253.030883 39.585178 59.183698 98.035542 21.410671 333.672065
21.340058 266.790021 40.643433 60.350500 98.554497 21.652043 333.767010
22.321282 280.735281 41.603456 61.515407 99.075238 21.893379 333.861002
23.302031 294.847252 42.463147 62.678387 99.597735 22.134736 333.954013
24.282303 309.096617 43.220810 63.839409 100.121958 22.376063 334.046019
25.262093 323.440964 43.875160 64.998440 100.647880 22.617312 334.136995
26.241393 337.823507 44.425343 66.155447 101.175478 22.858459 334.226923
27.220200 352.174905 44.870978 67.310394 101.704732 23.099485 334.315788
28.198507 6.418561 45.212210 68.463248 102.235623 23.340375 334.403580
29.176309 20.478601 45.449775 69.613966 102.768132 23.581117 334.490288
30.153595 34.288795 45.585088 70.762502 103.302234 23.821693 334.575905
31.130355 47.800378 45.620324 71.908802 103.837900 24.062085 334.660416
32.106574 60.987193 45.558519 73.052803 104.375092 24.302270 334.743806
33.082237 73.847548 45.403653 74.194439 104.913772 24.542222 334.826056
34.057330 86.403085 45.160733 75.333637 105.453899 24.781914 334.907145
35.031842 98.695532 44.835838 76.470327 105.995429 25.021321 334.987053
36.005766 110.782330 44.436145 77.604436 106.538324 25.260415 335.065762
36.979098 122.731939 43.969905 78.735894 107.082546 25.499175 335.143254
37.951837 134.619286 43.446377 79.864629 107.628060 25.737577 335.219512
38.923988 146.521524 42.875713 80.990572 108.174834 25.975601 335.294523
39.895558 158.514029 42.268794 82.113654 108.722838 26.213230 335.368274
40.866558 170.666503 41.637024 83.233807 109.272048 26.450448 335.440755
41.837004 183.039062 40.992097 84.350964 109.822440 26.687241 335.511957
42.806914 195.678341 40.345732 85.465060 110.373995 26.923598 335.581873
43.776314 208.613874 39.709420 86.576031 110.926698 27.159506 335.650497
44.745227 221.855264 39.094164 87.683814 111.480534 27.394957 335.717823
45.713680 235.390850 38.510263 88.788346 112.035490 27.629938 335.783843
46.681698 249.188585 37.967118 89.889561 112.591555 27.864434 335.848544
47.649301 263.199498 37.473092 90.987392 113.148715 28.098424 335.911912
48.616505 277.363489 37.035421 92.081766 113.706953 28.331885 335.973925
49.583321 291.616396 36.660174 93.172608 114.266256 28.564789 336.034560
50.549759 305.896762 36.352259 94.259842 114.826610 28.797109 336.093794
51.515826 320.150722 36.115472 95.343390 115.388006 29.028820 336.151609
52.481530 334.334102 35.952570 96.423174 115.950439 29.259899 336.207987
53.446877 348.411780 35.865372 97.499111 116.513907 29.490328 336.262918
54.411874 2.355218 35.854867 98.571117 117.078409 29.720090 336.316395
55.376523 16.139553 35.921327 99.639098 117.643944 29.949171 336.368412
56.340826 29.741502 36.064426 100.702951 118.210510 30.177553 336.418964
57.304777 43.138963 36.283345 101.762563 118.778097 30.405219 336.468042
58.268368 56.312487 36.576879 102.817808 119.346692 30.632146 336.515638
59.231585 69.248202 36.943528 103.868545 119.916274 30.858309 336.561739
60.194415 81.941331 37.381581 104.914629 120.486822 31.083679 336.606329
61.156845 94.399340 37.889187 105.955902 121.058311 31.308228 336.649394
62.118863 106.643993 38.464419 106.992202 121.630715 31.531928 336.690919
63.080461 118.711961 39.105319 108.023362 122.204012 31.754754 336.730892
64.041635 130.654049 39.809943 109.049212 122.778179 31.976680 336.769301
65.002385 142.533287 40.576394 110.069575 123.353198 32.197685 336.806139
65.962714 154.422209 41.402846 111.084272 123.929050 32.417747 336.841399
66.922629 166.399452 42.287567 112.093120 124.505722 32.636849 336.875075
67.882139 178.545662 43.228930 113.095930 125.083201 32.854974 336.907166
68.841261 190.938479 44.225428 114.092509 125.661477 33.072107 336.937670
69.800012 203.646355 45.275681 115.082659 126.240543 33.288234 336.966588
70.758413 216.721130 46.378435 116.066178 126.820392 33.503344 336.993922
71.716490 230.189815 47.532570 117.042858 127.401022 33.717423 337.019671
72.674267 244.046939 48.737092 118.012485 127.982426 33.930456 337.043834
73.631768 258.249791 49.991126 118.974840 128.564599 34.142422 337.066405
74.589017 272.719384 51.293913 119.929695 129.147534 34.353298 337.087372
75.546031 287.349027 52.644801 120.876816 129.731220 34.563053 337.106720
76.502828 302.019776 54.043235 121.815965 130.315653 34.771658 337.124434
77.459426 316.618799 55.488750 122.746898 130.900827 34.979083 337.140500
78.415842 331.055081 56.980956 123.669366 131.486748 35.185301 337.154910
79.372095 345.268043 58.519519 124.583113 132.073420 35.390292 337.167660
80.328203 359.227938 60.104144 125.487870 132.660856 35.594038 337.178754
81.284181 12.929907 61.734540 126.383352 133.249064 35.796519 337.188194
82.240038 26.385006 63.410393 127.269255 133.838053 35.997717 337.195986
83.195778 39.611286 65.131326 128.145251 134.427825 36.197610 337.202131
84.151399 52.626952 66.896863 129.010989 135.018379 36.396173 337.206630
85.106895 65.446544 68.706378 129.866093 135.609707 36.593378 337.209483
86.062255 78.080228 70.559052 130.710162 136.201798 36.789193 337.210685
87.017468 90.535668 72.453820 131.542772 136.794639 36.983588 337.210234
87.972523 102.821579 74.389321 132.363476 137.388215 37.176530 337.208125
88.927407 114.951893 76.363846 133.171807 137.982510 37.367988 337.204358
89.882114 126.949543 78.375302 133.967276 138.577511 37.557932 337.198933
90.836639 138.849200 80.421170 134.749375 139.173205 37.746336 337.191852
91.790980 150.698596 82.498495 135.517574 139.769580 37.933175 337.183121
92.745139 162.558414 84.603884 136.271321 140.366630 38.118424 337.172747
93.699122 174.500812 86.733531 137.010045 140.964347 38.302063 337.160740
94.652937 186.606605 88.883268 137.733150 141.562726 38.484073 337.147112
95.606596 198.960883 91.048636 138.440017 142.161763 38.664434 337.131877
96.560112 211.646678 93.224979 139.130005 142.761458 38.843129 337.115048
97.513503 224.736147 95.407551 139.802447 143.361808 39.020142 337.096640
98.466789 238.279165 97.591634 140.456656 143.962812 39.195453 337.076667
99.419990 252.290256 99.772653 141.091917 144.564469 39.369041 337.055140
100.373125 266.736741 101.946217 141.707499 145.166773 39.540880 337.032064
101.326215 281.532973 104.108285 142.302647 145.769719 39.710939 337.007442
102.279279 296.545925 106.255195 142.876591 146.373299 39.879183 336.981271
103.232337 311.614155 108.383696 143.428547 146.977511 40.045577 336.953552
104.185416 326.575861 110.490970 143.957722 147.582358 40.210089 336.924288
105.138542 341.296424 112.574634 144.463305 148.187852 40.372692 336.893490
106.091744 355.686049 114.632719 144.944468 148.794008 40.533363 336.861175
107.045048 9.703684 116.663631 145.400359 149.400843 40.692081 336.827365
107.998475 23.349711 118.666115 145.830096 150.008372 40.848823 336.792079
108.952038 36.652972 120.639209 146.232766 150.616607 41.003563 336.755339
109.905742 49.657189 122.582199 146.607429 151.225552 41.156271 336.717161
110.859587 62.409820 124.494576 146.953117 151.835207 41.306916 336.677561
111.813569 74.954524 126.376002 147.268843 152.445570 41.455462 336.636554
112.767680 87.327279 128.226271 147.553606 153.056632 41.601874 336.594154
113.721910 99.555713 130.045275 147.806400 153.668387 41.746115 336.550376
114.676248 111.660948 131.832981 148.026220 154.280823 41.888150 336.505234
115.630686 123.661164 133.589407 148.212074 154.893934 42.027943 336.458748
116.585216 135.575976 135.314595 148.362997 155.507710 42.165464 336.410937
117.539833 147.430776 137.008597 148.478057 156.122145 42.300683 336.361824
118.494534 159.260324 138.671462 148.556373 156.737234 42.433571 336.311435
119.449320 171.111107 140.303214 148.597131 157.352973 42.564103 336.259797
120.404193 183.042217 141.903847 148.599596 157.969360 42.692255 336.206939
121.359158 195.124564 143.473313 148.563134 158.586395 42.818006 336.152894
122.314222 207.438214 145.011509 148.487231 159.204077 42.941334 336.097693
123.269394 220.067425 146.518271 148.371514 159.822407 43.062218 336.041369
124.224685 233.092744 147.993366 148.215772 160.441384 43.180637 335.983955
125.180107 246.579606 149.436484 148.019985 161.061007 43.296569 335.925481
126.135671 260.563638 150.847230 147.784343 161.681274 43.409988 335.865974
127.091390 275.034738 152.225118 147.509281 162.302179 43.520863 335.805458
128.047278 289.924777 153.569562 147.195494 162.923716 43.629160 335.743950
129.003351 305.105912 154.879878 146.843971 163.545879 43.734844 335.681469
129.959631 320.404978 156.155277 146.456006 164.168667 43.837878 335.618033
130.916148 335.632806 157.394857 146.033214 164.792088 43.938232 335.553668
131.872936 350.618892 158.597602 145.577523 165.416159 44.035882 335.488406
132.830031 5.238498 159.762359 145.091171 166.040901 44.130804 335.422286
133.787465 19.424114 160.887831 144.576685 166.666333 44.222979 335.355347
134.745262 33.161672 161.972557 144.036864 167.292475 44.312382 335.287629
135.703437 46.477548 163.014904 143.474759 167.919336 44.398985 335.219168
136.661997 59.423008 164.013053 142.893653 168.546921 44.482755 335.149997
137.620942 72.060434 164.964994 142.297030 169.175233 44.563660 335.080147
138.580268 84.453094 165.868516 141.688550 169.804267 44.641664 335.009649
139.539970 96.658648 166.721199 141.072006 170.434021 44.716733 334.938535
140.500039 108.725904 167.520410 140.451285 171.064488 44.788834 334.866836
141.460467 120.694220 168.263296 139.830322 171.695664 44.857936 334.794586
142.421245 132.594974 168.946788 139.213054 172.327544 44.924010 334.721821
143.382367 144.454506 169.567599 138.603371 172.960124 44.987030 334.648579
144.343827 156.297951 170.122239 138.005074 173.593401 45.046972 334.574899
145.305621 168.153283 170.607033 137.421825 174.227374 45.103816 334.500823
146.267747 180.054967 171.018150 136.857113 174.862042 45.157545 334.426395
147.230203 192.046635 171.351649 136.314219 175.497405 45.208144 334.351660
148.192991 204.182353 171.603542 135.796186 176.133464 45.255597 334.276664
149.156111 216.526050 171.769881 135.305794 176.770221 45.299895 334.201451
150.119566 229.148664 171.846868 134.845551 177.407676 45.341024 334.126067
151.083358 242.122451 171.831002 134.417674 178.045826 45.378971 334.050553
152.047489 255.511911 171.719255 134.024094 178.684671 45.413724 333.974950
153.011962 269.361202 171.509295 133.666455 179.324205 45.445267 333.899294
153.976779 283.679173 171.199736 133.346119 179.964420 45.473581 333.823616
154.941947 298.425367 170.790433 133.064181 180.605310 45.498644 333.747946
155.907476 313.502730 170.282796 132.821483 181.246870 45.520436 333.672311
156.873384 328.763155 169.680114 132.618623 181.889100 45.538941 333.596741
157.839702 344.028135 168.987869 132.455974 182.532013 45.554145 333.521275
158.806465 359.119540 168.213985 132.333694 183.175625 45.566044 333.445956
159.773713 13.889705 167.369009 132.251734 183.819961 45.574636 333.370830
160.741479 28.240731 166.466164 132.209853 184.465042 45.579916 333.295945
161.709790 42.129201 165.521253 132.207637 185.110885 45.581880 333.221345
162.678661 55.559240 164.552402 132.244522 185.757500 45.580518 333.147069
163.648099 68.569722 163.579622 132.319818 186.404891 45.575817 333.073153
164.618104 81.220692 162.624212 132.432733 187.053059 45.567766 332.999632
165.588674 93.581839 161.708048 132.582401 187.702001 45.556355 332.926539
166.559803 105.723992 160.852799 132.767893 188.351717 45.541576 332.853908
167.531485 117.713497 160.079155 132.988239 189.002201 45.523425 332.781776
168.503712 129.609042 159.406115 133.242437 189.653453 45.501901 332.710179
169.476477 141.460440 158.850408 133.529470 190.305470 45.477008 332.639154
170.449774 153.308984 158.426060 133.848310 190.958250 45.448753 332.568740
171.423595 165.189071 158.144140 134.197931 191.611794 45.417149 332.498980
172.397935 177.130737 158.012653 134.577314 192.266101 45.382211 332.429913
173.372788 189.162706 158.036577 134.985454 192.921174 45.343960 332.361583
174.348149 201.315435 158.218009 135.421366 193.577013 45.302419 332.294033
175.324013 213.623585 158.556380 135.884083 194.233620 45.257613 332.227304
176.300373 226.127339 159.048722 136.372668 194.890994 45.209571 332.161437
177.277225 238.871957 159.689970 136.886208 195.549134 45.158323 332.096469
178.254560 251.905060 160.473273 137.423818 196.208037 45.103895 332.032434
179.232369 265.271218 161.390318 137.984646 196.867696 45.046318 331.969364
180.210645 279.003752 162.431654 138.567869 197.528103 44.985618 331.907284
181.189381 293.114393 163.587012 139.172696 198.189251 44.921824 331.846219
182.168574 307.582609 164.845613 139.798370 198.851130 44.854963 331.786189
183.148227 322.347864 166.196471 140.444168 199.513739 44.785066 331.727215
184.128354 337.308771 167.628657 141.109402 200.177079 44.712169 331.669323
185.108978 352.331969 169.131536 141.793414 200.841162 44.636316 331.612544
186.090133 7.270086 170.694960 142.495574 201.506008 44.557555 331.556912
187.071854 21.984037 172.309415 143.215267 202.171637 44.475937 331.502464
188.054172 36.362848 173.966122 143.951892 202.838072 44.391513 331.449234
189.037112 50.335712 175.657101 144.704853 203.505325 44.304332 331.397252
190.020688 63.874761 177.375193 145.473565 204.173405 44.214438 331.346544
191.004907 76.990432 179.114062 146.257451 204.842315 44.121877 331.297129
191.989770 89.722784 180.868168 147.055952 205.512055 44.026695 331.249027
192.975274 102.131796 182.632719 147.868525 206.182623 43.928944 331.202259
193.961416 114.288555 184.403621 148.694651 206.854019 43.828679 331.156845
194.948188 126.268133 186.177405 149.533828 207.526239 43.725960 331.112805
195.935586 138.144259 187.951168 150.385579 208.199285 43.620851 331.070162
196.923602 149.985552 189.722504 151.249446 208.873155 43.513423 331.028939
197.912230 161.853036 191.489442 152.124989 209.547851 43.403750 330.989160
198.901462 173.798708 193.250389 153.011793 210.223372 43.291912 330.950851
199.891290 185.865048 195.004075 153.909456 210.899722 43.177991 330.914035
200.881706 198.085379 196.749506 154.817597 211.576901 43.062075 330.878740
201.872700 210.484990 198.485925 155.735854 212.254911 42.944256 330.844990
202.864262 223.082825 200.212770 156.663878 212.933752 42.824625 330.812807
203.856376 235.893395 201.929643 157.601339 213.613421 42.703277 330.782213
204.849026 248.928445 203.636284 158.547920 214.293913 42.580304 330.753223
205.842195 262.197817 205.332551 159.503318 214.975220 42.455798 330.725849
206.835863 275.708998 207.018418 160.467246 215.657333 42.329852 330.700101
207.830010 289.465013 208.693863 161.439431 216.340240 42.202554 330.675982
208.824621 303.460711 210.358965 162.419616 217.023931 42.073995 330.653496
209.819684 317.677991 212.013892 163.407561 217.708399 41.944267 330.632647
210.815196 332.081124 213.658835 164.403042 218.393641 41.813466 330.613439
211.811164 346.613788 215.294021 165.405855 219.079661 41.681690 330.595883
212.807605 1.199497 216.919710 166.415808 219.766473 41.549045 330.579991
213.804541 15.746496 218.536184 167.432722 220.454093 41.415636 330.565779
214.802000 30.156916 220.143737 168.456420 221.142538 41.281570 330.553263
215.800005 44.338487 221.742669 169.486727 221.831825 41.146950 330.542455
216.798575 58.216097 223.333275 170.523461 222.521965 41.011876 330.533363
217.797722 71.740510 224.915840 171.566437 223.212962 40.876443 330.525989
218.797450 84.892611 226.490640 172.615468 223.904819 40.740745 330.520333
219.797760 97.683062 228.057939 173.670365 224.597534 40.604877 330.516394
220.798651 110.148452 229.617985 174.730944 225.291107 40.468937 330.514172
221.800119 122.345504 231.171010 175.797027 225.985535 40.333025 330.513667
222.802161 134.344759 232.717226 176.868440 226.680820 40.197245 330.514882
223.804771 146.224616 234.256823 177.945015 227.376961 40.061701 330.517820
224.807942 158.066086 235.789962 179.026590 228.073960 39.926503 330.522486
225.811670 169.948241 237.316775 180.113010 228.771818 39.791760 330.528885
226.815946 181.944148 238.837357 181.204124 229.470536 39.657584 330.537022
227.820763 194.117121 240.351764 182.299786 230.170118 39.524088 330.546905
228.826109 206.517233 241.860003 183.399856 230.870564 39.391386 330.558539
229.831971 219.178300 243.362029 184.504196 231.571875 39.259589 330.571929
230.838333 232.115801 244.857734 185.612674 232.274050 39.128810 330.587078
231.845174 245.326340 246.346938 186.725158 232.977085 38.999156 330.603986
232.852469 258.789218 247.829380 187.841519 233.680977 38.870731 330.622647
233.860187 272.470268 249.304711 188.961635 234.385728 38.743633 330.643053
234.868299 286.327416 250.772477 190.085384 235.091389 38.617956 330.665190
235.876775 300.316758 252.232112 191.212656 235.797122 38.493790 330.689044
236.885590 314.397540 253.682925 192.343347 236.504343 38.371225 330.714600
237.894727 328.534698 255.124083 193.477366 237.212315 38.250350 330.741848
238.904177 342.698382 256.554590 194.614632 237.921027 38.131255 330.770779
239.913941 356.860883 257.973266 195.755075 238.630513 38.014032 330.801390
240.924026 10.992283 259.378716 196.898633 239.340793 37.898770 330.833680
241.934446 25.056592 260.769292 198.045247 240.051881 37.785559 330.867646
242.945215 39.010093 262.143061 199.194860 240.763792 37.674482 330.903287
243.956347 52.803011 263.497750 200.347411 241.476538 37.565617 330.940597
244.967851 66.384563 264.830701 201.502832 242.190123 37.459035 330.979564
245.979734 79.710224 266.138815 202.661052 242.904551 37.354802 331.020175
246.991999 92.749280 267.418487 203.821995 243.619820 37.252981 331.062414
248.004645 105.490672 268.665537 204.985585 244.335930 37.153634 331.106266
249.017672 117.945925 269.875132 206.151742 245.052878 37.056820 331.151715
250.031078 130.148989 271.041705 207.320392 245.770665 36.962604 331.198749
251.044861 142.153673 272.158861 208.491459 246.489290 36.871048 331.247357
252.059018 154.029623 273.219287 209.664869 247.208754 36.782214 331.297531
253.073545 165.857682 274.214663 210.840553 247.929059 36.696166 331.349261
254.088438 177.725021 275.135587 212.018441 248.650206 36.612966 331.402541
255.103691 189.720067 275.971524 213.198464 249.372198 36.532675 331.457365
256.119297 201.926938 276.710795 214.380555 250.095034 36.455352 331.513725
257.135245 214.419094 277.340634 215.564649 250.818716 36.381055 331.571616
258.151522 227.252097 277.847345 216.750677 251.543241 36.309840 331.631029
259.168110 240.456042 278.216597 217.938572 252.268605 36.241759 331.691954
260.184984 254.029072 278.433904 219.128264 252.994798 36.176855 331.754378
261.202113 267.934271 278.485335 220.319679 253.721806 36.115170 331.818281
262.219459 282.102331 278.358509 221.512746 254.449610 36.056734 331.883641
263.236984 296.441107 278.043860 222.707393 255.178191 36.001576 331.950432
264.254650 310.850541 277.536159 223.903555 255.907529 35.949720 332.018629
265.272426 325.238794 276.836169 225.101178 256.637611 35.901189 332.088209
266.290289 339.534643 275.952217 226.300217 257.368430 35.856008 332.159155
267.308228 353.692836 274.901384 227.500639 258.099986 35.814204 332.231454
268.326236 7.692119 273.709965 228.702416 258.832284 35.775802 332.305095
269.344315 21.528059 272.412877 229.905527 259.565332 35.740825 332.380068
270.362468 35.203838 271.051896 231.109952 260.299137 35.709292 332.456363
271.380698 48.721893 269.672816 232.315668 261.033705 35.681216 332.533967
272.399009 62.078423 268.321976 233.522652 261.769040 35.656604 332.612861
273.417403 75.261759 267.042724 234.730874 262.505143 35.635460 332.693025
274.435880 88.254588 265.872461 235.940306 263.242011 35.617782 332.774438
275.454440 101.039057 264.840672 237.150913 263.979641 35.603567 332.857076
276.473084 113.603201 263.968125 238.362662 264.718031 35.592812 332.940916
277.491810 125.946942 263.267100 239.575521 265.457178 35.585515 333.025939
278.510620 138.086365 262.742379 240.789457 266.197081 35.581674 333.112126
279.529515 150.055689 262.392650 242.004438 266.937741 35.581289 333.199461
280.548495 161.907045 262.212026 243.220433 267.679158 35.584361 333.287930
281.567561 173.708550 262.191484 244.437414 268.421334 35.590891 333.377519
282.586712 185.541194 262.320080 245.655348 269.164270 35.600880 333.468216
283.605946 197.494758 262.585919 246.874208 269.907966 35.614328 333.560008
284.625260 209.662637 262.976874 248.093963 270.652422 35.631235 333.652885
285.644645 222.135111 263.481084 249.314581 271.397637 35.651599 333.746832
286.664093 234.990546 264.087280 250.536028 272.143606 35.675416 333.841837
287.683586 248.284393 264.784978 251.758268 272.890321 35.702678 333.937882
288.703103 262.036984 265.564569 252.981260 273.637770 35.733374 334.034947
289.722612 276.222932 266.417349 254.204957 274.385934 35.767485 334.133008
290.742074 290.766659 267.335502 255.429312 275.134790 35.804991 334.232034
291.761450 305.548584 268.312060 256.654274 275.884313 35.845863 334.331997
292.780697 320.423216 269.340849 257.879801 276.634481 35.890078 334.432867
293.799782 335.244763 270.416426 259.105859 277.385278 35.937612 334.534621
294.818682 349.891549 271.534009 260.332425 278.136697 35.988445 334.637240
295.837378 4.281211 272.689413 261.559484 278.888736 36.042560 334.740713
296.855864 18.373658 273.878982 262.787031 279.641398 36.099940 334.845027
297.874132 32.164124 275.099523 264.015059 280.394686 36.160564 334.950169
298.892179 45.671246 276.348252 265.243562 281.148601 36.224406 335.056123
299.910000 58.924674 277.622747 266.472534 281.903143 36.291437 335.162869
300.927592 71.955068 278.920903 267.701963 282.658307 36.361625 335.270386
301.944950 84.787735 280.240892 268.931840 283.414089 36.434933 335.378648
302.962073 97.440079 281.581136 270.162152 284.170483 36.511327 335.487631
303.978958 109.922421 282.940276 271.392888 284.927485 36.590769 335.597311
304.995606 122.241316 284.317145 272.624036 285.685089 36.673227 335.707665
306.012020 134.404258 285.710747 273.855586 286.443293 36.758668 335.818671
307.028204 146.424614 287.120240 275.087530 287.202095 36.847062 335.930312
308.044162 158.325813 288.544916 276.319859 287.961494 36.938382 336.042570
309.059900 170.144198 289.984185 277.552565 288.721492 37.032602 336.155430
310.075425 181.930309 291.437563 278.785643 289.482087 37.129696 336.268879
311.090741 193.748637 292.904661 280.019083 290.243281 37.229643 336.382902
312.105853 205.675944 294.385171 281.252878 291.005072 37.332417 336.497487
313.120760 217.798078 295.878858 282.487017 291.767458 37.437995 336.612620
314.135464 230.204948 297.385554 283.721489 292.530436 37.546352 336.728285
315.149958 242.983072 298.905147 284.956278 293.293997 37.657462 336.844466
316.164232 256.205126 300.437574 286.191366 294.058131 37.771296 336.961144
317.178271 269.916574 301.982817 287.426728 294.822822 37.887821 337.078296
318.192050 284.121035 303.540893 288.662336 295.588048 38.007002 337.195895
319.205537 298.768439 305.111854 289.898155 296.353782 38.128798 337.313911
320.218696 313.751944 306.695786 291.134150 297.119999 38.253169 337.432314
321.231491 328.918672 308.292804 292.370290 297.886673 38.380077 337.551076
322.243892 344.094134 309.903061 293.606552 298.653786 38.509488 337.670176
323.255875 359.113010 311.526738 294.842922 299.421330 38.641374 337.789599
324.267423 13.845342 313.164042 296.079393 300.189299 38.775708 337.909335
325.278523 28.210103 314.815201 297.315963 300.957692 38.912463 338.029371
326.289166 42.175057 316.480449 298.552631 301.726504 39.051607 338.149694
327.299339 55.747180 318.160029 299.789391 302.495731 39.193103 338.270284
328.309034 68.959404 319.854184 301.026240 303.265364 39.336911 338.391118
329.318242 81.857991 321.563151 302.263170 304.035393 39.482990 338.512172
330.326957 94.492707 323.287160 303.500176 304.805808 39.631298 338.633421
331.335177 106.910412 325.026424 304.737254 305.576602 39.781794 338.754842
332.342900 119.151821 326.781132 305.974400 306.347766 39.934439 338.876411
333.350130 131.250894 328.551441 307.211613 307.119295 40.089197 338.998107
334.356872 143.236220 330.337462 308.448893 307.891185 40.246035 339.119913
335.363134 155.133718 332.139248 309.686241 308.663433 40.404920 339.241810
336.368927 166.969994 333.956780 310.923661 309.436037 40.565824 339.363784
337.374262 178.775730 335.789943 312.161156 310.208998 40.728720 339.485820
338.379150 190.588589 337.638509 313.398730 310.982314 40.893583 339.607901
339.383603 202.455233 339.502110 314.636385 311.755985 41.060388 339.729998
340.387632 214.432145 341.380199 315.874124 312.530008 41.229109 339.852102
341.391245 226.585013 343.272021 317.111947 313.304378 41.399723 339.974237
342.394448 238.986304 345.176591 318.349851 314.079088 41.572203 340.096381
343.397242 251.710616 347.092634 319.587829 314.854129 41.746521 340.218503
344.399626 264.827265 349.018546 320.825872 315.629485 41.922647 340.340579
345.401591 278.389865 350.952337 322.063965 316.405138 42.100548 340.462585
346.403122 292.423452 352.891587 323.302089 317.181065 42.280189 340.584494
347.404199 306.911340 354.833389 324.540220 317.957239 42.461533 340.706277
348.404799 321.785898 356.774310 325.778334 318.733632 42.644542 340.827906
349.404896 336.928498 358.710347 327.016409 319.510219 42.829185 340.949359
350.404469 352.182098 0.636897 328.254429 320.286983 43.015433 341.070618
351.403501 7.374965 2.548744 329.492384 321.063911 43.203264 341.191671
352.401976 22.348466 4.440054 330.730269 321.840995 43.392656 341.312509
353.399880 36.979804 6.304406 331.968079 322.618226 43.583585 341.433121
354.397197 51.193673 8.134841 333.205808 323.395594 43.776020 341.553490
355.393913 64.962292 9.923948 334.443447 324.173085 43.969926 341.673595
356.390012 78.297338 11.663974 335.680987 324.950684 44.165265 341.793411
357.385485 91.238425 13.346956 336.918421 325.728375 44.361999 341.912915
358.380324 103.841686 14.964873 338.155742 326.506147 44.560091 342.032082
359.374527 116.170387 16.509791 339.392948 327.283988 44.759507 342.150889
0.368097 128.288161 17.974015 340.630037 328.061888 44.960214 342.269317
1.361039 140.254731 19.350216 341.867013 328.839842 45.162183 342.387347
2.353361 152.123734 20.631550 343.103878 329.617844 45.365387 342.504963
3.345077 163.942201 21.811746 344.340638 330.395892 45.569802 342.622150
4.336199 175.751290 22.885184 345.577303 331.173983 45.775405 342.738895
5.326746 187.587923 23.846943 346.813879 331.952116 45.982176 342.855187
6.316733 199.486953 24.692852 348.050377 332.730290 46.190095 342.971013
7.306180 211.483486 25.419527 349.286804 333.508502 46.399144 343.086361
8.295102 223.614946 26.024418 350.523168 334.286750 46.609301 343.201219
9.283514 235.922447 26.505866 351.759474 335.065027 46.820547 343.315573
10.271429 248.451017 26.863167 352.995724 335.843323 47.032860 343.429404
11.258854 261.248200 27.096657 354.231918 336.621627 47.246214 343.542696
12.245796 274.360625 27.207808 355.468050 337.399920 47.460584 343.655424
13.232253 287.828224 27.199328 356.704113 338.178183 47.675941 343.767566
14.218222 301.676211 27.075262 357.940096 338.956392 47.892255 343.879095
15.203695 315.905624 26.841081 359.175984 339.734522 48.109497 343.989986
16.188663 330.484335 26.503742 0.411766 340.512547 48.327638 344.100215
17.173115 345.341498 26.071708 1.647429 341.290445 48.546654 344.209762
18.157043 0.368709 25.554918 2.882967 342.068199 48.766528 344.318615
19.140437 15.429854 24.964688 4.118376 342.845796 48.987242 344.426763
20.123288 30.378655 24.313539 5.353652 343.623222 49.208781 344.534198
21.105580 45.079591 23.614964 6.588788 344.400463 49.431124 344.640908
22.087297 59.426305 22.883134 7.823773 345.177503 49.654244 344.746875
23.068420 73.352765 22.132553 9.058596 345.954319 49.878109 344.852076
24.048930 86.835662 21.377700 10.293243 346.730892 50.102686 344.956488
25.028815 99.889612 20.632659 11.527704 347.507202 50.327941 345.060085
26.008068 112.558306 19.910776 12.761972 348.283235 50.553843 345.162845
26.986687 124.904637 19.224363 13.996047 349.058977 50.780364 345.264749
27.964675 137.001768 18.584461 15.229927 349.834420 51.007479 345.365778
28.942041 148.926023 18.000681 16.463619 350.609556 51.235167 345.465919
29.918795 160.751682 17.481113 17.697128 351.384382 51.463407 345.565157
30.894952 172.547431 17.032315 18.930463 352.158894 51.692181 345.663481
31.870529 184.374111 16.659356 20.163636 352.933090 51.921473 345.760880
32.845546 196.283502 16.365908 21.396658 353.706970 52.151269 345.857344
33.820024 208.317989 16.154379 22.629542 354.480531 52.381552 345.952862
34.793983 220.510997 16.026056 23.862300 355.253773 52.612310 346.047424
35.767446 232.888145 15.981266 25.094944 356.026691 52.843525 346.141017
36.740432 245.468940 16.019533 26.327483 356.799279 53.075182 346.233627
37.712957 258.268736 16.139727 27.559924 357.571527 53.307260 346.325237
38.685036 271.300506 16.340208 28.792270 358.343420 53.539737 346.415827
39.656680 284.575850 16.618945 30.024522 359.114941 53.772590 346.505375
40.627896 298.104644 16.973631 31.256679 359.886070 54.005793 346.593856
41.598691 311.892867 17.401773 32.488738 0.656786 54.239323 346.681249
42.569069 325.938472 17.900774 33.720697 1.427065 54.473156 346.767531
43.539034 340.225726 18.467998 34.952556 2.196888 54.707271 346.852683
44.508588 354.719184 19.100820 36.184314 2.966237 54.941653 346.936693
45.477736 9.359219 19.796671 37.415974 3.735096 55.176289 347.019550
46.446476 24.061466 20.553067 38.647540 4.503451 55.411165 347.101247
47.414805 38.722074 21.367630 39.879011 5.271287 55.646269 347.181776
48.382710 53.229024 22.238105 41.110380 6.038584 55.881580 347.261123
49.350173 67.477319 23.162373 42.341638 6.805320 56.117073 347.339270
50.317176 81.383974 24.138458 43.572768 7.571469 56.352718 347.416197
51.283699 94.898629 25.164540 44.803758 8.337007 56.588485 347.491879
52.249726 108.007542 26.238950 46.034597 9.101913 56.824343 347.566296
53.215251 120.731294 27.360178 47.265276 9.866170 57.060266 347.639428
54.180271 133.118330 28.526864 48.495795 10.629765 57.296231 347.711260
55.144789 145.236830 29.737797 49.726156 11.392691 57.532218 347.781778
56.108813 157.166759 30.991908 50.956363 12.154940 57.768213 347.850972
57.072354 168.993004 32.288265 52.186424 12.916508 58.004198 347.918833
58.035429 180.799760 33.626065 53.416350 13.677394 58.240105 347.985353
58.998053 192.665933 35.004630 54.646152 14.437597 58.475898 348.050524
59.960247 204.661231 36.423395 55.875843 15.197116 58.711749 348.114341
60.922033 216.842770 37.881904 57.105436 15.955951 58.947546 348.176795
61.883432 229.252256 39.379794 58.334945 16.714100 59.183258 348.237879
62.844467 241.914100 40.916791 59.564381 17.471561 59.418873 348.297583
63.805159 254.835029 42.492689 60.793757 18.228327 59.654375 348.355894
64.765528 268.005681 44.107341 62.023079 18.984389 59.889747 348.412797
65.725593 281.404357 45.760640 63.252354 19.739734 60.124966 348.468274
66.685368 295.002365 47.452498 64.481586 20.494345 60.360010 348.522304
67.644870 308.769746 49.182827 65.710779 21.248204 60.594856 348.574868
68.604112 322.679744 50.951513 66.939937 22.001293 60.829481 348.625948
69.563110 336.710577 52.758387 68.169067 22.753595 61.063868 348.675531
70.521879 350.843806 54.603189 69.398176 23.505095 61.298002 348.723606
71.480433 5.059668 56.485527 70.627272 24.255780 61.531870 348.770168
72.438784 19.330779 58.404834 71.856355 25.005636 61.765460 348.815212
73.396938 33.616422 60.360318 73.085405 25.754648 61.998761 348.858734
74.354895 47.859904 62.350910 74.314416 26.502798 62.231754 348.900728
75.312645 61.990895 64.375218 75.544036 27.250063 62.464419 348.941185
76.270174 75.933089 66.431479 76.773032 27.996417 62.696729 348.980088
77.227462 89.615503 68.517527 78.002086 28.741832 62.928653 349.017423
78.184492 102.984131 70.630773 79.231120 29.486282 63.160160 349.053171
79.141248 116.010638 72.768192 80.460108 30.229745 63.391223 349.087319
80.097722 128.696197 74.926341 81.689038 30.972203 63.621815 349.119856
81.053911 141.070492 77.101389 82.917904 31.713644 63.851915 349.150774
82.009816 153.187323 79.289178 84.146704 32.454058 64.081503 349.180069
82.965444 165.118584 81.485295 85.375441 33.193441 64.310563 349.207737
83.920805 176.947938 83.685192 86.604119 33.931789 64.539080 349.233780
84.875911 188.764853 85.884259 87.832744 34.669099 64.767040 349.258195
85.830778 200.659037 88.077912 89.061324 35.405372 64.994429 349.280985
86.785423 212.714996 90.261799 90.289867 36.140606 65.221235 349.302151
87.739865 225.006368 92.431807 91.518382 36.874801 65.447442 349.321692
88.694123 237.589974 94.584160 92.746876 37.607957 65.673037 349.339608
89.648217 250.500016 96.715467 93.975359 38.340070 65.898004 349.355896
90.602168 263.743536 98.822752 95.203836 39.071135 66.122321 349.370551
91.555995 277.298786 100.903466 96.432311 39.801143 66.345968 349.383564
92.509717 291.118036 102.955467 97.660787 40.530082 66.568921 349.394925
93.463354 305.135330 104.977007 98.889270 41.257937 66.791153 349.404622
94.416926 319.277792 106.966689 100.117763 41.984694 67.012642 349.412646
95.370457 333.477425 108.923431 101.346276 42.710339 67.233366 349.418992
96.323972 347.679853 110.846421 102.574819 43.434861 67.453310 349.423659
97.277494 1.847697 112.735071 103.803408 44.158249 67.672459 349.426650
98.231047 15.958271 114.588969 105.032055 44.880491 67.890800 349.427974
99.184646 29.997234 116.407841 106.260769 45.601574 68.108319 349.427636
100.138302 43.950766 118.191507 107.489556 46.321481 68.324998 349.425641
101.092014 57.798979 119.939851 108.718413 47.040188 68.540815 349.421992
102.045777 71.512668 121.652791 109.947331 47.757668 68.755741 349.416686
102.999578 85.054469 123.330259 111.176297 48.473893 68.969746 349.409722
103.953400 98.384084 124.972176 112.405293 49.188833 69.182798 349.401095
104.907229 111.465990 126.578441 113.634303 49.902459 69.394863 349.390802
105.861051 124.277316 128.148920 114.863310 50.614749 69.605913 349.378844
106.814857 136.813816 129.683426 116.092303 51.325683 69.815919 349.365225
107.768643 149.092794 131.181716 117.321273 52.035247 70.024860 349.349954
108.722409 161.152996 132.643476 118.550214 52.743430 70.232714 349.333040
109.676159 173.052205 134.068311 119.779122 53.450224 70.439463 349.314497
110.629899 184.863483 135.455738 121.007995 54.155626 70.645088 349.294340
111.583639 196.670762 136.805178 122.236833 54.859629 70.849572 349.272584
112.537388 208.564043 138.115944 123.465635 55.562231 71.052899 349.249244
113.491160 220.634076 139.387239 124.694403 56.263430 71.255050 349.224336
114.444967 232.966137 140.618146 125.923134 56.963221 71.456009 349.197876
115.398823 245.632570 141.807619 127.151829 57.661602 71.655754 349.169876
116.352744 258.684199 142.954482 128.380486 58.358566 71.854265 349.140349
117.306744 272.141586 144.057417 129.609103 59.054107 72.051517 349.109304
118.260839 285.988282 145.114963 130.837677 59.748214 72.247483 349.076748
119.215046 300.169028 146.125511 132.066203 60.440874 72.442133 349.042685
120.169387 314.595409 147.087300 133.294682 61.132075 72.635440 349.007121
121.123886 329.159117 147.998419 134.523119 61.821803 72.827376 348.970065
122.078572 343.749623 148.856802 135.751522 62.510048 73.017921 348.931533
123.033480 358.270780 149.660225 136.979908 63.196801 73.207057 348.891545
123.988640 12.651429 150.406308 138.208291 63.882053 73.394768 348.850124
124.944081 26.847983 151.092512 139.436687 64.565789 73.581035 348.807297
125.899820 40.840231 151.716144 140.665103 65.247990 73.765838 348.763086
126.855868 54.623418 152.274378 141.893539 65.928633 73.949150 348.717512
127.812225 68.199792 152.764268 143.121991 66.607685 74.130940 348.670592
128.768886 81.571985 153.182792 144.350447 67.285114 74.311171 348.622341
129.725841 94.739444 153.526896 145.578892 67.960883 74.489809 348.572776
130.683076 107.698153 153.793555 146.807307 68.634959 74.666815 348.521913
131.640580 120.443060 153.979852 148.035678 69.307310 74.842154 348.469769
132.598342 132.972130 154.083073 149.263987 69.977906 75.015794 348.416369
133.556353 145.290768 154.100827 150.492221 70.646725 75.187704 348.361736
134.514608 157.415535 154.031185 151.720369 71.313745 75.357857 348.305902
135.473106 169.376505 153.872838 152.948422 71.978950 75.526230 348.248896
136.431846 181.218096 153.625283 154.176371 72.642325 75.692797 348.190753
137.390832 192.998513 153.289020 155.404209 73.303858 75.857538 348.131507
138.350066 204.788060 152.865764 156.631930 73.963537 76.020429 348.071192
139.309554 216.666491 152.358650 157.859528 74.621351 76.181448 348.009845
140.269300 228.719319 151.772433 159.086994 75.277289 76.340572 347.947499
141.229312 241.032802 151.113649 160.314321 75.931339 76.497776 347.884187
142.189594 253.687177 150.390722 161.541501 76.583489 76.653034 347.819941
143.150155 266.747856 149.614007 162.768523 77.233724 76.806318 347.754790
144.111000 280.254927 148.795733 163.995377 77.882031 76.957598 347.688762
145.072140 294.212497 147.949851 165.222053 78.528391 77.106842 347.621882
146.033587 308.580884 147.091769 166.448541 79.172788 77.254016 347.554172
146.995358 323.275520 146.237993 167.674837 79.815203 77.399087 347.485660
147.957480 338.175424 145.405684 168.900946 80.455622 77.542028 347.416374
148.919986 353.140665 144.612170 170.126879 81.094030 77.682816 347.346351
149.882914 8.034111 143.874427 171.352654 81.730416 77.821430 347.275632
150.846301 22.740653 143.208603 172.578292 82.364763 77.957850 347.204261
151.810176 37.178683 142.629581 173.803808 82.997047 78.092054 347.132281
152.774559 51.302419 142.150643 175.029211 83.627236 78.224011 347.059730
153.739459 65.097138 141.783231 176.254501 84.255289 78.353687 346.986641
154.704876 78.570782 141.536800 177.479673 84.881160 78.481041 346.913047
155.670805 91.745062 141.418775 178.704717 85.504802 78.606033 346.838978
156.637236 104.648044 141.434572 179.929621 86.126165 78.728621 346.764468
157.604160 117.309089 141.587670 181.154373 86.745204 78.848767 346.689549
158.571568 129.756266 141.879731 182.378959 87.361873 78.966433 346.614260
159.539449 142.015891 142.310722 183.603369 87.976131 79.081586 346.538639
160.507798 154.113629 142.879060 184.827592 88.587940 79.194195 346.462728
161.476608 166.076548 143.581737 186.051620 89.197266 79.304232 346.386574
162.445875 177.935497 144.414462 187.275444 89.804075 79.411669 346.310221
163.415596 189.727347 145.371782 188.499056 90.408337 79.516483 346.233717
164.385766 201.496696 146.447219 189.722448 91.010021 79.618649 346.157108
165.356385 213.296807 147.633407 190.945611 91.609097 79.718142 346.080442
166.327450 225.189587 148.922243 192.168536 92.205537 79.814939 346.003764
167.298958 237.244420 150.305055 193.391212 92.799309 79.909015 345.927116
168.270907 249.535557 151.772773 194.613627 93.390383 80.000343 345.850542
169.243294 262.137715 153.316127 195.835766 93.978727 80.088896 345.774080
170.216116 275.119454 154.925828 197.057616 94.564308 80.174645 345.697768
171.189370 288.534188 156.592754 198.279159 95.147091 80.257561 345.621639
172.163059 302.409309 158.308114 199.500381 95.727041 80.337612 345.545727
173.137185 316.735146 160.063589 200.721269 96.304123 80.414769 345.470063
174.111761 331.456914 161.851444 201.941816 96.878304 80.489003 345.394681
175.086810 346.473635 163.664607 203.162023 97.449555 80.560293 345.319619
176.062364 1.646937 165.496712 204.381904 98.017845 80.628619 345.244921
177.038461 16.819392 167.342107 205.601478 98.583146 80.693969 345.170635
178.015138 31.837829 169.195843 206.820767 99.145418 80.756326 345.096808
178.992425 46.574764 171.053635 208.039788 99.704615 80.815668 345.023484
179.970340 60.942158 172.911814 209.258550 100.260674 80.871968 344.950701
180.948891 74.895348 174.767281 210.477057 100.813525 80.925192 344.878491
181.928077 88.428720 176.617449 211.695305 101.363092 80.975304 344.806886
182.907893 101.566610 178.460188 212.913288 101.909295 81.022270 344.735916
183.888333 114.352894 180.293775 214.130999 102.452057 81.066059 344.665614
184.869388 126.841635 182.116835 215.348432 102.991303 81.106641 344.596015
185.851051 139.089900 183.928299 216.565579 103.526957 81.143994 344.527157
186.833313 151.152976 185.727355 217.782435 104.058947 81.178096 344.459077
187.816169 163.081783 187.513418 218.998992 104.587204 81.208930 344.391818
188.799610 174.922061 189.286077 220.215246 105.111657 81.236482 344.325420
189.783630 186.714932 191.045055 221.431189 105.632240 81.260741 344.259926
190.768221 198.498420 192.790221 222.646813 106.148883 81.281698 344.195375
191.753375 210.309530 194.521551 223.862109 106.661520 81.299343 344.131809
192.739083 222.186502 196.239097 225.077065 107.170082 81.313671 344.069266
193.725335 234.170831 197.942975 226.291668 107.674499 81.324673 344.007781
194.712119 246.308659 199.633353 227.505902 108.174701 81.332344 343.947389
195.699424 258.651113 201.310436 228.719748 108.670614 81.336676 343.888120
196.687237 271.253157 202.974459 229.933185 109.162166 81.337664 343.830001
197.675544 284.170524 204.625679 231.146189 109.649280 81.335299 343.773058
198.664335 297.454328 206.264364 232.358739 110.131881 81.329578 343.717313
199.653600 311.143202 207.890793 233.570809 110.609892 81.320494 343.662788
200.643336 325.253346 209.505250 234.782380 111.083237 81.308047 343.609503
201.633548 339.767902 211.108021 235.993436 111.551844 81.292239 343.557483
202.624250 354.628405 212.699393 237.203972 112.015639 81.273079 343.506756
203.615467 9.732128 214.279652 238.413991 112.474552 81.250581 343.457352
204.607232 24.938811 215.849072 239.623502 112.928506 81.224762 343.409307
205.599577 40.087687 217.407909 240.832518 113.377413 81.195637 343.362652
206.592526 55.021388 218.956392 242.041048 113.821170 81.163215 343.317412
207.586095 69.609717 220.494714 243.249094 114.259659 81.127500 343.273607
208.580293 83.766116 222.023033 244.456653 114.692751 81.088491 343.231251
209.575116 97.453168 223.541468 245.663719 115.120305 81.046191 343.190357
210.570563 110.678205 225.050098 246.870283 115.542183 81.000603 343.150939
211.566628 123.482957 226.548960 248.076337 115.958243 80.951738 343.113013
212.563304 135.931485 228.038044 249.281872 116.368346 80.899614 343.076600
213.560585 148.099245 229.517286 250.486880 116.772355 80.844253 343.041719
214.558466 160.064528 230.986564 251.691350 117.170130 80.785681 343.008393
215.556938 171.902418 232.445685 252.895272 117.561533 80.723932 342.976645
216.555992 183.680903 233.894384 254.098634 117.946426 80.659040 342.946497
217.555620 195.458714 235.332308 255.301422 118.324668 80.591046 342.917972
218.555811 207.284545 236.759005 256.503619 118.696120 80.519991 342.891090
219.556551 219.197464 238.173915 257.705205 119.060638 80.445921 342.865871
220.557824 231.228365 239.576353 258.906157 119.418078 80.368881 342.842331
221.559614 243.402299 240.965491 260.106446 119.768295 80.288921 342.820485
222.561901 255.741370 242.340342 261.306041 120.111139 80.206088 342.800343
223.564662 268.267729 243.699738 262.504905 120.446461 80.120433 342.781913
224.567874 281.006019 245.042304 263.702998 120.774109 80.032008 342.765199
225.571517 293.984547 246.366435 264.900278 121.093930 79.940865 342.750205
226.575568 307.234455 247.670261 266.096702 121.405771 79.847060 342.736933
227.580011 320.786281 248.951613 267.292224 121.709481 79.750652 342.725383
228.584836 334.663598 250.207987 268.486805 122.004907 79.651704 342.715559
229.590039 348.873994 251.436493 269.680408 122.291901 79.550285 342.707466
230.595627 3.398613 252.633808 270.873002 122.570313 79.446471 342.701114
231.601614 18.182911 253.796115 272.064564 122.839992 79.340339 342.696515
232.608021 33.132557 254.919033 273.255074 123.100779 79.231969 342.693681
233.614871 48.118465 255.997545 274.444513 123.352501 79.121439 342.692621
234.622178 62.992486 257.025918 275.632860 123.594969 79.008821 342.693335
235.629956 77.610647 257.997623 276.820093 123.827976 78.894180 342.695822
236.638207 91.856687 258.905256 278.006183 124.051305 78.777582 342.700072
237.646933 105.658291 259.740475 279.191102 124.264728 78.659094 342.706079
238.656130 118.992218 260.493948 280.374821 124.468018 78.538788 342.713836
239.665798 131.879564 261.155332 281.557313 124.660951 78.416744 342.723341
240.675932 144.375302 261.713303 282.738550 124.843304 78.293046 342.734596
241.686529 156.556340 262.155659 283.918503 125.014858 78.167785 342.747602
242.697584 168.510773 262.469536 285.097140 125.175397 78.041058 342.762364
243.709090 180.329331 262.641775 286.274427 125.324709 77.912962 342.778885
244.721037 192.098960 262.659483 287.450327 125.462584 77.783599 342.797168
245.733417 203.898061 262.510840 288.624799 125.588815 77.653073 342.817216
246.746215 215.792944 262.186173 289.797799 125.703202 77.521488 342.839030
247.759416 227.835308 261.679297 290.969276 125.805546 77.388949 342.862609
248.772999 240.060885 260.989067 292.139175 125.895656 77.255565 342.887949
249.786942 252.489559 260.120975 293.307433 125.973343 77.121439 342.915046
250.801218 265.127319 259.088563 294.473983 126.038431 76.986677 342.943889
251.815797 277.970081 257.914309 295.638748 126.090746 76.851383 342.974466
252.830649 291.008895 256.629634 296.801646 126.130130 76.715660 343.006764
253.845744 304.235469 255.273774 297.962593 126.156432 76.579614 343.040766
254.861053 317.646549 253.891458 299.121499 126.169516 76.443348 343.076459
255.876555 331.245735 252.529662 300.278276 126.169262 76.306971 343.113828
256.892232 345.041733 251.233944 301.432834 126.155563 76.170593 343.152865
257.908076 359.042796 250.045025 302.585089 126.128328 76.034326 343.193561
258.924086 13.248000 248.996200 303.734956 126.087477 75.898285 343.235913
259.940267 27.637155 248.111889 304.882353 126.032943 75.762584 343.279917
260.956627 42.162279 247.407388 306.027199 125.964664 75.627332 343.325568
261.973175 56.744347 246.889572 307.169410 125.882580 75.492633 343.372855
262.989918 71.278384 246.558238 308.308901 125.786635 75.358583 343.421764
264.006859 85.647353 246.407704 309.445585 125.676779 75.225274 343.472276
265.024000 99.741408 246.428427 310.579372 125.552969 75.092791 343.524369
266.041342 113.476400 246.608427 311.710175 125.415185 74.961224 343.578022
267.058885 126.805987 246.934457 312.837907 125.263426 74.830661 343.633218
268.076631 139.725012 247.392882 313.962484 125.097726 74.701197 343.689942
269.094581 152.265460 247.970311 315.083818 124.918148 74.572931 343.748185
270.112735 164.488187 248.654004 316.201820 124.724789 74.445961 343.807938
271.131091 176.473486 249.432123 317.316395 124.517782 74.320389 343.869194
272.149646 188.312373 250.293851 318.427445 124.297294 74.196314 343.931944
273.168393 200.099214 251.229436 319.534864 124.063530 74.073835 343.996180
274.187323 211.925554 252.230168 320.638540 123.816732 73.953049 344.061893
275.206423 223.874687 253.288328 321.738354 123.557179 73.834051 344.129073
276.225679 236.016608 254.397117 322.834179 123.285191 73.716934 344.197705
277.245070 248.403361 255.550571 323.925878 123.001125 73.601785 344.267776
278.264571 261.065277 256.743477 325.013304 122.705382 73.488690 344.339267
279.284155 274.009076 257.971292 326.096300 122.398401 73.377730 344.412159
280.303788 287.218935 259.230069 327.174695 122.080663 73.268982 344.486428
281.323436 300.661138 260.516385 328.248308 121.752692 73.162519 344.562049
282.343063 314.291869 261.827281 329.316948 121.415049 73.058414 344.638999
283.362638 328.066359 263.160206 330.380415 121.068337 72.956737 344.717256
284.382136 341.946823 264.512972 331.438505 120.713196 72.857561 344.796801
285.401537 355.906839 265.883706 332.491007 120.350296 72.760957 344.877619
286.420830 9.930936 267.270813 333.537707 119.980337 72.666996 344.959699
287.440007 24.009688 268.672938 334.578382 119.604037 72.575746 345.043029
288.459066 38.131914 270.088934 335.612806 119.222127 72.487270 345.127597
289.478004 52.276410 271.517835 336.640744 118.835347 72.401624 345.213387
290.496820 66.405967 272.958833 337.661953 118.444442 72.318854 345.300380
291.515512 80.466069 274.411253 338.676182 118.050158 72.239002 345.388553
292.534078 94.389421 275.874543 339.683177 117.653243 72.162101 345.477878
293.552516 108.105522 277.348256 340.682677 117.254448 72.088183 345.568329
294.570829 121.552578 278.832039 341.674419 116.854531 72.017281 345.659882
295.589020 134.688241 280.325628 342.658138 116.454258 71.949425 345.752516
296.607095 147.496456 281.828832 343.633562 116.054399 71.884653 345.846213
297.625060 159.989449 283.341525 344.600414 115.655731 71.823002 345.940958
298.642920 172.205623 284.863642 345.558405 115.259030 71.764508 346.036740
299.660680 184.204914 286.395167 346.507235 114.865069 71.709208 346.133546
300.678342 196.063135 287.936128 347.446588 114.474613 71.657139 346.231365
301.695903 207.866248 289.486590 348.376132 114.088418 71.608331 346.330182
302.713359 219.704859 291.046655 349.295520 113.707222 71.562815 346.429985
303.730703 231.668796 292.616450 350.204383 113.331746 71.520617 346.530756
304.747923 243.841398 294.196129 351.102336 112.962690 71.481762 346.632477
305.765003 256.293263 295.785868 351.988971 112.600731 71.446268 346.735131
306.781924 269.075573 297.385858 352.863857 112.246517 71.414151 346.838693
307.798660 282.213785 298.996303 353.726537 111.900671 71.385422 346.943139
308.815182 295.703202 300.617417 354.576527 111.563785 71.360091 347.048443
309.831456 309.508332 302.249425 355.413314 111.236421 71.338162 347.154577
310.847450 323.567418 303.892555 356.236358 110.919107 71.319640 347.261515
311.863132 337.801989 305.547043 357.045090 110.612338 71.304531 347.369234
312.878478 352.129217 307.213126 357.838914 110.316573 71.292843 347.477717
313.893469 6.473574 308.891042 358.617207 110.032230 71.284584 347.586949
314.908090 20.774567 310.581016 359.379318 109.759683 71.279761 347.696919
315.922331 34.989077 312.283257 0.124570 109.499258 71.278375 347.807612
316.936182 49.088852 313.997945 0.852256 109.251231 71.280424 347.919012
317.949633 63.055129 315.725223 1.561642 109.015830 71.285896 348.031098
318.962677 76.872713 317.465186 2.251967 108.793240 71.294775 348.143845
319.975307 90.525488 319.217871 2.922449 108.583605 71.307039 348.257227
320.987518 103.994528 320.983242 3.572283 108.387034 71.322665 348.371217
321.999310 117.259076 322.761176 4.200644 108.203608 71.341631 348.485788
323.010685 130.299804 324.551440 4.806690 108.033384 71.363916 348.600917
324.021651 143.103238 326.353681 5.389560 107.876396 71.389500 348.716586
325.032218 155.666092 328.167392 5.948374 107.732664 71.418369 348.832776
326.042396 167.998510 329.991880 6.482231 107.602190 71.450509 348.949475
327.052199 180.125746 331.826231 6.990211 107.484958 71.485909 349.066668
328.061636 192.088267 333.669271 7.471368 107.380940 71.524554 349.184345
329.070716 203.940579 335.519515 7.924739 107.290092 71.566433 349.302491
330.079444 215.749131 337.375127 8.349335 107.212354 71.611531 349.421092
331.087823 227.589547 339.233858 8.744154 107.147655 71.659831 349.540133
332.095851 239.543195 341.092994 9.108176 107.095906 71.711315 349.659596
333.103524 251.692948 342.949296 9.440373 107.057009 71.765961 349.779462
334.110834 264.117804 344.798942 9.739711 107.030855 71.823748 349.899709
335.117769 276.886153 346.637473 10.005156 107.017324 71.884650 350.020315
336.124313 290.047777 348.459745 10.235682 107.016285 71.948639 350.141254
337.130444 303.625366 350.259900 10.430276 107.027600 72.015687 350.262499
338.136137 317.607284 352.031349 10.587947 107.051126 72.085764 350.384024
339.141367 331.944032 353.766784 10.707740 107.086714 72.158842 350.505804
340.146111 346.550802 355.458221 10.788747 107.134209 72.234895 350.627819
341.150348 1.317020 357.097069 10.830127 107.193453 72.313903 350.750056
342.154061 16.121303 358.674239 10.831122 107.264277 72.395846 350.872501
343.157236 30.848017 0.180278 10.791081 107.346503 72.480702 350.995145
344.159857 45.401004 1.605535 10.709488 107.439933 72.568444 351.117972
345.161911 59.711468 2.940348 10.585985 107.544359 72.659039 351.240962
346.163381 73.739368 4.175248 10.420405 107.659557 72.752448 351.364091
347.164257 87.469770 5.301167 10.212803 107.785298 72.848627 351.487334
348.164529 100.906479 6.309647 9.963482 107.921349 72.947533 351.610662
349.164193 114.065209 7.193031 9.673020 108.067480 73.049125 351.734050
350.163252 126.967812 7.944661 9.342293 108.223466 73.153363 351.857473
351.161711 139.638327 8.559052 8.972494 108.389085 73.260211 351.980904
352.159581 152.101002 9.032071 8.565147 108.564125 73.369637 352.104321
353.156877 164.380019 9.361115 8.122114 108.748381 73.481612 352.227727
354.153614 176.500473 9.545286 7.645602 108.941654 73.596107 352.351122
355.149810 188.490076 9.585562 7.138156 109.143752 73.713097 352.474489
356.145480 200.381100 9.484965 6.602650 109.354489 73.832556 352.597807
357.140640 212.212133 9.248698 6.042266 109.573682 73.954459 352.721064
358.135301 224.029355 8.884243 5.460468 109.801154 74.078777 352.844242
359.129472 235.887092 8.401394 4.860972 110.036732 74.205482 352.967328
0.123162 247.847474 7.812205 4.247701 110.280246 74.334546 353.090301
1.116372 259.978988 7.130823 3.624741 110.531529 74.465937 353.213144
2.109103 272.353665 6.373218 2.996285 110.790419 74.599623 353.335834
3.101352 285.042555 5.556787 2.366583 111.056756 74.735569 353.458349
4.093114 298.109190 4.699862 1.739878 111.330386 74.873743 353.580664
5.084378 311.600924 3.821154 1.120349 111.611156 75.014109 353.702754
6.075132 325.538722 2.939168 0.512056 111.898921 75.156633 353.824595
7.065363 339.906990 2.071639 359.918889 112.193543 75.301285 353.946166
8.055058 354.646361 1.235031 359.344527 112.494887 75.448038 354.067450
9.044206 9.653119 0.444137 358.792401 112.802826 75.596870 354.188436
10.032795 24.788124 359.711791 358.265672 113.117231 75.747759 354.309115
11.020811 39.895143 359.048716 357.767207 113.437967 75.900681 354.429474
12.008236 54.824322 358.463482 357.299578 113.764892 76.055604 354.549498
12.995051 69.453813 357.962579 356.865049 114.097853 76.212490 354.669165
13.981235 83.703313 357.550554 356.465582 114.436691 76.371296 354.788448
14.966774 97.537139 357.230224 356.102838 114.781247 76.531977 354.907319
15.951658 110.958598 357.002898 355.778185 115.131368 76.694491 355.025752
16.935885 123.999640 356.868622 355.492707 115.486905 76.858799 355.143727
17.919459 136.709611 356.826415 355.247213 115.847719 77.024865 355.261222
18.902390 149.145550 356.874484 355.042256 116.213676 77.192660 355.378223
19.884691 161.365073 357.010427 354.878144 116.584654 77.362155 355.494717
20.866381 173.421914 357.231399 354.754967 116.960535 77.533324 355.610691
21.847479 185.363800 357.534261 354.672612 117.341206 77.706143 355.726134
22.828005 197.232190 357.915698 354.630786 117.726563 77.880589 355.841036
23.807978 209.063432 358.372316 354.629039 118.116503 78.056639 355.955384
24.787417 220.890888 358.900717 354.666780 118.510929 78.234269 356.069167
25.766341 232.747600 359.497560 354.743301 118.909745 78.413454 356.182368
26.744763 244.669041 0.159601 354.857791 119.312862 78.594169 356.294973
27.722697 256.695501 0.883730 355.009359 119.720190 78.776387 356.406962
28.700154 268.873649 1.666985 355.197046 120.131643 78.960078 356.518316
29.677140 281.256851 2.506574 355.419839 120.547137 79.145215 356.629013
30.653662 293.903755 3.399881 355.676687 120.966592 79.331768 356.739030
31.629723 306.874685 4.344467 355.966512 121.389933 79.519706 356.848344
32.605326 320.225351 5.338075 356.288216 121.817085 79.709002 356.956934
33.580469 333.997602 6.378624 356.640694 122.247983 79.899629 357.064777
34.555154 348.207609 7.464208 357.022842 122.682563 80.091564 357.171857
35.529380 2.833184 8.593093 357.433564 123.120770 80.284786 357.278161
36.503146 17.803884 9.763710 357.871783 123.562552 80.479281 357.383678
37.476446 32.999100 10.974643 358.336442 124.007853 80.675031 357.488401
38.449271 48.258647 12.224625 358.826511 124.456615 80.872016 357.592317
39.421600 63.406103 13.512527 359.340993 124.908765 81.070206 357.695408
40.393411 78.278646 14.837352 359.878925 125.364223 81.269567 357.797649
41.364680 92.753140 16.198233 0.439388 125.822901 81.470057 357.899014
42.335388 106.760175 17.594428 1.021503 126.284712 81.671639 357.999474
43.305525 120.284171 19.025317 1.624435 126.749573 81.874276 358.099007
44.275089 133.353451 20.490392 2.247392 127.217406 82.077936 358.197594
45.244086 146.026146 21.989249 2.889616 127.688142 82.282595 358.295221
46.212528 158.376522 23.521581 3.550384 128.161715 82.488230 358.391873
47.180430 170.484021 25.087164 4.229001 128.638066 82.694819 358.487542
48.147811 182.425506 26.685853 4.924801 129.117140 82.902344 358.582218
49.114691 194.270350 28.317566 5.637147 129.598883 83.110787 358.675891
50.081091 206.077789 29.982275 6.365421 130.083247 83.320131 358.768551
51.047033 217.896086 31.679996 7.109031 130.570185 83.530357 358.860188
52.012537 229.763192 33.410768 7.867407 131.059649 83.741445 358.950788
52.977623 241.708709 35.174638 8.639996 131.551597 83.953376 359.040337
53.942309 253.756874 36.971646 9.426267 132.045985 84.166128 359.128819
54.906613 265.930205 38.801794 10.225704 132.542770 84.379678 359.216216
55.870550 278.253229 40.665025 11.037809 133.041914 84.594002 359.302509
56.834133 290.755605 42.561190 11.862100 133.543376 84.809076 359.387676
57.797375 303.473874 44.490016 12.698110 134.047122 85.024876 359.471696
58.760288 316.451079 46.451065 13.545390 134.553119 85.241378 359.554549
59.722885 329.733557 48.443692 14.403504 135.061337 85.458562 359.636217
60.685176 343.364366 50.467004 15.272033 135.571754 85.676407 359.716683
61.647173 357.373169 52.519811 16.150576 136.084348 85.894899 359.795934
62.608886 11.763371 54.600584 17.038742 136.599106 86.114024 359.873960
63.570325 26.498948 56.707412 17.936160 137.116012 86.333772 359.950754
64.531489 41.495591 58.837971 18.842470 137.635049 86.554129 0.026309
65.492371 56.621922 60.989497 19.757321 138.156194 86.775076 0.100610
66.452954 71.714540 63.158795 20.680376 138.679411 86.996586 0.173640
67.413215 86.604815 65.342247 21.611315 139.204655 87.218626 0.245373
68.373127 101.148778 67.535868 22.549834 139.731878 87.441160 0.315785
69.332670 115.249460 69.735452 23.495652 140.261029 87.664153 0.384852
70.291833 128.865476 71.936394 24.448513 140.792062 87.887577 0.452553
71.250613 142.006625 74.134162 25.408181 141.324936 88.111406 0.518877
72.209015 154.721804 76.324169 26.374440 141.859616 88.335622 0.583813
73.167049 167.084845 78.501938 27.347087 142.396072 88.560207 0.647355
74.124732 179.181868 80.663202 28.325930 142.934275 88.785147 0.709495
75.082079 191.101502 82.803988 29.310786 143.474198 89.010427 0.770228
76.039111 202.927910 84.920688 30.301481 144.015819 89.236033 0.829548
76.995845 214.736077 87.010089 31.297848 144.559113 89.461951 0.887447
77.952303 226.588806 89.069404 32.299726 145.104058 89.688163 0.943917
78.908504 238.535161 91.096260 33.306957 145.650632 89.914655 0.998949
79.864468 250.610321 93.088686 34.319390 146.198813 90.141407 1.052530
80.820213 262.836941 95.045076 35.336877 146.748580 90.368401 1.104646
81.775758 275.228050 96.964152 36.359272 147.299913 90.595616 1.155283
82.731121 287.791189 98.844918 37.386433 147.852791 90.823030 1.204424
83.686319 300.533153 100.686610 38.418221 148.407197 91.050622 1.252053
84.641372 313.464322 102.488656 39.454500 148.963116 91.278371 1.298152
85.596298 326.601399 104.250629 40.495137 149.520538 91.506259 1.342709
86.551117 339.967504 105.972208 41.540006 150.079455 91.734269 1.385711
87.505851 353.588836 107.653143 42.588982 150.639866 91.962388 1.427150
88.460518 7.487648 109.293223 43.641944 151.201771 92.190606 1.467020
89.415138 21.672064 110.892242 44.698774 151.765175 92.418914 1.505319
90.369725 36.124487 112.449977 45.759356 152.330079 92.647304 1.542043
91.324283 50.791865 113.966160 46.823570 152.896482 92.875766 1.577186
92.278808 65.582303 115.440461 47.891297 153.464375 93.104306 1.610739
93.233285 80.371816 116.872467 48.962413 154.033738 93.333031 1.642686
94.187693 95.021707 118.261677 50.036800 154.604546 93.560996 1.673009
95.142007 109.401975 119.607488 51.114345 155.176769 93.789508 1.701690
96.096209 123.412951 120.909199 52.194948 155.750377 94.017881 1.728714
97.050286 136.998419 122.165998 53.278519 156.325345 94.246132 1.754071
98.004233 150.148031 123.376964 54.364987 156.901651 94.474248 1.777757
98.958054 162.891298 124.541054 55.454285 157.479279 94.702217 1.799773
99.911756 175.287329 125.657101 56.546358 158.058212 94.930025 1.820120
100.865350 187.413918 126.723808 57.641155 158.638439 95.157658 1.838801
101.818850 199.357986 127.739744 58.738626 159.219946 95.385104 1.855819
102.772271 211.207973 128.703344 59.838728 159.802723 95.612350 1.871176
103.725628 223.047968 129.612905 60.941415 160.386758 95.839379 1.884872
104.678937 234.953139 130.466596 62.046644 160.972039 96.066177 1.896906
105.632215 246.986149 131.262457 63.154376 161.558554 96.292726 1.907278
106.585476 259.194530 131.998414 64.264567 162.146291 96.519007 1.915984
107.538739 271.609262 132.672289 65.377178 162.735238 96.745000 1.923018
108.492020 284.245007 133.281821 66.492169 163.325383 96.970684 1.928376
109.445337 297.102294 133.824693 67.609500 163.916716 97.196037 1.932050
110.398709 310.171592 134.298563 68.729131 164.509229 97.421038 1.934035
111.352160 323.438552 134.701110 69.851026 165.102917 97.645667 1.934325
112.305714 336.889159 135.030083 70.975149 165.697782 97.869907 1.932920
113.259397 350.513289 135.283362 72.101467 166.293828 98.093746 1.929823
114.213237 4.305437 135.459038 73.229946 166.891066 98.317170 1.925039
115.167262 18.262029 135.555490 74.360554 167.489506 98.540171 1.918576
116.121494 32.375696 135.571491 75.493256 168.089162 98.762736 1.910443
117.075948 46.627810 135.506317 76.628010 168.690040 98.984852 1.900648
118.030630 60.981561 135.359873 77.764771 169.292145 99.206499 1.889194
118.985539 75.378261 135.132825 78.903488 169.895472 99.427651 1.876082
119.940661 89.739243 134.826750 80.044103 170.500009 99.648277 1.861307
120.895978 103.974056 134.444269 81.186562 171.105741 99.868345 1.844868
121.851472 117.993286 133.989187 82.330810 171.712650 100.087820 1.826760
122.807124 131.722325 133.466606 83.476801 172.320718 100.306673 1.806988
123.762925 145.112136 132.883001 84.624498 172.929933 100.524880 1.785559
124.718868 158.144610 132.246259 85.773873 173.540283 100.742419 1.762487
125.674952 170.832395 131.565649 86.924903 174.151762 100.959274 1.737789
126.631182 183.214714 130.851740 88.077572 174.764362 101.175428 1.711483
127.587563 195.351185 130.116247 89.231866 175.378079 101.390867 1.683589
128.544103 207.315250 129.371810 90.387772 175.992906 101.605573 1.654124
129.500810 219.188064 128.631728 91.545279 176.608836 101.819531 1.623107
130.457693 231.053100 127.909645 92.704376 177.225863 102.032721 1.590555
131.414762 242.991309 127.219221 93.865051 177.843979 102.245125 1.556482
132.372026 255.076599 126.573798 95.027293 178.463176 102.456720 1.520903
133.329497 267.371488 125.986102 96.191092 179.083445 102.667485 1.483832
134.287185 279.923046 125.467966 97.356437 179.704778 102.877395 1.445280
135.245103 292.759580 125.030131 98.523316 180.327166 103.086427 1.405260
136.203267 305.888785 124.682086 99.691721 180.950604 103.294556 1.363782
137.161696 319.298072 124.431989 100.861643 181.575086 103.501758 1.320859
138.120412 332.957461 124.286629 102.033076 182.200614 103.708013 1.276508
139.079443 346.824673 124.251453 103.206018 182.827196 103.913303 1.230748
140.038823 0.851296 124.330612 104.380469 183.454843 104.117613 1.183603
140.998583 14.988453 124.527043 105.556428 184.083572 104.320932 1.135101
141.958755 29.190591 124.842555 106.733890 184.713400 104.523244 1.085269
142.919362 43.416712 125.277923 107.912845 185.344340 104.724534 1.034133
143.880418 57.629297 125.832972 109.093277 185.976402 104.924779 0.981719
144.841930 71.791942 126.506656 110.275161 186.609588 105.123951 0.928045
145.803895 85.867047 127.297116 111.458465 187.243895 105.322016 0.873129
146.766301 99.814815 128.201732 112.643154 187.879315 105.518938 0.816988
147.729135 113.594264 129.217155 113.829194 188.515839 105.714681 0.759641
148.692383 127.166227 130.339335 115.016550 189.153456 105.909211 0.701108
149.656031 140.497630 131.563542 116.205195 189.792158 106.102496 0.641417
150.620069 153.565957 132.884391 117.395106 190.431939 106.294510 0.580598
151.584491 166.362861 134.295882 118.586265 191.072795 106.485229 0.518688
152.549294 178.896256 135.791449 119.778657 191.714724 106.674631 0.455725
153.514476 191.190745 137.364045 120.972274 192.357724 106.862698 0.391748
154.480036 203.286593 139.006235 122.167103 193.001790 107.049407 0.326795
155.445976 215.237680 140.710325 123.363138 193.646921 107.234737 0.260905
156.412295 227.108797 142.468503 124.560369 194.293110 107.418666 0.194115
157.378995 238.972573 144.272983 125.758786 194.940352 107.601169 0.126459
158.346078 250.906055 146.116157 126.958380 195.588639 107.782219 0.057973
159.313544 262.986882 147.990725 128.159142 196.237966 107.961791 359.988690
160.281396 275.288852 149.889813 129.361062 196.888322 108.139856 359.918640
161.249639 287.876745 151.807062 130.564130 197.539701 108.316385 359.847855
162.218277 300.800472 153.736687 131.768339 198.192094 108.491348 359.776366
163.187321 314.088979 155.673518 132.973682 198.845496 108.664717 359.704203
164.156784 327.744870 157.613000 134.180154 199.499905 108.836465 359.631399
165.126689 341.741121 159.551190 135.387758 200.155325 109.006568 359.557990
166.097062 356.021399 161.484725 136.596499 200.811764 109.175004 359.484015
167.067938 10.504949 163.410777 137.806385 201.469240 109.341759 359.409519
168.039352 25.095812 165.327008 139.017425 202.127770 109.506814 359.334547
169.011335 39.694672 167.231512 140.229620 202.787374 109.670150 359.259143
169.983911 54.210609 169.122758 141.442967 203.448063 109.831741 359.183349
170.957093 68.569981 170.999546 142.657451 204.109844 109.991554 359.107200
171.930883 82.720795 172.860941 143.873050 204.772718 110.149552 359.030729
172.905278 96.632477 174.706246 145.089735 205.436681 110.305692 358.953967
173.880270 110.292274 176.534980 146.307477 206.101727 110.459934 358.876947
174.855846 123.700109 178.346831 147.526247 206.767850 110.612237 358.799705
175.831998 136.863546 180.141627 148.746019 207.435046 110.762565 358.722279
176.808715 149.794004 181.919313 149.966768 208.103313 110.910885 358.644713
177.785989 162.504707 183.679927 151.188474 208.772648 111.057167 358.567055
178.763811 175.010353 185.423585 152.411119 209.443051 111.201384 358.489352
179.742177 187.328127 187.150459 153.634686 210.114522 111.343510 358.411655
180.721079 199.479504 188.860764 154.859161 210.787060 111.483518 358.334014
181.700510 211.492266 190.554746 156.084528 211.460662 111.621384 358.256477
182.680464 223.402250 192.232672 157.310771 212.135323 111.757079 358.179090
183.660932 235.254471 193.894818 158.537875 212.811039 111.890576 358.101898
184.641906 247.103441 195.541467 159.765824 213.487802 112.021843 358.024943
185.623380 259.012542 197.172897 160.994600 214.165605 112.150850 357.948266
186.605345 271.052394 198.789380 162.224187 214.844437 112.277565 357.871905
187.587794 283.298023 200.391176 163.454568 215.524291 112.401957 357.795897
188.570723 295.824582 201.978527 164.685728 216.205157 112.523991 357.720280
189.554128 308.701305 203.551657 165.917652 216.887026 112.643638 357.645088
190.538011 321.983468 205.110766 167.150330 217.569893 112.760865 357.570357
191.522379 335.702639 206.656031 168.383754 218.253755 112.875644 357.496124
192.507246 349.856364 208.187601 169.617923 218.938616 112.987951 357.422430
193.492637 4.399848 209.705596 170.852842 219.624486 113.097765 357.349317
194.478582 19.243282 211.210102 172.088520 220.311381 113.205069 357.276833
195.465113 34.258321 212.701161 173.324967 220.999319 113.309844 357.205023
196.452260 49.294687 214.178764 174.562186 221.688315 113.412065 357.133929
197.440044 64.203439 215.642838 175.800174 222.378379 113.511703 357.063589
198.428475 78.859820 217.093240 177.038916 223.069514 113.608718 356.994032
199.417554 93.178587 218.529752 178.278390 223.761718 113.703066 356.925286
200.407279 107.118448 219.952077 179.518570 224.454985 113.794705 356.857377
201.397640 120.677002 221.359831 180.759432 225.149311 113.883593 356.790337
202.388632 133.880247 222.752535 182.000952 225.844694 113.969694 356.724199
203.380246 146.770860 224.129604 183.243109 226.541133 114.052974 356.658999
204.372475 159.398043 225.490335 184.485883 227.238627 114.133405 356.594779
205.365310 171.810180 226.833890 185.729257 227.937178 114.210961 356.531578
206.358744 184.050516 228.159280 186.973214 228.636786 114.285618 356.469439
207.352766 196.155565 229.465346 188.217736 229.337450 114.357352 356.408402
208.347364 208.155732 230.750735 189.462807 230.039168 114.426140 356.348507
209.342527 220.077561 232.013878 190.708409 230.741936 114.491960 356.289789
210.338240 231.946962 233.252960 191.954522 231.445749 114.554787 356.232283
211.334486 243.792784 234.465889 193.201126 232.150597 114.614598 356.176020
212.331250 255.650109 235.650262 194.448202 232.856472 114.671367 356.121029
213.328514 267.562756 236.803326 195.695728 233.563362 114.725071 356.067336
214.326262 279.584607 237.921933 196.943684 234.271257 114.775684 356.014966
215.324478 291.779443 239.002491 198.192050 234.980144 114.823183 355.963940
216.323147 304.218939 240.040913 199.440808 235.690013 114.867544 355.914280
217.322258 316.978402 241.032558 200.689941 236.400854 114.908748 355.866009
218.321803 330.129675 241.972173 201.939437 237.112659 114.946776 355.819146
219.321782 343.730713 242.853833 203.189288 237.825426 114.981614 355.773715
220.322199 357.811991 243.670880 204.439493 238.539156 115.013252 355.729741
221.323069 12.361403 244.415880 205.690056 239.253857 115.041683 355.687252
222.324416 27.311877 245.080576 206.940987 239.969541 115.066906 355.646277
223.326263 42.538116 245.655881 208.192296 240.686223 115.088914 355.606843
224.328634 57.868344 246.131898 209.443990 241.403913 115.107698 355.568973
225.331545 73.111451 246.498010 210.696067 242.122615 115.123240 355.532679
226.335003 88.091643 246.743056 211.948517 242.842329 115.135515 355.497972
227.339009 102.677833 246.855629 213.201326 243.563047 115.144496 355.464857
228.343560 116.798134 246.824538 214.454476 244.284765 115.150159 355.433341
229.348653 130.438139 246.639460 215.707953 245.007480 115.152485 355.403438
230.354284 143.628404 246.291822 216.961743 245.731190 115.151465 355.375164
231.360447 156.428172 245.775914 218.215837 246.455897 115.147091 355.348538
232.367138 168.910367 245.090202 219.470224 247.181603 115.139362 355.323582
233.374347 181.150077 244.238751 220.724893 247.908307 115.128280 355.300315
234.382065 193.216824 243.232565 221.979834 248.636009 115.113849 355.278759
235.390280 205.170163 242.090603 223.235035 249.364706 115.096075 355.258932
236.398977 217.057965 240.840138 224.490483 250.094395 115.074964 355.240848
237.408138 228.916908 239.516202 225.746164 250.825067 115.050525 355.224523
238.417743 240.774745 238.159952 227.002060 251.556715 115.022767 355.209965
239.427770 252.653930 236.816045 228.258155 252.289326 114.991698 355.197183
240.438195 264.576035 235.529374 229.514429 253.022887 114.957330 355.186182
241.448993 276.566306 234.341694 230.770864 253.757385 114.919675 355.176965
242.460140 288.657617 233.288723 232.027440 254.492803 114.878747 355.169533
243.471613 300.893167 232.398160 233.284140 255.229128 114.834563 355.163887
244.483388 313.327300 231.688817 234.540947 255.966346 114.787144 355.160026
245.495448 326.023901 231.170793 235.797849 256.704444 114.736513 355.157950
246.507777 339.051775 230.846448 237.054835 257.443415 114.682698 355.157663
247.520367 352.476363 230.711834 238.311902 258.183253 114.625734 355.159165
248.533216 6.347394 230.758295 239.569048 258.923957 114.565659 355.162464
249.546326 20.683031 230.973994 240.826281 259.665531 114.502515 355.167565
250.559711 35.453280 231.345234 242.083610 260.407983 114.436347 355.174476
251.573382 50.568379 231.857506 243.341044 261.151318 114.367198 355.183201
252.587352 65.879826 232.496275 244.598590 261.895541 114.295106 355.193739
253.601629 81.199095 233.247522 245.856250 262.640648 114.220101 355.206079
254.616218 96.331111 234.098090 247.114019 263.386633 114.142212 355.220209
255.631119 111.110700 235.035885 248.371891 264.133489 114.061464 355.236113
256.646334 125.428315 236.049961 249.629859 264.881209 113.977892 355.253780
257.661862 139.238071 237.130539 250.887922 265.629790 113.891536 355.273206
258.677705 152.550400 238.268958 252.146079 266.379233 113.802445 355.294389
259.693864 165.416651 239.457608 253.404330 267.129540 113.710677 355.317332
260.710334 177.912428 240.689839 254.662676 267.880712 113.616292 355.342038
261.727110 190.123527 241.959870 255.921114 268.632748 113.519354 355.368508
262.744182 202.135601 243.262692 257.179642 269.385644 113.419930 355.396743
263.761537 214.027277 244.593980 258.438252 270.139397 113.318088 355.426742
264.779159 225.865987 245.950013 259.696937 270.893997 113.213899 355.458500
265.797027 237.705962 247.327595 260.955687 271.649435 113.107435 355.492011
266.815120 249.588062 248.723989 262.214489 272.405698 112.998767 355.527266
267.833412 261.541277 250.136858 263.473329 273.162771 112.887971 355.564254
268.851876 273.585770 251.564211 264.732191 273.920636 112.775121 355.602962
269.870482 285.737110 253.004361 265.991058 274.679275 112.660297 355.643376
270.889201 298.011083 254.455883 267.249912 275.438670 112.543577 355.685478
271.908005 310.428266 255.917580 268.508738 276.198803 112.425046 355.729255
272.926866 323.017407 257.388456 269.767521 276.959657 112.304789 355.774691
273.945762 335.816722 258.867691 271.026250 277.721219 112.182898 355.821772
274.964675 348.872349 260.354615 272.284918 278.483477 112.059468 355.870487
275.983588 2.233363 261.848694 273.543521 279.246425 111.934598 355.920827
277.002495 15.943017 263.349511 274.802058 280.010058 111.808389 355.972783
278.021392 30.026549 264.856749 276.060535 280.774376 111.680945 356.026350
279.040278 44.477126 266.370182 277.318954 281.539378 111.552368 356.081517
280.059154 59.243570 267.889653 278.577321 282.305063 111.422757 356.138273
281.078023 74.225288 269.415072 279.835637 283.071425 111.292204 356.196600
282.096883 89.279557 270.946400 281.093899 283.838455 111.160794 356.256475
283.115735 104.242213 272.483644 282.352106 284.606142 111.028609 356.317871
284.134580 118.956244 274.026858 283.610259 285.374476 110.895733 356.380763
285.153422 133.298292 275.576135 284.868363 286.143447 110.762252 356.445129
286.172267 147.194519 277.131602 286.126424 286.913054 110.628261 356.510956
287.191125 160.623252 278.693422 287.384436 287.683294 110.493862 356.578234
288.210002 173.607530 280.261777 288.642397 288.454167 110.359160 356.646956
289.228899 186.202886 281.836872 289.900315 289.225674 110.224263 356.717114
290.247815 198.484710 283.418925 291.158198 289.997820 110.089279 356.788700
291.266744 210.537538 285.008164 292.416047 290.770606 109.954315 356.861704
292.285676 222.446862 286.604826 293.673861 291.544023 109.819477 356.936113
293.304596 234.293214 288.209155 294.931633 292.318059 109.684871 357.011912
294.323487 246.148026 289.821392 296.189356 293.092697 109.550601 357.089084
295.342328 258.070895 291.441782 297.447018 293.867921 109.416770 357.167611
296.361095 270.108110 293.070561 298.704605 294.643709 109.283479 357.247472
297.379762 282.292517 294.707956 299.962102 295.420044 109.150828 357.328645
298.398300 294.644813 296.354183 301.219491 296.196903 109.018917 357.411107
299.416681 307.176261 298.009440 302.476755 296.974264 108.887845 357.494834
300.434874 319.892458 299.673901 303.733877 297.752106 108.757712 357.579805
301.452854 332.797458 301.347714 304.990842 298.530412 108.628618 357.665998
302.470595 345.897253 303.030987 306.247637 299.309166 108.500664 357.753397
303.488079 359.201572 304.723784 307.504254 300.088354 108.373955 357.841985
304.505289 12.723145 306.426115 308.760686 300.867969 108.248592 357.931748
305.522213 26.474053 308.137923 310.016929 301.648001 108.124676 358.022673
306.538842 40.459369 309.859064 311.272980 302.428445 108.002304 358.114746
307.555168 54.669152 311.589288 312.528835 303.209293 107.881565 358.207950
308.571183 69.070788 313.328221 313.784488 303.990535 107.762544 358.302264
309.586880 83.604405 315.075336 315.039930 304.772158 107.645316 358.397663
310.602254 98.184025 316.829928 316.295153 305.554147 107.529947 358.494117
311.617301 112.705738 318.591086 317.550148 306.336488 107.416501 358.591598
312.632023 127.061569 320.357656 318.804910 307.119170 107.305043 358.690077
313.646429 141.155296 322.128202 320.059441 307.902186 107.195639 358.789534
314.660530 154.915693 323.900959 321.313747 308.685534 107.088358 358.889952
315.674341 168.304093 325.673772 322.567837 309.469215 106.983273 358.991319
316.687875 181.315624 327.444042 323.821720 310.253231 106.880459 359.093624
317.701144 193.975559 329.208655 325.075404 311.037582 106.779988 359.196858
318.714151 206.332972 330.963913 326.328894 311.822264 106.681930 359.301008
319.726898 218.453628 332.705469 327.582190 312.607269 106.586352 359.406059
320.739380 230.413307 334.428258 328.835289 313.392588 106.493316 359.511995
321.751589 242.292028 336.126436 330.088186 314.178208 106.402881 359.618797
322.763514 254.169168 337.793334 331.340872 314.964113 106.315104 359.726444
323.775139 266.119287 339.421420 332.593336 315.750285 106.230036 359.834914
324.786448 278.208464 341.002300 333.845566 316.536704 106.147729 359.944183
325.797419 290.491061 342.526736 335.097547 317.323350 106.068227 0.054227
326.808031 303.007083 343.984714 336.349262 318.110200 105.991577 0.165022
327.818259 315.780417 345.365557 337.600695 318.897231 105.917821 0.276543
328.828080 328.818353 346.658079 338.851828 319.684422 105.847002 0.388767
329.837470 342.112653 347.850799 340.102649 320.471753 105.779163 0.501674
330.846408 355.642149 348.932197 341.353142 321.259209 105.714346 0.615247
331.854878 9.376437 349.891014 342.603299 322.046776 105.652595 0.729470
332.862863 23.279864 350.716586 343.853109 322.834443 105.593949 0.844330
333.870350 37.314900 351.399207 345.102564 323.622199 105.538445 0.959813
334.877324 51.444150 351.930516 346.351653 324.410031 105.486110 1.075901
335.883773 65.630717 352.303893 347.600361 325.197925 105.436967 1.192573
336.889684 79.837205 352.514861 348.848674 325.985865 105.391029 1.309803
337.895044 94.024105 352.561480 350.096575 326.773832 105.348303 1.427564
338.899847 108.148580 352.444713 351.344050 327.561809 105.308791 1.545825
339.904090 122.164543 352.168735 352.591087 328.349781 105.272495 1.664561
340.907777 136.024523 351.741161 353.837680 329.137738 105.239419 1.783747
341.910919 149.683232 351.173140 355.083831 329.925674 105.209567 1.903365
342.913534 163.102162 350.479278 356.329543 330.713589 105.182950 2.023400
343.915641 176.254258 349.677377 357.574828 331.501484 105.159578 2.143842
344.917259 189.127689 348.787943 358.819694 332.289360 105.139462 2.264679
345.918405 201.728062 347.833512 0.064150 333.077218 105.122612 2.385901
346.919092 214.078863 346.837812 1.308202 333.865052 105.109034 2.507495
347.919328 226.220314 345.824836 2.551852 334.652857 105.098734 2.629445
348.919116 238.207052 344.817913 3.795100 335.440621 105.091711 2.751732
349.918458 250.105085 343.838856 5.037941 336.228331 105.087963 2.874339
350.917348 261.988344 342.907264 6.280370 337.015973 105.087486 2.997242
351.915783 273.934944 342.040028 7.522380 337.803528 105.090275 3.120420
352.913752 286.023121 341.251051 8.763961 338.590979 105.096319 3.243849
353.911245 298.326652 340.551180 10.005102 339.378304 105.105611 3.367506
354.908250 310.909622 339.948316 11.245793 340.165483 105.118139 3.491366
355.904751 323.820562 339.447656 12.486021 340.952496 105.133894 3.615409
356.900736 337.086384 339.052022 13.725775 341.739323 105.152867 3.739612
357.896187 350.707067 338.762229 14.965045 342.525946 105.175048 3.863959
358.891093 4.652621 338.577470 16.203822 343.312351 105.200433 3.988434
359.885440 18.863995 338.495665 17.442097 344.098525 105.229016 4.113024
0.879213 33.259018 338.513793 18.679861 344.884455 105.260789 4.237719
1.872398 47.742994 338.628164 19.917101 345.670129 105.295739 4.362500
2.864979 62.221686 338.834655 21.153801 346.455528 105.333845 4.487347
3.856935 76.613266 339.128896 22.389938 347.240632 105.375080 4.612228
4.848251 90.856105 339.506422 23.625491 348.025422 105.419412 4.737114
5.838913 104.911005 339.962786 24.860439 348.809875 105.466804 4.861990
6.828913 118.758481 340.493645 26.094763 349.593976 105.517223 4.986839
7.818254 132.393061 341.094820 27.328454 350.377711 105.570634 5.111633
8.806943 145.816889 341.762335 28.561505 351.161076 105.627009 5.236348
9.794995 159.034447 342.492441 29.793918 351.944066 105.686323 5.360969
10.782429 172.049468 343.281631 31.025698 352.726683 105.748555 5.485482
11.769269 184.864323 344.126640 32.256853 353.508929 105.813682 5.609879
12.755537 197.481574 345.024445 33.487392 354.290807 105.881686 5.734149
13.741254 209.906943 345.972257 34.717323 355.072317 105.952545 5.858281
14.726439 222.152784 346.967514 35.946653 355.853455 106.026236 5.982261
15.711106 234.241176 348.007868 37.175384 356.634216 106.102735 6.106074
16.695265 246.206058 349.091178 38.403518 357.414591 106.182015 6.229701
17.678926 258.094096 350.215496 39.631055 358.194569 106.264048 6.353122
18.662092 269.964286 351.379059 40.857990 358.974137 106.348806 6.476317
19.644767 281.886384 352.580276 42.084322 359.753280 106.436257 6.599263
20.626953 293.938209 353.817718 43.310044 0.531981 106.526372 6.721939
21.608648 306.201703 355.090109 44.535152 1.310226 106.619123 6.844322
22.589850 318.757457 356.396315 45.759640 2.087998 106.714480 6.966390
23.570558 331.677283 357.735334 46.983503 2.865280 106.812415 7.088124
24.550768 345.014693 359.106291 48.206737 3.642057 106.912903 7.209505
25.530475 358.793813 0.508429 49.429338 4.418316 107.015922 7.330518
26.509676 12.998690 1.941101 50.651302 5.194046 107.121452 7.451151
27.488363 27.566550 3.403763 51.872626 5.969236 107.229473 7.571394
28.466527 42.389438 4.895965 53.093300 6.743873 107.339963 7.691233
29.444151 57.327019 6.417344 54.313308 7.517943 107.452894 7.810653
30.421215 72.228931 7.967615 55.532628 8.291424 107.568231 7.929631
31.397696 86.960007 9.546567 56.751229 9.064292 107.685931 8.048140
32.373573 101.419889 11.154060 57.969083 9.836523 107.805949 8.166151
33.348831 115.551578 12.790024 59.186163 10.608098 107.928241 8.283636
34.323466 129.338837 14.454447 60.402447 11.379003 108.052766 8.400573
35.297480 142.796338 16.147372 61.617923 12.149229 108.179488 8.516944
36.270885 155.957347 17.868884 62.832583 12.918777 108.308377 8.632734
37.243700 168.862482 19.619097 64.046426 13.687646 108.439404 8.747933
38.215945 181.551397 21.398142 65.259453 14.455841 108.572544 8.862532
39.187644 194.057916 23.206146 66.471666 15.223365 108.707772 8.976520
40.158820 206.408421 25.043217 67.683069 15.990222 108.845063 9.089888
41.129497 218.622945 26.909422 68.893665 16.756414 108.984392 9.202624
42.099694 230.718196 28.804762 70.103455 17.521939 109.125731 9.314714
43.069431 242.711653 30.729147 71.312439 18.286794 109.269053 9.426141
44.038722 254.625828 32.682360 72.520614 19.050972 109.414327 9.536887
45.007583 266.491949 34.664028 73.727978 19.814465 109.561523 9.646931
45.976024 278.352531 36.673580 74.934526 20.577264 109.710611 9.756254
46.944056 290.262535 38.710205 76.140253 21.339357 109.861560 9.864834
47.911689 302.288983 40.772814 77.345155 22.100735 110.014340 9.972650
48.878931 314.508877 42.859991 78.549228 22.861386 110.168922 10.079682
49.845792 327.005110 44.969956 79.752467 23.621298 110.325280 10.185910
50.812278 339.859843 47.100531 80.954870 24.380462 110.483389 10.291317
51.778398 353.144746 49.249114 82.156435 25.138869 110.643225 10.395887
52.744157 6.907904 51.412666 83.357160 25.896511 110.804770 10.499608
53.709563 21.158528 53.587659 84.557044 26.653381 110.968005 10.602468
54.674614 35.853016 55.770543 85.756083 27.409471 111.132913 10.704458
55.639306 50.888472 57.956735 86.954265 28.164769 111.299472 10.805566
56.603624 66.110153 60.141916 88.151568 28.919258 111.467655 10.905772
57.567545 81.334917 62.321415 89.347961 29.672916 111.637425 11.005051
58.531042 96.384588 64.490492 90.543403 30.425714 111.808740 11.103376
59.494091 111.117047 66.644453 91.737853 31.177630 111.981559 11.200718
60.456676 125.444245 68.778757 92.931274 31.928644 112.155840 11.297050
61.418791 139.334000 70.889120 94.123635 32.678747 112.331551 11.392355
62.380442 152.799783 72.971592 95.314915 33.427937 112.508662 11.486620
63.341642 165.885392 75.022611 96.505096 34.176215 112.687152 11.579834
64.302409 178.649984 77.039034 97.694165 34.923587 112.866998 11.671990
65.262763 191.156264 79.018145 98.882111 35.670059 113.048179 11.763080
66.222727 203.462561 80.957642 100.068924 36.415637 113.230676 11.853096
67.182324 215.618497 82.855610 101.254592 37.160325 113.414467 11.942027
68.141573 227.663661 84.710480 102.439105 37.904126 113.599530 12.029860
69.100497 239.628673 86.520986 103.622449 38.647040 113.785841 12.116582
70.059114 251.538013 88.286110 104.804613 39.389064 113.973375 12.202176
71.017442 263.413957 90.005037 105.985581 40.130197 114.162106 12.286624
71.975498 275.280932 91.677103 107.165338 40.870433 114.352008 12.369908
72.933299 287.169579 93.301755 108.343872 41.609765 114.543056 12.452007
73.890861 299.119922 94.878505 109.521166 42.348189 114.735224 12.532903
74.848199 311.183181 96.406901 110.697209 43.085697 114.928488 12.612577
75.805329 323.421835 97.886490 111.871986 43.822284 115.122825 12.691010
76.762268 335.907563 99.316795 113.045489 44.557944 115.318214 12.768188
77.719033 348.716538 100.697293 114.217708 45.292673 115.514639 12.844096
78.675641 1.921456 102.027395 115.388633 46.026468 115.712081 12.918723
79.632106 15.579828 103.306428 116.558259 46.759326 115.910528 12.992058
80.588442 29.718925 104.533623 117.726577 47.491243 116.109967 13.064093
81.544656 44.319800 105.708103 118.893573 48.222213 116.310383 13.134818
82.500747 59.305575 106.828867 120.059227 48.952225 116.511758 13.204221
83.456702 74.541106 107.894789 121.223504 49.681260 116.714064 13.272282
84.412500 89.849029 108.904610 122.386360 50.409294 116.917270 13.338978
85.368113 105.040131 109.856947 123.547738 51.136298 117.121336 13.404280
86.323514 119.947807 110.750303 124.707581 51.862248 117.326225 13.468164
87.278688 134.453840 111.583080 125.865834 52.587128 117.531905 13.530609
88.233627 148.498308 112.353598 127.022448 53.310931 117.738349 13.591602
89.188336 162.074773 113.060110 128.177379 54.033657 117.945537 13.651138
90.142825 175.217015 113.700824 129.330588 54.755311 118.153453 13.709213
91.097110 187.983710 114.273927 130.482039 55.475901 118.362082 13.765822
92.051209 200.445038 114.777617 131.631695 56.195434 118.571407 13.820961
93.005140 212.672707 115.210149 132.779519 56.913914 118.781411 13.874624
93.958922 224.733418 115.569881 133.925474 57.631346 118.992076 13.926804
94.912573 236.685234 115.855336 135.069522 58.347733 119.203383 13.977489
95.866110 248.576277 116.065270 136.211622 59.063076 119.415311 14.026670
96.819552 260.445280 116.198755 137.351735 59.777374 119.627838 14.074331
97.772915 272.323608 116.255264 138.489819 60.490624 119.840941 14.120460
98.726218 284.238322 116.234772 139.625835 61.202825 120.054599 14.165041
99.679478 296.215815 116.137857 140.759741 61.913973 120.268790 14.208060
100.632716 308.285438 115.965805 141.891500 62.624066 120.483493 14.249502
101.585950 320.482507 115.720715 143.021073 63.333100 120.698687 14.289356
102.539202 332.850079 115.405596 144.148426 64.041074 120.914357 14.327610
103.492495 345.438920 115.024446 145.273524 64.747988 121.130487 14.364255
104.445852 358.305120 114.582312 146.396336 65.453841 121.347063 14.399285
105.399296 11.504807 114.085323 147.516831 66.158633 121.564075 14.432695
106.352848 25.085635 113.540678 148.634977 66.862365 121.781511 14.464482
107.306526 39.075259 112.956602 149.750739 67.565033 121.999362 14.494641
108.260342 53.468288 112.342248 150.864079 68.266631 122.217613 14.523169
109.214296 68.215088 111.707561 151.974946 68.967146 122.436244 14.550055
110.168380 83.217421 111.063099 153.083277 69.666557 122.655230 14.575286
111.122574 98.335537 110.419828 154.188997 70.364837 122.874538 14.598842
112.076853 113.407554 109.788899 155.292019 71.061959 123.094134 14.620705
113.031194 128.276121 109.181419 156.392251 71.757898 123.313985 14.640859
113.985580 142.813418 108.608226 157.489601 72.452639 123.534063 14.659296
114.940002 156.936764 108.079675 158.583976 73.146174 123.754348 14.676014
115.894462 170.612230 107.605458 159.675288 73.838506 123.974824 14.691018
116.848967 183.848733 107.194446 160.763447 74.529637 124.195478 14.704315
117.803525 196.687234 106.854583 161.848361 75.219575 124.416298 14.715911
118.758150 209.189088 106.592821 162.929938 75.908322 124.637267 14.725809
119.712852 221.425898 106.415098 164.008081 76.595884 124.858371 14.734012
120.667645 233.471723 106.326352 165.082692 77.282261 125.079591 14.740521
121.622541 245.397601 106.330563 166.153669 77.967454 125.300909 14.745334
122.577553 257.268031 106.430827 167.220908 78.651463 125.522305 14.748450
123.532696 269.139045 106.629430 168.284301 79.334286 125.743760 14.749865
124.487983 281.057583 106.927936 169.343741 80.015919 125.965257 14.749577
125.443430 293.061986 107.327279 170.399117 80.696361 126.186785 14.747580
126.399055 305.183433 107.827836 171.450318 81.375610 126.408170 14.743874
127.354877 317.448065 108.429505 172.497233 82.053663 126.629519 14.738457
128.310918 329.879428 109.131758 173.539751 82.730520 126.850969 14.731330
129.267203 342.500730 109.933683 174.577762 83.406181 127.072343 14.722496
130.223759 355.336308 110.834013 175.611158 84.080647 127.293638 14.711960
131.180612 8.411691 111.831131 176.639828 84.753921 127.514847 14.699732
132.137790 21.751740 112.923065 177.663660 85.426003 127.735962 14.685820
133.095317 35.376568 114.107468 178.682538 86.096892 127.956973 14.670235
134.053212 49.295407 115.381591 179.696338 86.766581 128.177867 14.652985
135.011487 63.499234 116.742242 180.704926 87.435061 128.398628 14.634077
135.970145 77.953863 118.185758 181.708155 88.102312 128.619232 14.613513
136.929178 92.595963 119.707976 182.705860 88.768310 128.839650 14.591293
137.888572 107.334446 121.304219 183.697862 89.433025 129.059851 14.567413
138.848305 122.058505 122.969314 184.683966 90.096430 129.279801 14.541872
139.808360 136.651224 124.697620 185.663963 90.758498 129.499470 14.514676
140.768721 151.005406 126.483091 186.637637 91.419213 129.718833 14.485836
141.729379 165.037370 128.319363 187.604761 92.078566 129.937872 14.455371
142.690332 178.695515 130.199859 188.565099 92.736552 130.156572 14.423303
143.651581 191.962662 132.117910 189.518405 93.393171 130.374919 14.389658
144.613127 204.853194 134.066887 190.464419 94.048424 130.592897 14.354457
145.574974 217.407021 136.040327 191.402873 94.702308 130.810490 14.317724
146.537126 229.682378 138.032057 192.333484 95.354822 131.027679 14.279476
147.499587 241.748849 140.036289 193.255960 96.005962 131.244443 14.239731
148.462363 253.681338 142.047702 194.169998 96.655721 131.460760 14.198507
149.425460 265.555155 144.061490 195.075280 97.304096 131.676608 14.155819
150.388885 277.442111 146.073388 195.971480 97.951080 131.891964 14.111682
151.352647 289.407427 148.079679 196.858259 98.596666 132.106804 14.066113
152.316758 301.507293 150.077175 197.735267 99.240849 132.321107 14.019128
153.281231 313.787031 152.063194 198.602142 99.883624 132.534851 13.970746
154.246084 326.279896 154.035520 199.458515 100.524987 132.748015 13.920985
155.211337 339.006644 155.992348 200.304004 101.164935 132.960583 13.869869
156.177016 351.975968 157.932241 201.138220 101.803468 133.172539 13.817422
157.143148 5.185785 159.854100 201.960766 102.440585 133.383871 13.763672
158.109764 18.625200 161.757105 202.771230 103.076287 133.594567 13.708649
159.076892 32.276737 163.640669 203.569187 103.710569 133.804614 13.652385
160.044556 46.118291 165.504402 204.354195 104.343425 134.013997 13.594907
161.012775 60.124245 167.348070 205.125787 104.974840 134.222697 13.536243
161.981558 74.265409 169.171568 205.883470 105.604793 134.430689 13.476417
162.950906 88.507814 170.974892 206.626722 106.233257 134.637944 13.415449
163.920815 102.810882 172.758120 207.354991 106.860199 134.844427 13.353359
164.891271 117.125892 174.521390 208.067689 107.485585 135.050105 13.290168
165.862261 131.395842 176.264889 208.764197 108.109381 135.254944 13.225899
166.833771 145.557556 177.988841 209.443864 108.731558 135.458914 13.160584
167.805790 159.546318 179.693497 210.106002 109.352094 135.661991 13.094259
168.778308 173.302424 181.379123 210.749892 109.970971 135.864154 13.026965
169.751319 186.778329 183.045989 211.374778 110.588176 136.065385 12.958746
170.724818 199.944745 184.694362 211.979871 111.203698 136.265665 12.889649
171.698798 212.794401 186.324498 212.564345 111.817524 136.464974 12.819715
172.673255 225.342936 187.936633 213.127341 112.429643 136.663290 12.748985
173.648181 237.627195 189.530984 213.667970 113.040039 136.860588 12.677498
174.623573 249.701746 191.107737 214.185314 113.648699 137.056843 12.605289
175.599426 261.634491 192.667049 214.678428 114.255605 137.252028 12.532395
176.575738 273.502041 194.209041 215.146342 114.860743 137.446115 12.458849
177.552508 285.385172 195.733795 215.588065 115.464097 137.639077 12.384688
178.529739 297.364380 197.241351 216.002587 116.065650 137.830886 12.309945
179.507432 309.515340 198.731700 216.388884 116.665388 138.021518 12.234658
180.485597 321.904097 200.204781 216.745924 117.263298 138.210946 12.158862
181.464246 334.581951 201.660478 217.072675 117.859367 138.399149 12.082597
182.443394 347.580349 203.098614 217.368110 118.453587 138.586105 12.005904
183.423064 0.906609 204.518943 217.631222 119.045947 138.771798 11.928827
184.403282 14.541708 205.921146 217.861026 119.636441 138.956210 11.851411
185.384077 28.441500 207.304819 218.056572 120.225060 139.139326 11.773704
186.365477 42.542135 208.669461 218.216949 120.811788 139.321129 11.695750
187.347503 56.769172 210.014462 218.341295 121.396604 139.501595 11.617592
188.330171 71.048315 211.339089 218.428801 121.979478 139.680697 11.539269
189.313488 85.314858 212.642471 218.478724 122.560373 139.858400 11.460814
190.297453 99.519295 213.923585 218.490398 123.139243 140.034666 11.382261
191.282062 113.628029 215.181244 218.463248 123.716040 140.209456 11.303642
192.267305 127.619884 216.414076 218.396813 124.290718 140.382733 11.224994
193.253173 141.480291 217.620504 218.290757 124.863231 140.554460 11.146358
194.239657 155.195407 218.798726 218.144897 125.433539 140.724609 11.067779
195.226748 168.748100 219.946685 217.959219 126.001603 140.893151 10.989308
196.214436 182.116945 221.062039 217.733907 126.567389 141.060061 10.910997
197.202713 195.278429 222.142126 217.469357 127.130866 141.225315 10.832900
198.191566 208.211599 223.183928 217.166211 127.692002 141.388889 10.755067
199.180983 220.903726 224.184029 216.825372 128.250762 141.550755 10.677547
200.170948 233.355424 225.138574 216.448030 128.807114 141.710885 10.600387
201.161448 245.584048 226.043226 216.035679 129.361022 141.869247 10.523629
202.152468 257.624910 226.893122 215.590129 129.912450 142.025809 10.447313
203.143994 269.530460 227.682826 215.113516 130.461360 142.180540 10.371478
204.136014 281.367967 228.406294 214.608302 131.007718 142.333405 10.296162
205.128519 293.216182 229.056840 214.077267 131.551486 142.484374 10.221404
206.121500 305.161266 229.627122 213.523496 132.092629 142.633415 10.147239
207.114955 317.291906 230.109146 212.950358 132.631112 142.780499 10.073707
208.108882 329.693303 230.494319 212.361478 133.166903 142.925596 10.000846
209.103285 342.439634 230.773540 211.760702 133.699970 143.068682 9.928694
210.098173 355.584895 230.937378 211.152055 134.230282 143.209733 9.857294
211.093561 9.152844 230.976343 210.539692 134.757813 143.348727 9.786688
212.089470 23.128116 230.881278 209.927846 135.282533 143.485646 9.716921
213.085924 37.451886 230.643915 209.320767 135.804410 143.620471 9.648034
214.082945 52.025702 230.257592 208.722656 136.323407 143.753176 9.580067
215.080552 66.725054 229.718155 208.137600 136.839475 143.883734 9.513056
216.078756 81.420077 229.025021 207.569515 137.352552 144.012107 9.447029
217.077562 95.997005 228.182315 207.022087 137.862570 144.138254 9.382010
218.076968 110.373382 227.199990 206.498734 138.369453 144.262131 9.318025
219.076970 124.503282 226.094694 206.002578 138.873123 144.383696 9.255099
220.077563 138.373224 224.890204 205.536419 139.373503 144.502910 9.193264
221.078742 151.992434 223.617158 205.102729 139.870520 144.619739 9.132555
222.080501 165.381545 222.311962 204.703647 140.364102 144.734153 9.073013
223.082832 178.562840 221.014860 204.340979 140.854179 144.846124 9.014676
224.085725 191.553718 219.767353 204.016210 141.340683 144.955625 8.957587
225.089167 204.363977 218.609336 203.730519 141.823542 145.062630 8.901784
226.093143 216.996680 217.576398 203.484792 142.302686 145.167109 8.847303
227.097634 229.451781 216.697699 203.279646 142.778042 145.269033 8.794177
228.102617 241.731269 215.994684 203.115453 143.249536 145.368372 8.742434
229.108071 253.844513 215.480709 202.992359 143.717090 145.465091 8.692101
230.113974 265.812642 215.161460 202.910314 144.180628 145.559160 8.643202
231.120302 277.671322 215.035953 202.869088 144.640072 145.650544 8.595757
232.127037 289.471739 215.097850 202.868300 145.095345 145.739214 8.549788
233.134158 301.279924 215.336864 202.907435 145.546368 145.825138 8.505314
234.141652 313.174661 215.740085 202.985868 145.993064 145.908288 8.462357
235.149504 325.244009 216.293133 203.102877 146.435358 145.988639 8.420936
236.157707 337.580189 216.981076 203.257666 146.873172 146.066165 8.381071
237.166255 350.272269 217.789124 203.449381 147.306433 146.140847 8.342785
238.175148 3.396057 218.703118 203.677123 147.735067 146.212666 8.306099
239.184392 17.001130 219.709840 203.939959 148.159000 146.281606 8.271037
240.193999 31.096410 220.797188 204.236936 148.578158 146.347653 8.237623
241.203982 45.638006 221.954252 204.567085 148.992459 146.410792 8.205877
242.214356 60.525201 223.171309 204.929420 149.401816 146.471003 8.175816
243.225133 75.609975 224.439776 205.322942 149.806125 146.528261 8.147452
244.236321 90.720676 225.752134 205.746636 150.205270 146.582533 8.120788
245.247920 105.693084 227.101840 206.199478 150.599121 146.633782 8.095825
246.259932 120.397647 228.483232 206.680442 150.987542 146.681972 8.072566
247.272356 134.754073 229.891437 207.188503 151.370396 146.727072 8.051018
248.285192 148.731495 231.322282 207.722655 151.747545 146.769055 8.031193
249.298439 162.338422 232.772203 208.281907 152.118854 146.807902 8.013110
250.312095 175.608595 234.238175 208.865292 152.484187 146.843598 7.996785
251.326153 188.587450 235.717630 209.471869 152.843409 146.876127 7.982240
252.340602 201.321665 237.208402 210.100724 153.196379 146.905476 7.969490
253.355428 213.852509 238.708669 210.750973 153.542958 146.931632 7.958549
254.370612 226.212851 240.216907 211.421762 153.883002 146.954581 7.949428
255.386131 238.427250 241.731847 212.112268 154.216364 146.974307 7.942134
256.401960 250.514391 243.252439 212.821700 154.542897 146.990797 7.936673
257.418073 262.491015 244.777827 213.549298 154.862450 147.004036 7.933044
258.434442 274.376429 246.307316 214.294337 155.174873 147.014012 7.931249
259.451040 286.196763 247.840357 215.056122 155.480012 147.020713 7.931285
260.467839 297.988322 249.376522 215.833992 155.777717 147.024131 7.933152
261.484817 309.799646 250.915490 216.627316 156.067835 147.024261 7.936846
262.501951 321.692079 252.457035 217.435495 156.350217 147.021099 7.942367
263.519223 333.738726 254.001010 218.257961 156.624710 147.014647 7.949713
264.536618 346.021557 255.547337 219.094175 156.891168 147.004909 7.958884
265.554123 358.626231 257.096003 219.943625 157.149439 146.991895 7.969882
266.571730 11.633985 258.647044 220.805830 157.399377 146.975616 7.982706
267.589438 25.110093 260.200543 221.680333 157.640833 146.956086 7.997361
268.607247 39.089221 261.756622 222.566705 157.873656 146.933323 8.013846
269.625159 53.559917 263.315438 223.464536 158.097688 146.907342 8.032161
270.643180 68.453160 264.877168 224.373434 158.312763 146.878155 8.052299
271.661312 83.641584 266.442011 225.293017 158.518700 146.845768 8.074249
272.679556 98.954146 268.010179 226.222910 158.715304 146.810183 8.097993
273.697915 114.204536 269.581900 227.162748 158.902365 146.771399 8.123511
274.716390 129.224042 271.157412 228.112170 159.079671 146.729418 8.150788
275.734988 143.887109 272.736967 229.070826 159.247006 146.684252 8.179814
276.753717 158.122469 274.320826 230.038376 159.404158 146.635918 8.210587
277.772582 171.910275 275.909252 231.014491 159.550917 146.584442 8.243106
278.791586 185.270636 277.502506 231.998850 159.687076 146.529854 8.277376
279.810726 198.249456 279.100842 232.991141 159.812432 146.472184 8.313396
280.829992 210.905576 280.704499 233.991062 159.926779 146.411465 8.351164
281.849371 223.300960 282.313695 234.998317 160.029918 146.347731 8.390673
282.868844 235.494209 283.928631 236.012625 160.121651 146.281013 8.431916
283.888388 247.537024 285.549484 237.033710 160.201784 146.211349 8.474881
284.907979 259.473088 287.176404 238.061309 160.270129 146.138773 8.519554
285.927588 271.338836 288.809505 239.095170 160.326505 146.063326 8.565920
286.947189 283.165595 290.448855 240.135050 160.370739 145.985047 8.613962
287.966753 294.982604 292.094474 241.180720 160.402666 145.903983 8.663665
288.986253 306.820359 293.746320 242.231960 160.422134 145.820181 8.715011
290.005662 318.713773 295.404279 243.288565 160.429001 145.733694 8.767985
291.024957 330.704637 297.068153 244.350339 160.423140 145.644579 8.822571
292.044116 342.842950 298.737639 245.417102 160.404437 145.552897 8.878756
293.063121 355.186681 300.412316 246.488681 160.372792 145.458714 8.936528
294.081958 7.799536 302.091619 247.564920 160.328121 145.362099 8.995876
295.100613 20.746237 303.774812 248.645669 160.270354 145.263125 9.056788
296.119077 34.084908 305.460960 249.730791 160.199436 145.161867 9.119254
297.137344 47.856510 307.148889 250.820158 160.115324 145.058399 9.183260
298.155406 62.072250 308.837150 251.913646 160.017988 144.952796 9.248794
299.173260 76.701515 310.523966 253.011139 159.907403 144.845128 9.315833
300.190900 91.664625 312.207183 254.112520 159.783550 144.735459 9.384353
301.208321 106.835187 313.884210 255.217677 159.646418 144.623851 9.454326
302.225525 122.054483 315.551959 256.326497 159.496004 144.510366 9.525724
303.242516 137.155426 317.206776 257.438873 159.332325 144.395068 9.598521
304.259308 151.988810 318.844367 258.554702 159.155418 144.278032 9.672703
305.275916 166.443646 320.459712 259.673882 158.965352 144.159340 9.748260
306.292357 180.456679 322.046988 260.796313 158.762225 144.039079 9.825185
307.308639 194.011234 323.599481 261.921894 158.546166 143.917339 9.903473
308.324768 207.128889 325.109528 263.050518 158.317337 143.794212 9.983114
309.340738 219.858246 326.568460 264.182079 158.075934 143.669786 10.064096
310.356539 232.263938 327.966593 265.316469 157.822186 143.544152 10.146404
311.372158 244.417550 329.293241 266.453580 157.556360 143.417400 10.230018
312.387575 256.390902 330.536794 267.593309 157.278758 143.289620 10.314919
313.402770 268.251547 331.684850 268.735553 156.989721 143.160903 10.401084
314.417720 280.060125 332.724425 269.880211 156.689630 143.031342 10.488492
315.432402 291.869190 333.642249 271.027189 156.378902 142.901032 10.577120
316.446792 303.723245 334.425146 272.176393 156.057994 142.770067 10.666945
317.460865 315.659737 335.060517 273.327739 155.727402 142.638548 10.757946
318.474599 327.710773 335.536894 274.481143 155.387662 142.506574 10.850102
319.487971 339.905274 335.844580 275.636529 155.039343 142.374249 10.943394
320.500962 352.271175 335.976339 276.793830 154.683053 142.241680 11.037804
321.513555 4.837188 335.928099 277.952980 154.319430 142.108973 11.133317
322.525734 17.633616 335.699634 279.113923 153.949140 141.976238 11.229918
323.537485 30.691677 335.295148 280.276607 153.572873 141.843582 11.327591
324.548795 44.040884 334.723696 281.440982 153.191339 141.711110 11.426319
325.559653 57.704298 333.999359 282.607004 152.805261 141.578927 11.526085
326.570046 71.691814 333.141094 283.774629 152.415368 141.447130 11.626866
327.579963 85.992399 332.172224 284.943816 152.022395 141.315810 11.728636
328.589394 100.567012 331.119549 286.114524 151.627071 141.185053 11.831366
329.598332 115.344671 330.012152 287.286713 151.230124 141.054941 11.935026
330.606777 130.224242 328.879992 288.460348 150.832278 140.925554 12.039586
331.614739 145.083282 327.752454 289.635401 150.434258 140.796976 12.145024
332.622234 159.793039 326.656998 290.811847 150.036790 140.669296 12.251324
333.629286 174.236114 325.618058 291.989664 149.640602 140.542607 12.358476
334.635919 188.322078 324.656286 293.168829 149.246423 140.417003 12.466472
335.642149 201.997161 323.788157 294.349311 148.854978 140.292580 12.575302
336.647991 215.246616 323.025930 295.531078 148.466988 140.169426 12.684955
337.653446 228.090842 322.377890 296.714088 148.083161 140.047630 12.795414
338.658514 240.577817 321.848776 297.898297 147.704194 139.927274 12.906661
339.663186 252.774356 321.440324 299.083657 147.330769 139.808440 13.018673
340.667453 264.757943 321.151843 300.270122 146.963550 139.691208 13.131428
341.671302 276.609930 320.980772 301.457643 146.603180 139.575654 13.244902
342.674718 288.410220 320.923181 302.646175 146.250280 139.461855 13.359072
343.677685 300.233188 320.974203 303.835670 145.905444 139.349887 13.473914
344.680188 312.144565 321.128387 305.026087 145.569244 139.239825 13.589407
345.682209 324.199076 321.379985 306.217382 145.242221 139.131745 13.705528
346.683734 336.438810 321.723160 307.409517 144.924887 139.025719 13.822257
347.684746 348.892461 322.152152 308.602456 144.617726 138.921824 13.939577
348.685230 1.575637 322.661384 309.796167 144.321188 138.820134 14.057471
349.685173 14.492385 323.245544 310.990621 144.035689 138.720721 14.175924
350.684561 27.637842 323.899626 312.185791 143.761606 138.623658 14.294920
351.683380 41.001567 324.618960 313.381655 143.499281 138.529009 14.414443
352.681615 54.570772 325.399218 314.578188 143.249009 138.436838 14.534475
353.679252 68.332490 326.236415 315.775369 143.011044 138.347197 14.654994
354.676275 82.273809 327.126898 316.973176 142.785597 138.260135 14.775976
355.672670 96.379779 328.067331 318.171587 142.572836 138.175692 14.897392
356.668424 110.629227 329.054684 319.370583 142.372889 138.093903 15.019213
357.663533 124.989547 330.086213 320.570149 142.185850 138.014800 15.141412
358.657997 139.412223 331.159442 321.770276 142.011783 137.938416 15.263964
359.651831 153.831198 332.272145 322.970959 141.850730 137.864785 15.386851
0.645053 168.165848 333.422329 324.172203 141.702713 137.793945 15.510061
1.637692 182.329008 334.608208 325.374011 141.567739 137.725935 15.633583
2.629774 196.238597 335.828185 326.576389 141.445800 137.660794 15.757411
3.621324 209.829770 337.080837 327.779334 141.336873 137.598557 15.881535
4.612361 223.064234 338.364890 328.982839 141.240919 137.539258 16.005941
5.602897 235.934625 339.679214 330.186891 141.157886 137.482922 16.130612
6.592937 248.463779 341.022812 331.391471 141.087711 137.429574 16.255528
7.582485 260.700265 342.394807 332.596557 141.030317 137.379233 16.380667
8.571539 272.712046 343.794436 333.802127 140.985615 137.331919 16.506006
9.560096 284.579791 345.221043 335.008154 140.953510 137.287649 16.631523
10.548151 296.390658 346.674071 336.214617 140.933895 137.246440 16.757196
11.535699 308.232728 348.153055 337.421491 140.926656 137.208308 16.883003
12.522734 320.189868 349.657616 338.628753 140.931671 137.173269 17.008923
13.509250 332.336731 351.187452 339.836382 140.948814 137.141336 17.134937
14.495239 344.733703 352.742338 341.044357 140.977950 137.112528 17.261027
15.480695 357.422025 354.322115 342.252659 141.018943 137.086857 17.387175
16.465610 10.419784 355.926686 343.461272 141.071650 137.064342 17.513362
17.449975 23.719949 357.556012 344.670180 141.135921 137.044995 17.639572
18.433782 37.291703 359.210103 345.879366 141.211598 137.028828 17.765796
19.417015 51.085729 0.889012 347.088817 141.298514 137.015849 17.892030
20.399660 65.042859 2.592827 348.298513 141.396489 137.006058 18.018254
21.381698 79.104019 4.321664 349.508438 141.505328 136.999448 18.144438
22.363111 93.218648 6.075659 350.718572 141.624828 136.996008 18.270554
23.343881 107.349158 7.854963 351.928900 141.754776 136.995721 18.396572
24.324000 121.470451 9.659728 353.139408 141.894956 136.998567 18.522464
25.303462 135.565177 11.490104 354.350093 142.045151 137.004532 18.648209
26.282275 149.616710 13.346214 355.560954 142.205146 137.013599 18.773787
27.260453 163.602325 15.228145 356.771999 142.374734 137.025757 18.899185
28.238020 177.488972 17.135919 357.983241 142.553713 137.040999 19.024394
29.215003 191.233266 19.069469 359.194694 142.741888 137.059316 19.149405
30.191430 204.786043 21.028602 0.406372 142.939071 137.080701 19.274210
31.167327 218.100295 23.012973 1.618282 143.145076 137.105142 19.398799
32.142716 231.140165 25.022038 2.830431 143.359722 137.132626 19.523157
33.117616 243.888474 27.055021 4.042817 143.582834 137.163135 19.647267
34.092038 256.351050 29.110870 5.255436 143.814237 137.196650 19.771107
35.065994 268.557475 31.188215 6.468279 144.053766 137.233151 19.894657
36.039492 280.558900 33.285329 7.681339 144.301257 137.272616 20.017895
37.012536 292.424068 35.400089 8.894605 144.556552 137.315026 20.140798
37.985134 304.234533 37.529938 10.108068 144.819500 137.360360 20.263347
38.957289 316.079579 39.672015 11.321718 145.089954 137.408600 20.385522
39.929005 328.050896 41.822679 12.535547 145.367770 137.459727 20.507304
40.900287 340.236701 43.978202 13.749547 145.652811 137.513723 20.628676
41.871137 352.714925 46.134328 14.963710 145.944946 137.570575 20.749622
42.841557 5.545340 48.286490 16.178029 146.244046 137.630265 20.870129
43.811550 18.761184 50.429882 17.392498 146.549987 137.692781 20.990183
44.781111 32.361900 52.559554 18.607110 146.862648 137.758109 21.109772
45.750236 46.309570 54.670524 19.821857 147.181904 137.826230 21.228881
46.718914 60.531738 56.757889 21.036727 147.507628 137.897125 21.347494
47.687126 74.931792 58.816930 22.251703 147.839685 137.970764 21.465587
48.654851 89.405036 60.843206 23.466768 148.177935 138.047114 21.583135
49.622068 103.855738 62.832630 24.681903 148.522231 138.126136 21.700109
50.588758 118.209812 64.781522 25.897094 148.872425 138.207791 21.816482
51.554911 132.419887 66.686631 27.112333 149.228372 138.292043 21.932230
52.520526 146.462806 68.545146 28.327621 149.589935 138.378858 22.047335
53.485614 160.332104 70.354667 29.542967 149.956980 138.468209 22.161783
54.450191 174.028824 72.113176 30.758383 150.329384 138.560069 22.275565
55.414280 187.553565 73.818987 31.973887 150.707029 138.654417 22.388673
56.377907 200.901614 75.470691 33.189497 151.089802 138.751229 22.501100
57.341098 214.061899 77.067105 34.405229 151.477594 138.850482 22.612836
58.303877 227.019488 78.607211 35.621096 151.870300 138.952148 22.723868
59.266268 239.760526 80.090117 36.837109 152.267817 139.056201 22.834181
60.228289 252.278031 81.515001 38.053275 152.670046 139.162609 22.943755
61.189957 264.577036 82.881080 39.269597 153.076893 139.271342 23.052571
62.151289 276.678028 84.187576 40.486077 153.488266 139.382368 23.160608
63.112299 288.618332 85.433687 41.702718 153.904080 139.495658 23.267845
64.073000 300.451615 86.618569 42.919521 154.324254 139.611182 23.374261
65.033406 312.245972 87.741318 44.136487 154.748711 139.728912 23.479837
65.993529 324.080972 88.800962 45.353618 155.177378 139.848824 23.584556
66.953384 336.043805 89.796453 46.570918 155.610189 139.970893 23.688400
67.912982 348.224338 90.726672 47.788389 156.047081 140.095097 23.791355
68.872335 0.708661 91.590428 49.006034 156.487993 140.221415 23.893407
69.831455 13.570712 92.386477 50.223857 156.932871 140.349826 23.994542
70.790349 26.862006 93.113529 51.441862 157.381660 140.480314 24.094749
71.749023 40.600586 93.770274 52.660048 157.834308 140.612857 24.194016
72.707475 54.761847 94.355410 53.878413 158.290762 140.747435 24.292327
73.665696 69.275175 94.867672 55.096949 158.750959 140.884020 24.389663
74.623669 84.030011 95.305882 56.315639 159.214834 141.022580 24.486001
75.581371 98.891950 95.668999 57.534467 159.682311 141.163074 24.581313
76.538775 113.724875 95.956188 58.753412 160.153310 141.305461 24.675570
77.495864 128.411946 96.166897 59.972461 160.627752 141.449702 24.768746
78.452626 142.869020 96.300942 61.191609 161.105559 141.595762 24.860821
79.409061 157.048064 96.358589 62.410859 161.586663 141.743612 24.951783
80.365180 170.932360 96.340651 63.630223 162.070997 141.893226 25.041624
81.321000 184.527359 96.248567 64.849716 162.558503 142.044583 25.130337
82.276541 197.850886 96.084490 66.069354 163.049122 142.197662 25.217915
83.231824 210.925110 95.851365 67.289156 163.542799 142.352439 25.304351
84.186872 223.771364 95.552991 68.509134 164.039479 142.508889 25.389634
85.141706 236.407969 95.194068 69.729303 164.539110 142.666987 25.473750
86.096345 248.850604 94.780218 70.949672 165.041639 142.826703 25.556683
87.050808 261.114457 94.317977 72.170249 165.547016 142.988010 25.638414
88.005114 273.217311 93.814753 73.391043 166.055195 143.150878 25.718925
88.959281 285.182732 93.278746 74.612059 166.566130 143.315278 25.798195
89.913326 297.042751 92.718833 75.833305 167.079783 143.481183 25.876207
90.867269 308.839650 92.144421 77.054788 167.596116 143.648569 25.952942
91.821129 320.626704 91.565271 78.276514 168.115097 143.817411 26.028384
92.774923 332.467818 90.991306 79.498494 168.636696 143.987688 26.102518
93.728673 344.436008 90.432407 80.720735 169.160887 144.159379 26.175329
94.682397 356.610536 89.898220 81.943247 169.687648 144.332467 26.246807
95.636114 9.072346 89.397968 83.166039 170.216959 144.506935 26.316939
96.589842 21.897354 88.940294 84.389121 170.748803 144.682766 26.385716
97.543594 35.147286 88.533123 85.612500 171.283161 144.859946 26.453126
98.497381 48.858410 88.183576 86.836179 171.820019 145.038456 26.519159
99.451206 63.029793 87.897903 88.060159 172.359354 145.218277 26.583800
100.405063 77.614372 87.681459 89.284430 172.901142 145.399382 26.647030
101.358937 92.517201 87.538720 90.508979 173.445349 145.581741 26.708827
102.312805 107.604221 87.473317 91.733784 173.991934 145.765317 26.769163
103.266640 122.721186 87.488105 92.958825 174.540854 145.950072 26.828013
104.220424 137.717665 87.585238 94.184085 175.092064 146.135972 26.885357
105.174143 152.468560 87.766260 95.409556 175.645527 146.322990 26.941183
106.127798 166.887163 88.032186 96.635240 176.201207 146.511105 26.995483
107.081396 180.928087 88.383580 97.861144 176.759074 146.700298 27.048258
108.034949 194.582221 88.820635 99.087279 177.319098 146.890554 27.099504
108.988472 207.867531 89.343232 100.313655 177.881250 147.081853 27.149220
109.941982 220.819103 89.951010 101.540281 178.445501 147.274175 27.197399
110.895493 233.480574 90.643410 102.767164 179.011820 147.467498 27.244032
111.849021 245.897878 91.419726 103.994310 179.580178 147.661797 27.289107
112.802583 258.115419 92.279130 105.221724 180.150546 147.857048 27.332611
113.756194 270.174388 93.220696 106.449409 180.722897 148.053225 27.374531
114.709871 282.112754 94.243408 107.677369 181.297207 148.250304 27.414852
115.663633 293.966448 95.346160 108.905609 181.873453 148.448260 27.453561
116.617497 305.771253 96.527738 110.134134 182.451616 148.647072 27.490644
117.571485 317.564953 97.786800 111.362950 183.031681 148.846718 27.526092
118.525619 329.389351 99.121836 112.592065 183.613634 149.047181 27.559893
119.479921 341.291802 100.531128 113.821488 184.197468 149.248443 27.592040
120.434415 353.325937 102.012699 115.051226 184.783175 149.450491 27.622528
121.389124 5.551246 103.564259 116.281291 185.370752 149.653309 27.651350
122.344072 18.031157 105.183152 117.511692 185.960197 149.856885 27.678502
123.299278 30.829212 106.866308 118.742436 186.551509 150.061207 27.703982
124.254762 44.002943 108.610207 119.973531 187.144688 150.266260 27.727784
125.210536 57.595366 110.410856 121.204978 187.739730 150.472030 27.749902
126.166606 71.624646 112.263793 122.436774 188.336631 150.678496 27.770329
127.122969 86.073624 114.164109 123.668910 188.935378 150.885634 27.789050
128.079614 100.882249 116.106510 124.901369 189.535955 151.093414 27.806050
129.036519 115.946691 118.085397 126.134127 190.138339 151.301803 27.821312
129.993663 131.127917 120.094977 127.367162 190.742504 151.510768 27.834820
130.951026 146.269494 122.129385 128.600455 191.348429 151.720282 27.846567
131.908596 161.220393 124.182813 129.833994 191.956093 151.930322 27.856553
132.866370 175.856207 126.249631 131.067774 192.565482 152.140874 27.864786
133.824349 190.092987 128.324490 132.301795 193.176579 152.351922 27.871275
134.782538 203.891353 130.402411 133.536057 193.789371 152.563454 27.876030
135.740945 217.252254 132.478849 134.770561 194.403839 152.775452 27.879056
136.699576 230.207804 134.549733 136.005303 195.019964 152.987896 27.880358
137.658439 242.810690 136.611489 137.240283 195.637725 153.200764 27.879934
138.617543 255.124561 138.661038 138.475494 196.257102 153.414032 27.877783
139.576897 267.216494 140.695762 139.710932 196.878077 153.627677 27.873904
140.536514 279.151762 142.713492 140.946590 197.500632 153.841677 27.868295
141.496405 290.990651 144.712475 142.182465 198.124752 154.056009 27.860955
142.456587 302.786941 146.691319 143.418557 198.750426 154.270651 27.851884
143.417078 314.587692 148.648952 144.654867 199.377643 154.485585 27.841083
144.377896 326.434025 150.584577 145.891397 200.006396 154.700794 27.828556
145.339064 338.362608 152.497632 147.128154 200.636684 154.916261 27.814309
146.300606 350.407594 154.387751 148.365143 201.268505 155.131973 27.798348
147.262546 2.602630 156.254731 149.602373 201.901861 155.347917 27.780685
148.224910 14.982573 158.098499 150.839850 202.536757 155.564082 27.761328
149.187722 27.584427 159.919084 152.077584 203.173199 155.780456 27.740289
150.151003 40.446999 161.716593 153.315580 203.811193 155.997027 27.717578
151.114773 53.608791 163.491191 154.553841 204.450742 156.213781 27.693207
152.079045 67.103719 165.243082 155.792368 205.091849 156.430700 27.667182
153.043826 80.954545 166.972492 157.031155 205.734513 156.647763 27.639510
154.009113 95.164446 168.679656 158.270191 206.378727 156.864946 27.610193
154.974899 109.708053 170.364808 159.509459 207.024482 157.082219 27.579232
155.941167 124.524414 172.028171 160.748940 207.671764 157.299550 27.546630
156.907901 139.515190 173.669959 161.988613 208.320561 157.516897 27.512393
157.875086 154.551027 175.290362 163.228460 208.970861 157.734176 27.476536
158.842709 169.486788 176.889552 164.468471 209.622657 157.951470 27.439081
159.810763 184.182639 178.467669 165.708636 210.275943 158.168783 27.400057
160.779244 198.524911 180.024815 166.948949 210.930712 158.386056 27.359493
161.748148 212.440527 181.561050 168.189402 211.586952 158.603268 27.317417
162.717470 225.901842 183.076382 169.429985 212.244650 158.820399 27.273853
163.687208 238.922744 184.570765 170.670686 212.903790 159.037428 27.228822
164.657359 251.549430 186.044095 171.911493 213.564352 159.254331 27.182342
165.627923 263.849523 187.496204 173.152394 214.226320 159.471084 27.134432
166.598903 275.902065 188.926858 174.393380 214.889678 159.687664 27.085110
167.570302 287.789477 190.335746 175.634443 215.554414 159.904046 27.034395
168.542129 299.591611 191.722478 176.875577 216.220515 160.120209 26.982309
169.514394 311.381559 193.086576 178.116777 216.887972 160.336131 26.928873
170.487110 323.222830 194.427463 179.358042 217.556780 160.551795 26.874111
171.460294 335.167611 195.744456 180.599374 218.226935 160.767182 26.818050
172.433964 347.256064 197.036757 181.840775 218.898437 160.982277 26.760717
173.408142 359.516678 198.303438 183.082252 219.571288 161.197067 26.702144
174.382852 11.967782 199.543427 184.323813 220.245493 161.411538 26.642361
175.358117 24.620113 200.755494 185.565467 220.921060 161.625677 26.581402
176.333962 37.480131 201.938234 186.807222 221.597995 161.839473 26.519299
177.310406 50.553400 203.090045 188.049086 222.276305 162.052907 26.456084
178.287466 63.847141 204.209106 189.291063 222.955994 162.265963 26.391785
179.265154 77.370986 205.293356 190.533153 223.637063 162.478618 26.326432
180.243475 91.135127 206.340466 191.775353 224.319510 162.690844 26.260048
181.222427 105.145528 207.347815 193.017654 225.003332 162.902614 26.192658
182.202004 119.396536 208.312456 194.260046 225.688520 163.113895 26.124288
183.182195 133.862243 209.231095 195.502517 226.375067 163.324656 26.054964
184.162989 148.489121 210.100054 196.745057 227.062967 163.534870 25.984720
185.144376 163.193271 210.915242 197.987656 227.752217 163.744514 25.913595
186.126344 177.865285 211.672127 199.230309 228.442815 163.953568 25.841637
187.108885 192.383500 212.365706 200.473010 229.134758 164.162017 25.768895
188.091987 206.632736 212.990482 201.715753 229.828042 164.369842 25.695420
189.075637 220.522823 213.540456 202.958527 230.522657 164.577024 25.621258
190.059821 234.001221 214.009140 204.201318 231.218588 164.783537 25.546451
191.044523 247.057016 214.389588 205.444111 231.915817 164.989356 25.471040
192.029731 259.717230 214.674471 206.686889 232.614327 165.194450 25.395060
193.015434 272.038548 214.856197 207.929639 233.314098 165.398792 25.318550
194.001625 284.097634 214.927093 209.172350 234.015115 165.602354 25.241546
194.988301 295.982115 214.879669 210.415010 234.717364 165.805111 25.164088
195.975462 307.783056 214.706984 211.657615 235.420835 166.007037 25.086213
196.963111 319.588883 214.403119 212.900158 236.125518 166.208110 25.007965
197.951254 331.480353 213.963794 214.142640 236.831406 166.408308 24.929384
198.939902 343.526206 213.387090 215.385062 237.538496 166.607611 24.850515
199.929066 355.779405 212.674276 216.627427 238.246788 166.806002 24.771404
200.918764 8.274240 211.830676 217.869744 238.956282 167.003464 24.692096
201.909015 21.024941 210.866479 219.112021 239.666983 167.199980 24.612640
202.899839 34.026567 209.797357 220.354268 240.378896 167.395535 24.533083
203.891256 47.258645 208.644743 221.596498 241.092025 167.590110 24.453469
204.883282 60.691276 207.435618 222.838717 241.806374 167.783683 24.373842
205.875931 74.292481 206.201695 224.080933 242.521944 167.976229 24.294242
206.869210 88.034837 204.978006 225.323146 243.238733 168.167718 24.214705
207.863122 101.899373 203.800993 226.565357 243.956735 168.358117 24.135266
208.857667 115.875438 202.706324 227.807564 244.675945 168.547390 24.055961
209.852838 129.956347 201.726742 229.049763 245.396358 168.735505 23.976826
210.848631 144.131854 200.890227 230.291952 246.117969 168.922429 23.897904
211.845038 158.379546 200.218696 231.534132 246.840776 169.108132 23.819239
212.842053 172.657998 199.727352 232.776302 247.564779 169.292592 23.740885
213.839666 186.904564 199.424659 234.018465 248.289978 169.475784 23.662895
214.837865 201.039770 199.312840 235.260619 249.016371 169.657687 23.585325
215.836635 214.978007 199.388737 236.502757 249.743951 169.838277 23.508226
216.835954 228.641716 199.644871 237.744870 250.472706 170.017527 23.431649
217.835801 241.974721 200.070546 238.986942 251.202620 170.195405 23.355637
218.836149 254.950975 200.652907 240.228955 251.933672 170.371877 23.280230
219.836978 267.577210 201.377866 241.470891 252.665842 170.546911 23.205466
220.838265 279.890317 202.230869 242.712732 253.399109 170.720472 23.131382
221.839995 291.951511 203.197494 243.954464 254.133456 170.892529 23.058016
222.842155 303.839341 204.263891 245.196075 254.868866 171.063051 22.985405
223.844736 315.642825 205.417073 246.437554 255.605326 171.232011 22.913588
224.847734 327.455184 206.645102 247.678895 256.342826 171.399383 22.842605
225.851146 339.368019 207.937172 248.920094 257.081356 171.565140 22.772495
226.854973 351.465556 209.283634 250.161147 257.820909 171.729260 22.703299
227.859221 3.818627 210.675960 251.402057 258.561483 171.891721 22.635058
228.863899 16.478495 212.106689 252.642824 259.303075 172.052503 22.567812
229.869017 29.471226 213.569341 253.883454 260.045685 172.211585 22.501601
230.874590 42.794040 215.058325 255.123953 260.789313 172.368945 22.436466
231.880630 56.415368 216.568850 256.364326 261.533960 172.524559 22.372440
232.887149 70.279866 218.096827 257.604578 262.279623 172.678401 22.309557
233.894156 84.318077 219.638784 258.844710 263.026298 172.830436 22.247842
234.901655 98.458508 221.191786 260.084721 263.773978 172.980627 22.187320
235.909647 112.638597 222.753369 261.324610 264.522654 173.128935 22.128013
236.918132 126.811422 224.321472 262.564374 265.272319 173.275322 22.069945
237.927109 140.946649 225.894388 263.804016 266.022968 173.419750 22.013144
238.936575 155.026360 227.470711 265.043538 266.774599 173.562187 21.957642
239.946529 169.037828 229.049297 266.282944 267.527212 173.702604 21.903476
240.956966 182.965923 230.629222 267.522238 268.280808 173.840974 21.850684
241.967877 196.787586 232.209752 268.761421 269.035386 173.977270 21.799305
242.979248 210.470086 233.790309 270.000489 269.790938 174.111466 21.749376
243.991060 223.973619 235.370451 271.239434 270.547457 174.243530 21.700929
245.003288 237.257468 236.949850 272.478240 271.304926 174.373430 21.653993
246.015905 250.287864 238.528274 273.716887 272.063326 174.501130 21.608591
247.028879 263.045310 240.105576 274.955350 272.822634 174.626593 21.564743
248.042181 275.529612 241.681683 276.193605 273.582827 174.749783 21.522468
249.055784 287.761900 243.256581 277.431628 274.343883 174.870664 21.481783
250.069663 299.783900 244.830317 278.669395 275.105780 174.989202 21.442705
251.083799 311.655267 246.402979 279.906886 275.868501 175.105368 21.405252
252.098176 323.449855 247.974698 281.144081 276.632028 175.219131 21.369443
253.112779 335.251468 249.545636 282.380964 277.396348 175.330467 21.335297
254.127601 347.149249 251.115986 283.617519 278.161450 175.439350 21.302832
255.142633 359.232521 252.685959 284.853733 278.927322 175.545756 21.272067
256.157872 11.584703 254.255788 286.089594 279.693957 175.649665 21.243022
257.173319 24.276032 255.825718 287.325092 280.461349 175.751056 21.215714
258.188975 37.355279 257.396011 288.560216 281.229491 175.849908 21.190160
259.204844 50.841466 258.966934 289.794958 281.998378 175.946199 21.166375
260.220933 64.717645 260.538745 291.029308 282.768003 176.039906 21.144371
261.237246 78.929403 262.111691 292.263255 283.538359 176.130999 21.124154
262.253785 93.390221 263.686030 293.496786 284.309434 176.219445 21.105724
263.270553 107.993662 265.262013 294.729888 285.081215 176.305207 21.089081
264.287552 122.629521 266.839877 295.962551 285.853692 176.388246 21.074223
265.304783 137.199223 268.419846 297.194767 286.626855 176.468528 21.061152
266.322253 151.626236 270.002131 298.426534 287.400703 176.546021 21.049877
267.339965 165.859668 271.586921 299.657853 288.175235 176.620701 21.040410
268.357923 179.871874 273.174379 300.888724 288.950452 176.692545 21.032767
269.376125 193.652458 274.764633 302.119146 289.726354 176.761532 21.026964
270.394564 207.201308 276.357766 303.349113 290.502936 176.827640 21.023014
271.413223 220.522667 277.953811 304.578610 291.280189 176.890844 21.020929
272.432084 233.621344 279.552740 305.807619 292.058098 176.951119 21.020712
273.451121 246.501406 281.154454 307.036113 292.836646 177.008438 21.022367
274.470303 259.167009 282.758777 308.264063 293.615810 177.062771 21.025892
275.489600 271.624703 284.365438 309.491435 294.395565 177.114092 21.031282
276.508980 283.886362 285.974061 310.718193 295.175888 177.162374 21.038533
277.528415 295.971969 287.584146 311.944301 295.956754 177.207593 21.047641
278.547876 307.911725 289.195049 313.169724 296.738141 177.249729 21.058599
279.567340 319.747204 290.805958 314.394428 297.520028 177.288764 21.071405
280.586785 331.531495 292.415864 315.618378 298.302399 177.324684 21.086056
281.606195 343.328393 294.023525 316.841542 299.085235 177.357478 21.102549
282.625553 355.210652 295.627430 318.063890 299.868523 177.387137 21.120882
283.644849 7.257216 297.225752 319.285390 300.652250 177.413654 21.141054
284.664071 19.549178 298.816297 320.506012 301.436403 177.437024 21.163061
285.683212 32.164122 300.396445 321.725724 302.220971 177.457244 21.186901
286.702267 45.168554 301.963085 322.944497 303.005944 177.474310 21.212569
287.721231 58.608552 303.512539 324.162299 303.791311 177.488220 21.240059
288.740101 72.499569 305.040482 325.379096 304.577058 177.498967 21.269361
289.758874 86.817567 306.541858 326.594853 305.363171 177.506542 21.300459
290.777548 101.494680 308.010784 327.809535 306.149634 177.510931 21.333334
291.796122 116.422555 309.440470 329.023108 306.936430 177.512119 21.367966
292.814600 131.464648 310.823130 330.235545 307.723546 177.510094 21.404336
293.832990 146.475382 312.149911 331.446824 308.510974 177.504846 21.442431
294.851306 161.321007 313.410846 332.656934 309.298715 177.496373 21.482243
295.869561 175.896309 314.594829 333.865867 310.086770 177.484680 21.523773
296.887767 190.133309 315.689649 335.073614 310.875143 177.469774 21.567022
297.905927 204.001507 316.682097 336.280163 311.663833 177.451662 21.611987
298.924037 217.501896 317.558160 337.485493 312.452832 177.430352 21.658664
299.942083 230.657987 318.303343 338.689577 313.242129 177.405849 21.707045
300.960048 243.506657 318.903124 339.892380 314.031707 177.378158 21.757115
301.977909 256.090526 319.343562 341.093862 314.821544 177.347284 21.808860
302.995639 268.452637 319.612064 342.293978 315.611618 177.313235 21.862262
304.013211 280.633452 319.698297 343.492681 316.401905 177.276022 21.917302
305.030597 292.669897 319.595204 344.689921 317.192382 177.235657 21.973962
306.047770 304.595961 319.300062 345.885648 317.983026 177.192158 22.032225
307.064705 316.444392 318.815481 347.079808 318.773814 177.145547 22.092073
308.081379 328.248949 318.150195 348.272351 319.564727 177.095849 22.153490
309.097771 340.046779 317.319511 349.463224 320.355746 177.043096 22.216463
310.113863 351.880488 316.345252 350.652373 321.146855 176.987320 22.280977
311.129638 3.799552 315.255111 351.839745 321.938039 176.928560 22.347020
312.145082 15.860756 314.081394 353.025286 322.729282 176.866856 22.414577
313.160182 28.127340 312.859256 354.208938 323.520571 176.802249 22.483635
314.174925 40.666496 311.624640 355.390645 324.311892 176.734785 22.554180
315.189301 53.544829 310.412184 356.570345 325.103231 176.664508 22.626196
316.203301 66.821399 309.253381 357.747975 325.894572 176.591461 22.699664
317.216914 80.538259 308.175193 358.923470 326.685899 176.515690 22.774563
318.230131 94.709120 307.199238 0.096759 327.477193 176.437233 22.850867
319.242946 109.308050 306.341550 1.267772 328.268435 176.356130 22.928549
320.255356 124.261665 305.612802 2.436443 329.059606 176.272419 23.007579
321.267367 139.449224 305.018887 3.602712 329.850693 176.186142 23.087933
322.278993 154.713941 304.561667 4.766529 330.641693 176.097346 23.169592
323.290255 169.884982 304.239804 5.927856 331.432608 176.006087 23.252545
324.301177 184.804487 304.049549 7.086660 332.223443 175.912428 23.336787
325.311780 199.351031 303.985452 8.242909 333.014205 175.816432 23.422311
326.322076 213.452616 304.040957 9.396563 333.804894 175.718161 23.509109
327.332066 227.087433 304.208885 10.547576 334.595501 175.617680 23.597167
328.341744 240.275461 304.481803 11.695889 335.386015 175.515047 23.686465
329.351098 253.065856 304.852301 12.841438 336.176419 175.410324 23.776984
330.360110 265.524295 305.313180 13.984154 336.966692 175.303576 23.868699
331.368762 277.722572 305.857581 15.123960 337.756813 175.194869 23.961588
332.377033 289.731122 306.479066 16.260777 338.546763 175.084272 24.055627
333.384903 301.614319 307.171655 17.394523 339.336520 174.971860 24.150794
334.392352 313.428065 307.929842 18.525109 340.126065 174.857710 24.247068
335.399361 325.219198 308.748595 19.652449 340.915379 174.741902 24.344428
336.405912 337.026364 309.623336 20.776448 341.704445 174.624523 24.442856
337.411990 348.882024 310.549922 21.897011 342.493248 174.505661 24.542335
338.417577 0.815264 311.524613 23.014039 343.281772 174.385407 24.642847
339.422661 12.854992 312.544049 24.127428 344.070004 174.263854 24.744376
340.427226 25.033014 313.605212 25.237069 344.857930 174.141098 24.846906
341.431261 37.386419 314.705404 26.342848 345.645536 174.017233 24.950419
342.434751 49.958680 315.842213 27.444645 346.432808 173.892355 25.054897
343.437684 62.798854 317.013490 28.542333 347.219729 173.766557 25.160319
344.440047 75.958315 318.217323 29.635778 348.006283 173.639930 25.266662
345.441826 89.484506 319.452016 30.724841 348.792452 173.512564 25.373901
346.443010 103.411495 320.716068 31.809375 349.578216 173.384544 25.482008
347.443591 117.747859 322.008158 32.889231 350.363555 173.255953 25.590952
348.443564 132.463871 323.327127 33.964258 351.148455 173.126874 25.700708
349.442938 147.481957 324.671971 35.034313 351.932906 172.997393 25.811250
350.441731 162.675838 326.041824 36.099260 352.716906 172.867600 25.922562
351.439968 177.882691 327.435948 37.158972 353.500461 172.737590 26.034634
352.437681 192.927832 328.853712 38.213328 354.283583 172.607462 26.147460
353.434899 207.654839 330.294583 39.262204 355.066278 172.477313 26.261032
354.431642 221.950562 331.758111 40.305467 355.848549 172.347237 26.375338
355.427919 235.757331 333.243920 41.342976 356.630390 172.217323 26.490361
356.423734 249.071376 334.751702 42.374574 357.411791 172.087658 26.606079
357.419082 261.931956 336.281217 43.400094 358.192736 171.958328 26.722468
358.413955 274.407055 337.832288 44.419358 358.973208 171.829420 26.839505
359.408344 286.579929 339.404797 45.432180 359.753186 171.701021 26.957165
0.402239 298.538423 340.998682 46.438362 0.532652 171.573222 27.075426
1.395630 310.367312 342.613930 47.437697 1.311596 171.446113 27.194267
2.388504 322.143185 344.250575 48.429968 2.090011 171.319786 27.313666
3.380853 333.931286 345.908693 49.414950 2.867889 171.194334 27.433607
4.372667 345.783907 347.588394 50.392403 3.645220 171.069851 27.554070
5.363935 357.740216 349.289820 51.362079 4.421986 170.946431 27.675040
6.354648 9.827494 351.013136 52.323712 5.198176 170.824167 27.796500
7.344796 22.063784 352.758525 53.277027 5.973777 170.703152 27.918435
8.334367 34.461697 354.526175 54.221729 6.748776 170.583477 28.040827
9.323349 47.032846 356.316278 55.157507 7.523162 170.465229 28.163660
10.311731 59.792042 358.129010 56.084033 8.296920 170.348492 28.286913
11.299497 72.760234 359.964523 57.000959 9.070035 170.233344 28.410564
12.286632 85.965154 1.822931 57.907918 9.842489 170.119858 28.534590
13.273122 99.438862 3.704292 58.804525 10.614265 170.008105 28.658962
14.258956 113.211655 5.608589 59.690376 11.385346 169.898148 28.783655
15.244124 127.302470 7.535712 60.565055 12.155715 169.790048 28.908641
16.228626 141.706828 9.485427 61.428133 12.925361 169.683866 29.033897
17.212472 156.385022 11.457355 62.279173 13.694281 169.579664 29.159404
18.195680 171.254893 13.450932 63.117736 14.462478 169.477505 29.285149
19.178280 186.194152 15.465373 63.943376 15.229962 169.377456 29.411125
20.160305 201.054912 17.499627 64.755640 15.996745 169.279581 29.537325
21.141786 215.687856 19.552327 65.554062 16.762836 169.183941 29.663741
22.122748 229.968249 21.621750 66.338157 17.528240 169.090591 29.790359
23.103209 243.814918 23.705808 67.107416 18.292956 168.999579 29.917161
24.083179 257.197301 25.801847 67.861307 19.056976 168.910952 30.044124
25.062665 270.131494 27.906890 68.599269 19.820290 168.824752 30.171226
26.041668 282.669725 30.017445 69.320717 20.582889 168.741023 30.298442
27.020190 294.887967 32.129555 70.025039 21.344761 168.659809 30.425750
27.998232 306.874663 34.238823 70.711592 22.105899 168.581153 30.553129
28.975792 318.721728 36.340470 71.379708 22.866292 168.505099 30.680558
29.952871 330.517750 38.429398 72.028689 23.625934 168.431692 30.808015
30.929467 342.342908 40.500290 72.657805 24.384817 168.360974 30.935480
31.905580 354.265121 42.547715 73.266298 25.142935 168.292989 31.062948
32.881207 6.337272 44.566245 73.853377 25.900282 168.227779 31.190413
33.856346 18.595629 46.550569 74.418215 26.656851 168.165382 31.317858
34.830991 31.059874 48.495604 74.959954 27.412636 168.105838 31.445264
35.805135 43.735102 50.396580 75.477700 28.167629 168.049180 31.572612
36.778768 56.615826 52.249106 75.970520 28.921818 167.995439 31.699884
37.751876 69.691443 54.049212 76.437450 29.675192 167.944640 31.827058
38.724446 82.951961 55.793362 76.877490 30.427734 167.896801 31.954112
39.696460 96.392456 57.478451 77.289612 31.179429 167.851937 32.081021
40.667903 110.014767 59.101775 77.672764 31.930260 167.810057 32.207757
41.638763 123.825530 60.660994 78.025880 32.680212 167.771169 32.334295
42.609033 137.830426 62.154087 78.347890 33.429275 167.735280 32.460613
43.578716 152.025544 63.579299 78.637727 34.177443 167.702396 32.586691
44.547824 166.387847 64.935090 78.894345 34.924719 167.672526 32.712517
45.516377 180.867745 66.220090 79.116723 35.671111 167.645682 32.838080
46.484402 195.387213 67.433048 79.303882 36.416631 167.621875 32.963376
47.451931 209.845857 68.572798 79.454890 37.161291 167.601114 33.088395
48.418992 224.134632 69.638228 79.568874 37.905103 167.583405 33.213129
49.385612 238.153520 70.628258 79.645028 38.648070 167.568746 33.337561
50.351812 251.827641 71.541830 79.682627 39.390194 167.557133 33.461673
51.317608 265.117201 72.377907 79.681036 40.131472 167.548559 33.585441
52.283014 278.019786 73.135489 79.639733 40.871899 167.543017 33.708843
53.248041 290.566417 73.813626 79.558319 41.611470 167.540500 33.831857
54.212700 302.814149 74.411449 79.436542 42.350182 167.541002 33.954462
55.177002 314.837755 74.928214 79.274315 43.088030 167.544520 34.076639
56.140956 326.722009 75.363342 79.071735 43.825014 167.551052 34.198372
57.104570 338.555084 75.716479 78.829107 44.561132 167.560594 34.319645
58.067854 350.422953 75.987567 78.546963 45.296381 167.573145 34.440442
59.030813 2.404455 76.176908 78.226078 46.030761 167.588704 34.560750
59.993454 14.566767 76.285249 77.867493 46.764272 167.607267 34.680554
60.955779 26.961302 76.313862 77.472521 47.496909 167.628830 34.799840
61.917790 39.620446 76.264625 77.042762 48.228670 167.653390 34.918594
62.879484 52.555878 76.140103 76.580108 48.959550 167.680937 35.036800
63.840852 65.759255 75.943613 76.086741 49.689539 167.711460 35.154437
64.801882 79.205676 75.679284 75.565134 50.418624 167.744942 35.271485
65.762558 92.859515 75.352098 75.018041 51.146792 167.781362 35.387917
66.722861 106.681284 74.967902 74.448492 51.874024 167.820695 35.503709
67.682774 120.633617 74.533399 73.859771 52.600306 167.862915 35.618832
68.642285 134.684649 74.056103 73.255399 53.325627 167.907995 35.733265
69.601390 148.807931 73.544259 72.639106 54.049981 167.955911 35.846988
70.560093 162.979203 73.006724 72.014788 54.773368 168.006642 35.959987
71.518407 177.171368 72.452825 71.386471 55.495796 168.060170 36.072254
72.476351 191.349677 71.892178 70.758252 56.217275 168.116479 36.183780
73.433950 205.469122 71.334499 70.134247 56.937820 168.175551 36.294560
74.391229 219.475461 70.789404 69.518531 57.657440 168.237365 36.404583
75.348213 233.310079 70.266217 68.915080 58.376145 168.301900 36.513837
76.304925 246.917552 69.773790 68.327714 59.093940 168.369127 36.622304
77.261386 260.253829 69.320352 67.760054 59.810826 168.439018 36.729963
78.217614 273.292865 68.913391 67.215472 60.526804 168.511543 36.836794
79.173629 286.030363 68.559564 66.697066 61.241874 168.586673 36.942773
80.129447 298.484358 68.264654 66.207630 61.956034 168.664382 37.047880
81.085088 310.693287 68.033549 65.749639 62.669287 168.744645 37.152096
82.040569 322.712510 67.870264 65.325243 63.381634 168.827441 37.255404
82.995906 334.610158 67.777977 64.936266 64.093078 168.912749 37.357788
83.951117 346.462842 67.759089 64.584209 64.803623 169.000551 37.459235
84.906218 358.351369 67.815302 64.270267 65.513271 169.090829 37.559730
85.861221 10.356386 67.947700 63.995338 66.222025 169.183565 37.659259
86.816140 22.553718 68.156831 63.760046 66.929886 169.278741 37.757810
87.770982 35.009270 68.442800 63.564756 67.636857 169.376340 37.855368
88.725755 47.773565 68.805342 63.409603 68.342934 169.476341 37.951919
89.680458 60.876455 69.243906 63.294506 69.048114 169.578724 38.047444
90.635088 74.322954 69.757717 63.219199 69.752388 169.683461 38.141925
91.589631 88.091449 70.345845 63.183251 70.455744 169.790524 38.235337
92.544072 102.135380 71.007256 63.186092 71.158165 169.899879 38.327655
93.498391 116.388660 71.740860 63.227044 71.859635 170.011491 38.418851
94.452570 130.773975 72.545557 63.305341 72.560138 170.125324 38.508902
95.406595 145.212060 73.420264 63.420160 73.259667 170.241345 38.597787
96.360462 159.629778 74.363941 63.570633 73.958218 170.359526 38.685493
97.314175 173.965396 75.375605 63.755865 74.655796 170.479844 38.772010
98.267747 188.170551 76.454330 63.974938 75.352412 170.602275 38.857332
99.221191 202.209445 77.599249 64.226922 76.048076 170.726798 38.941454
100.174528 216.056425 78.809535 64.510871 76.742799 170.853390 39.024369
101.127775 229.693243 80.084392 64.825833 77.436591 170.982022 39.106063
102.080951 243.106966 81.423028 65.170850 78.129456 171.112665 39.186523
103.034075 256.289054 82.824628 65.544962 78.821399 171.245288 39.265731
103.987164 269.235650 84.288320 65.947212 79.512422 171.379858 39.343666
104.940237 281.948752 85.813131 66.376651 80.202526 171.516343 39.420309
105.893314 294.437805 87.397945 66.832339 80.891714 171.654714 39.495640
106.846416 306.721230 89.041442 67.313352 81.579988 171.794942 39.569641
107.799564 318.827529 90.742052 67.818783 82.267353 171.937004 39.642296
108.752781 330.795767 92.497889 68.347744 82.953815 172.080878 39.713590
109.706089 342.675373 94.306705 68.899370 83.639378 172.226542 39.783512
110.659510 354.525254 96.165840 69.472816 84.324050 172.373979 39.852049
111.613065 6.412239 98.072190 70.067264 85.007835 172.523171 39.919190
112.566771 18.408794 100.022193 70.681919 85.690738 172.674098 39.984924
113.520646 30.589860 102.011838 71.316011 86.372763 172.826744 40.049238
114.474703 43.028590 104.036694 71.968793 87.053911 172.981089 40.112121
115.428952 55.790775 106.091975 72.639540 87.734180 173.137112 40.173559
116.383397 68.927921 108.172618 73.327552 88.413566 173.294792 40.233535
117.338036 82.469363 110.273389 74.032148 89.092060 173.454101 40.292031
118.292860 96.414541 112.389000 74.752667 89.769649 173.615010 40.349025
119.247853 110.727328 114.514223 75.488474 90.446314 173.777487 40.404494
120.202996 125.334844 116.644011 76.238959 91.122037 173.941496 40.458414
121.158271 140.132771 118.773599 77.003545 91.796805 174.107006 40.510765
122.113664 154.997486 120.898592 77.781694 92.470609 174.273988 40.561535
123.069170 169.802806 123.015024 78.572905 93.143447 174.442421 40.610717
124.024788 184.436987 125.119369 79.376716 93.815327 174.612284 40.658310
124.980525 198.815406 127.208567 80.192694 94.486255 174.783559 40.704313
125.936392 212.886174 129.280030 81.020431 95.156242 174.956226 40.748725
126.892396 226.628774 131.331596 81.859540 95.825294 175.130261 40.791538
127.848550 240.047880 133.361500 82.709649 96.493415 175.305637 40.832743
128.804863 253.165229 135.368338 83.570403 97.160607 175.482325 40.872329
129.761349 266.011854 137.351023 84.441459 97.826871 175.660295 40.910280
130.718021 278.622056 139.308747 85.322489 98.492210 175.839519 40.946583
131.674896 291.029614 141.240936 86.213176 99.156624 176.019969 40.981224
132.631991 303.266167 143.147211 87.113217 99.820117 176.201621 41.014190
133.589329 315.361385 145.027357 88.022322 100.482693 176.384450 41.045471
134.546930 327.344411 146.881288 88.940209 101.144357 176.568438 41.075060
135.504821 339.246040 148.709017 89.866609 101.805116 176.753566 41.102949
136.463023 351.101076 150.510633 90.801263 102.464977 176.939818 41.129133
137.421562 2.950436 152.286280 91.743920 103.123946 177.127179 41.153608
138.380459 14.842610 154.036135 92.694337 103.782029 177.315633 41.176371
139.339736 26.834206 155.760394 93.652278 104.439230 177.505166 41.197416
140.299411 38.989307 157.459260 94.617515 105.095552 177.695761 41.216740
141.259500 51.377363 159.132926 95.589823 105.750994 177.887402 41.234337
142.220014 64.069255 160.781569 96.568983 106.405553 178.080070 41.250200
143.180960 77.131113 162.405339 97.554778 107.059222 178.273743 41.264321
144.142338 90.615594 164.004350 98.546996 107.711991 178.468397 41.276690
145.104143 104.550835 165.578673 99.545425 108.363843 178.664003 41.287292
146.066362 118.928436 167.128329 100.549855 109.014759 178.860534 41.296115
147.028979 133.693539 168.653284 101.560086 109.664720 179.057957 41.303147
147.991976 148.741619 170.153449 102.575929 110.313710 179.256247 41.308381
148.955341 163.926398 171.628674 103.597210 110.961720 179.455381 41.311819
149.919065 179.079934 173.078742 104.623775 111.608747 179.655342 41.313469
150.883144 194.040187 174.503365 105.655484 112.254794 179.856116 41.313343
151.847577 208.676959 175.902170 106.692213 112.899866 180.057686 41.311453
152.812362 222.907825 177.274695 107.733842 113.543966 180.260033 41.307807
153.777498 236.700946 178.620379 108.780258 114.187092 180.463133 41.302409
154.742986 250.067427 179.938557 109.831352 114.829243 180.666958 41.295260
155.708828 263.048514 181.228451 110.887020 115.470416 180.871482 41.286357
156.675029 275.702339 182.489163 111.947163 116.110610 181.076677 41.275702
157.641598 288.092955 183.719664 113.011685 116.749823 181.282517 41.263293
158.608547 300.282554 184.918782 114.080495 117.388055 181.488980 41.249133
159.575891 312.326795 186.085191 115.153508 118.025309 181.696044 41.233227
160.543649 324.272762 187.217392 116.230640 118.661587 181.903691 41.215579
161.511840 336.159043 188.313701 117.311814 119.296894 182.111904 41.196199
162.480486 348.017449 189.372231 118.396951 119.931235 182.320668 41.175097
163.449610 359.875897 190.390872 119.485979 120.564615 182.529969 41.152284
164.419235 11.761948 191.367270 120.578823 121.197038 182.739795 41.127772
165.389383 23.706441 192.298809 121.675412 121.828508 182.950131 41.101574
166.360073 35.746639 193.182590 122.775672 122.459026 183.160964 41.073703
167.331325 47.928365 194.015405 123.879530 123.088590 183.372278 41.044170
168.303154 60.306599 194.793722 124.986911 123.717197 183.584057 41.012987
169.275569 72.944056 195.513667 126.097737 124.344839 183.796282 40.980163
170.248579 85.907185 196.171007 127.211929 124.971503 184.008930 40.945707
171.222184 99.258977 196.761148 128.329403 125.597174 184.221978 40.909626
172.196382 113.048175 197.279132 129.450073 126.221834 184.435398 40.871928
173.171163 127.295239 197.719660 130.573852 126.845459 184.649164 40.832619
174.146516 141.977153 198.077128 131.700654 127.468028 184.863249 40.791710
175.122428 157.015812 198.345688 132.830396 128.089522 185.077629 40.749219
176.098887 172.276685 198.519355 133.963004 128.709929 185.292287 40.705171
177.075884 187.583152 198.592142 135.098412 129.329241 185.507208 40.659598
178.053408 202.745615 198.558263 136.236563 129.947454 185.722378 40.612532
179.031449 217.596146 198.412399 137.377401 130.564563 185.937780 40.564007
180.009994 232.015805 198.150037 138.520874 131.180562 186.153394 40.514050
180.989027 245.946208 197.767905 139.666929 131.795439 186.369192 40.462684
181.968539 259.385502 197.264475 140.815520 132.409185 186.585146 40.409930
182.948521 272.374832 196.640542 141.966599 133.021789 186.801228 40.355806
183.928970 284.982150 195.899828 143.120125 133.633244 187.017413 40.300336
184.909888 297.287830 195.049575 144.276060 134.243545 187.233676 40.243543
185.891281 309.373797 194.101047 145.434370 134.852687 187.449997 40.185452
186.873159 321.316211 193.069854 146.595021 135.460668 187.666345 40.126093
187.855533 333.181086 191.976004 147.757985 136.067487 187.882667 40.065496
188.838420 345.022242 190.843601 148.923232 136.673144 188.098989 40.003692
189.821836 356.881171 189.700145 150.090736 137.277640 188.315346 39.940715
190.805799 8.788567 188.575449 151.260470 137.880973 188.531688 39.876601
191.790330 20.767285 187.500254 152.432407 138.483144 188.747990 39.811383
192.775445 32.836363 186.504685 153.606519 139.084150 188.964237 39.745098
193.761162 45.015552 185.616718 154.782777 139.683984 189.180413 39.677779
194.747497 57.329600 184.860848 155.961148 140.282639 189.396502 39.609461
195.734461 69.811471 184.257074 157.141596 140.880103 189.612485 39.540175
196.722064 82.503696 183.820294 158.324083 141.476358 189.828340 39.469953
197.710310 95.457111 183.560097 159.508566 142.071386 190.044042 39.398824
198.699201 108.726325 183.480937 160.694999 142.665162 190.259566 39.326819
199.688734 122.361399 183.582575 161.883332 143.257659 190.474883 39.253966
200.678905 136.395701 183.860726 163.073516 143.848850 190.689968 39.180300
201.669705 150.831058 184.307801 164.265500 144.438708 190.904795 39.105856
202.661127 165.623524 184.913691 165.459237 145.027207 191.119342 39.030677
203.653163 180.675430 185.666510 166.654683 145.614327 191.333591 38.954813
204.645801 195.840136 186.553286 167.851795 146.200051 191.547528 38.878317
205.639028 210.942293 187.560549 169.050533 146.784361 191.761136 38.801242
206.632824 225.808993 188.674825 170.250856 147.367238 191.974393 38.723641
207.627164 240.300747 189.883020 171.452721 147.948660 192.187273 38.645556
208.622022 254.331349 191.172714 172.656085 148.528603 192.399745 38.567030
209.617376 267.872330 192.532352 173.860908 149.107044 192.611778 38.488100
210.613206 280.945027 193.951374 175.067154 149.683962 192.823340 38.408804
211.609499 293.606604 195.420260 176.274793 150.259338 193.034404 38.329182
212.606249 305.935486 196.930540 177.483797 150.833157 193.244945 38.249276
213.603453 318.019121 198.474761 178.694145 151.405407 193.454941 38.169131
214.601115 329.944859 200.046421 179.905817 151.976077 193.664371 38.088793
215.599238 341.793610 201.639906 181.118795 152.545154 193.873217 38.008308
216.597832 353.635669 203.250399 182.333063 153.112630 194.081462 37.927724
217.596905 5.528238 204.873804 183.548607 153.678495 194.289088 37.847090
218.596470 17.514470 206.506655 184.765413 154.242737 194.496080 37.766453
219.596539 29.624041 208.146048 185.983466 154.805344 194.702420 37.685862
220.597124 41.875310 209.789561 187.202752 155.366302 194.908090 37.605363
221.598237 54.278927 211.435189 188.423253 155.925592 195.113071 37.525001
222.599889 66.842418 213.081290 189.644951 156.483193 195.317342 37.444819
223.602088 79.574917 214.726528 190.867824 157.039079 195.520877 37.364856
224.604839 92.490966 216.369831 192.091845 157.593218 195.723649 37.285153
225.608145 105.612287 218.010349 193.316986 158.145574 195.925630 37.205745
226.612007 118.966643 219.647424 194.543217 158.696111 196.126789 37.126671
227.616423 132.583236 221.280560 195.770505 159.244786 196.327097 37.047969
228.621391 146.484641 222.909400 196.998820 159.791560 196.526525 36.969682
229.626908 160.676116 224.533704 198.228130 160.336392 196.725049 36.891856
230.632970 175.134375 226.153330 199.458407 160.879242 196.922645 36.814540
231.639571 189.799354 227.768220 200.689621 161.420074 197.119293 36.737790
232.646701 204.573248 229.378382 201.921743 161.958850 197.314974 36.661659
233.654341 219.329767 230.983876 203.154741 162.495532 197.509663 36.586202
234.662468 233.932756 232.584805 204.388579 163.030077 197.703334 36.511467
235.671050 248.258840 234.181301 205.623218 163.562440 197.895955 36.437495
236.680053 262.216661 235.773525 206.858618 164.092574 198.087488 36.364324
237.689443 275.757343 237.361665 208.094741 164.620436 198.277897 36.291988
238.699192 288.875201 238.946078 209.331554 165.145982 198.467149 36.220524
239.709279 301.601342 240.526742 210.569030 165.669175 198.655212 36.149966
240.719687 313.993941 242.104021 211.807148 166.189982 198.842058 36.080354
241.730407 326.128242 243.678183 213.045890 166.708369 199.027664 36.011727
242.741431 338.087869 245.249488 214.285243 167.224306 199.212005 35.944125
243.752757 349.957865 246.818204 215.525196 167.737762 199.395061 35.877587
244.764386 1.819284 248.384594 216.765739 168.248707 199.576810 35.812153
245.776317 13.744944 249.948918 218.006864 168.757108 199.757232 35.747862
246.788555 25.796095 251.511425 219.248564 169.262932 199.936305 35.684752
247.801104 38.019983 253.072356 220.490831 169.766145 200.114010 35.622859
248.813969 50.448517 254.631930 221.733660 170.266708 200.290322 35.562216
249.827156 63.098359 256.190349 222.977041 170.764578 200.465217 35.502854
250.840669 75.972669 257.747789 224.220965 171.259708 200.638667 35.444802
251.854512 89.064384 259.304396 225.465420 171.752045 200.810642 35.388083
252.868686 102.360452 260.860283 226.710392 172.241530 200.981110 35.332721
253.883193 115.845997 262.415521 227.955864 172.728100 201.150036 35.278737
254.898034 129.507259 263.970140 229.201821 173.211687 201.317386 35.226153
255.913212 143.332343 265.524117 230.448247 173.692223 201.483128 35.174994
256.928728 157.309398 267.077371 231.695128 174.169637 201.647233 35.125288
257.944583 171.422544 268.629751 232.942453 174.643859 201.809674 35.077067
258.960778 185.646669 270.181025 234.190207 175.114819 201.970426 35.030365
259.977309 199.942809 271.730864 235.438378 175.582444 202.129465 34.985219
260.994164 214.256049 273.278822 236.686947 176.046659 202.286764 34.941660
262.011325 228.517442 274.824319 237.935894 176.507386 202.442293 34.899719
263.028767 242.650274 276.366619 239.185191 176.964540 202.596017 34.859418
264.046454 256.579449 277.904804 240.434806 177.418037 202.747900 34.820778
265.064352 270.241613 279.437752 241.684708 177.867789 202.897900 34.783811
266.082422 283.593450 280.964106 242.934865 178.313713 203.045979 34.748531
267.100632 296.616467 282.482237 244.185251 178.755726 203.192100 34.714951
268.118954 309.317918 283.990208 245.435845 179.193751 203.336229 34.683086
269.137366 321.728614 285.485718 246.686631 179.627715 203.478339 34.652951
270.155850 333.898803 286.966050 247.937597 180.057544 203.618401 34.624563
271.174394 345.893272 288.428001 249.188736 180.483167 203.756391 34.597938
272.192987 357.786381 289.867811 250.440042 180.904510 203.892286 34.573094
273.211621 9.657382 291.281084 251.691510 181.321500 204.026063 34.550045
274.230291 21.586021 292.662692 252.943138 181.734059 204.157699 34.528807
275.248992 33.648261 294.006687 254.194924 182.142110 204.287170 34.509390
276.267720 45.911970 295.306203 255.446866 182.545570 204.414452 34.491807
277.286475 58.432543 296.553355 256.698962 182.944353 204.539519 34.476065
278.305253 71.248669 297.739157 257.951210 183.338367 204.662345 34.462170
279.324054 84.378762 298.853452 259.203607 183.727514 204.782899 34.450123
280.342877 97.818827 299.884872 260.456148 184.111690 204.901148 34.439923
281.361721 111.542539 300.820866 261.708828 184.490782 205.017058 34.431567
282.380588 125.504070 301.647790 262.961642 184.864670 205.130594 34.425052
283.399483 139.643540 302.351113 264.214587 185.233232 205.241721 34.420377
284.418413 153.894179 302.915762 265.467663 185.596340 205.350411 34.417546
285.437387 168.189739 303.326647 266.720872 185.953865 205.456635 34.416566
286.456414 182.470512 303.569379 267.974216 186.305674 205.560371 34.417449
287.475499 196.686811 303.631228 269.227698 186.651632 205.661593 34.420206
288.494640 210.799610 303.502279 270.481312 186.991596 205.760277 34.424848
289.513828 224.778888 303.176760 271.735052 187.325421 205.856395 34.431379
290.533045 238.600831 302.654418 272.988902 187.652955 205.949914 34.439804
291.552267 252.245135 301.941774 274.242843 187.974042 206.040800 34.450117
292.571462 265.693402 301.053036 275.496853 188.288525 206.129017 34.462314
293.590597 278.929145 300.010418 276.750906 188.596247 206.214528 34.476385
294.609638 291.939346 298.843662 278.004979 188.897053 206.297299 34.492322
295.628553 304.717066 297.588684 279.259054 189.190790 206.377300 34.510116
296.647315 317.264384 296.285418 280.513114 189.477310 206.454504 34.529760
297.665900 329.594919 294.975145 281.767146 189.756467 206.528888 34.551251
298.684287 341.735423 293.697696 283.021143 190.028118 206.600432 34.574583
299.702460 353.726196 292.488979 284.275099 190.292118 206.669118 34.599754
300.720404 5.620374 291.379143 285.529008 190.548321 206.734931 34.626758
301.738108 17.482253 290.391567 286.782870 190.796582 206.797855 34.655591
302.755560 29.384807 289.542645 288.036680 191.036751 206.857873 34.686247
303.772751 41.406473 288.842224 289.290438 191.268675 206.914972 34.718716
304.789671 53.627069 288.294467 290.544140 191.492198 206.969135 34.752991
305.806312 66.122621 287.898940 291.797786 191.707162 207.020345 34.789058
306.822668 78.958864 287.651717 293.051371 191.913402 207.068585 34.826904
307.838731 92.183401 287.546411 294.304894 192.110748 207.113834 34.866512
308.854498 105.817119 287.575050 295.558350 192.299023 207.156072 34.907861
309.869967 119.846364 287.728781 296.811737 192.478042 207.195275 34.950932
310.885140 134.218423 287.998405 298.065054 192.647617 207.231423 34.995706
311.900026 148.843206 288.374762 299.318306 192.807552 207.264497 35.042166
312.914642 163.602990 288.849001 300.571502 192.957651 207.294485 35.090305
313.929004 178.369218 289.412742 301.824655 193.097714 207.321376 35.140115
314.943132 193.022065 290.058176 303.077776 193.227541 207.345165 35.191597
315.957037 207.466852 290.778107 304.330874 193.346926 207.365844 35.244746
316.970724 221.642819 291.565960 305.583951 193.455662 207.383403 35.299556
317.984187 235.523228 292.415768 306.837002 193.553541 207.397829 35.356015
318.997411 249.108925 293.322149 308.090016 193.640355 207.409106 35.414108
320.010378 262.418836 294.280269 309.342976 193.715904 207.417220 35.473816
321.023062 275.480507 295.285801 310.595863 193.779992 207.422156 35.535118
322.035437 288.322655 296.334888 311.848661 193.832433 207.423902 35.597994
323.047477 300.970588 297.424100 313.101351 193.873055 207.422451 35.662424
324.059157 313.444590 298.550394 314.353917 193.901697 207.417801 35.728389
325.070455 325.760833 299.711079 315.606346 193.918210 207.409952 35.795874
326.081350 337.934126 300.903778 316.858629 193.922461 207.398910 35.864863
327.091824 349.981618 302.126395 318.110757 193.914327 207.384686 35.935342
328.101861 1.926595 303.377090 319.362722 193.893699 207.367291 36.007298
329.111446 13.801646 304.654247 320.614520 193.860481 207.346741 36.080715
330.120566 25.650733 305.956451 321.866144 193.814588 207.323051 36.155579
331.129209 37.529926 307.282471 323.117590 193.755947 207.296238 36.231873
332.137361 49.506743 308.631234 324.368851 193.684498 207.266320 36.309580
333.145011 61.658003 310.001814 325.619922 193.600194 207.233314 36.388681
334.152149 74.065976 311.393415 326.870795 193.503002 207.197238 36.469153
335.158763 86.812398 312.805359 328.121464 193.392903 207.158111 36.550975
336.164844 99.969812 314.237074 329.371922 193.269891 207.115950 36.634120
337.170386 113.589989 315.688082 330.622161 193.133974 207.070771 36.718564
338.175385 127.690145 317.157999 331.872177 192.985174 207.022594 36.804278
339.179846 142.239637 318.646519 333.121969 192.823528 206.971439 36.891239
340.183781 157.152113 320.153417 334.371544 192.649093 206.917330 36.979429
341.187213 172.289155 321.678537 335.620914 192.461943 206.860300 37.068832
342.190168 187.478654 323.221787 336.870097 192.262176 206.800385 37.159443
343.192674 202.544534 324.783126 338.119111 192.049912 206.737621 37.251254
344.194753 217.337760 326.362556 339.367968 191.825294 206.672046 37.344256
345.196415 231.757621 327.960113 340.616674 191.588493 206.603694 37.438434
346.197663 245.757914 329.575867 341.865225 191.339711 206.532594 37.533769
347.198489 259.340072 331.209914 343.113611 191.079186 206.458777 37.630238
348.198880 272.539309 332.862378 344.361819 190.807195 206.382278 37.727815
349.198821 285.409603 334.533413 345.609837 190.524056 206.303131 37.826476
350.198296 298.011057 336.223191 346.857650 190.230130 206.221381 37.926199
351.197290 310.400935 337.931905 348.105247 189.925820 206.137073 38.026962
352.195786 322.628419 339.659762 349.352617 189.611569 206.050260 38.128745
353.193770 334.732613 341.406973 350.599751 189.287861 205.960999 38.231530
354.191230 346.743199 343.173751 351.846641 188.955216 205.869351 38.335300
355.188152 358.683121 344.960295 353.093280 188.614191 205.775382 38.440038
356.184524 10.572590 346.766788 354.339661 188.265374 205.679157 38.545729
357.180335 22.433643 348.593375 355.585779 187.909384 205.580747 38.652356
358.175572 34.294506 350.440156 356.831625 187.546865 205.480223 38.759900
359.170223 46.193087 352.307167 358.077193 187.178487 205.377655 38.868342
0.164277 58.179114 354.194359 359.322475 186.804936 205.273115 38.977662
1.157720 70.314584 356.101575 0.567462 186.426920 205.166675 39.087838
2.150540 82.672197 358.028530 1.812145 186.045155 205.058407 39.198845
3.142727 95.331378 359.974771 3.056512 185.660371 204.948382 39.310659
4.134269 108.371252 1.939656 4.300552 185.273301 204.836672 39.423253
5.125159 121.859939 3.922307 5.544256 184.884682 204.723348 39.536601
6.115395 135.840034 5.921588 6.787615 184.495248 204.608483 39.650677
7.104982 150.311735 7.936039 8.030629 184.105730 204.492151 39.765460
8.093934 165.217929 9.963817 9.273305 183.716853 204.374434 39.880931
9.082276 180.438365 12.002726 10.515656 183.329336 204.255415 39.997079
10.070041 195.799977 14.050120 11.757705 182.943888 204.135181 40.113898
11.057261 211.104702 16.102866 12.999471 182.561210 204.013820 40.231379
12.043966 226.166602 18.157327 14.240971 182.181987 203.891415 40.349512
13.030175 240.844187 20.209346 15.482212 181.806897 203.768044 40.468279
14.015895 255.056950 22.254266 16.723195 181.436605 203.643783 40.587658
15.001130 268.784388 24.286959 17.963916 181.071768 203.518707 40.707622
15.985876 282.053285 26.301894 19.204368 180.713033 203.392895 40.828148
16.970131 294.920900 28.293221 20.444545 180.361036 203.266430 40.949210
17.953887 307.459419 30.254873 21.684441 180.016395 203.139397 41.070789
18.937141 319.744037 32.180690 22.924052 179.679710 203.011888 41.192865
19.919888 331.844966 34.064534 24.163373 179.351558 202.883996 41.315421
20.902122 343.822853 35.900421 25.402403 179.032489 202.755818 41.438439
21.883837 355.726940 37.682620 26.641137 178.723025 202.627452 41.561906
22.865029 7.595432 39.405750 27.879573 178.423655 202.498996 41.685804
23.845691 19.457642 41.064837 29.117708 178.134837 202.370548 41.810118
24.825814 31.337470 42.655358 30.355537 177.856992 202.242208 41.934831
25.805389 43.257653 44.173248 31.593053 177.590507 202.114071 42.059926
26.784408 55.244164 45.614895 32.830250 177.335728 201.986233 42.185382
27.762857 67.330022 46.977108 34.067119 177.092967 201.858786 42.311179
28.740725 79.557878 48.257083 35.303650 176.862495 201.731821 42.437295
29.718000 91.980778 49.452363 36.539830 176.644547 201.605425 42.563705
30.694670 104.660552 50.560793 37.775649 176.439319 201.479684 42.690384
31.670725 117.663277 51.580488 39.011096 176.246972 201.354680 42.817308
32.646158 131.051239 52.509806 40.246161 176.067633 201.230497 42.944452
33.620968 144.871142 53.347335 41.480838 175.901394 201.107215 43.071794
34.595160 159.139315 54.091893 42.715128 175.748318 200.984917 43.199317
35.568751 173.826670 54.742545 43.949036 175.608443 200.863686 43.327007
36.541765 188.848738 55.298631 45.182576 175.481781 200.743610 43.454855
37.514235 204.067354 55.759805 46.415767 175.368322 200.624771 43.582855
38.486193 219.307928 56.126092 47.648628 175.268037 200.507251 43.710999
39.457670 234.389217 56.397946 48.881174 175.180878 200.391123 43.839274
40.428690 249.155442 56.576330 50.113414 175.106783 200.276455 43.967661
41.399268 263.499300 56.662796 51.345352 175.045680 200.163309 44.096136
42.369415 277.370033 56.659573 52.576990 174.997491 200.051747 44.224672
43.339140 290.768231 56.569656 53.808327 174.962133 199.941831 44.353240
44.308450 303.733237 56.396881 55.039365 174.939522 199.833628 44.481815
45.277350 316.328858 56.145991 56.270106 174.929567 199.727206 44.610386
46.245846 328.630847 55.822673 57.500553 174.932172 199.622636 44.738951
47.213944 340.717400 55.433570 58.730708 174.947233 199.519988 44.867492
48.181645 352.662648 54.986261 59.960576 174.974639 199.419332 44.995990
49.148954 4.532620 54.489197 61.190156 175.014270 199.320737 45.124428
50.115870 16.383188 53.951598 62.419451 175.065998 199.224270 45.252791
51.082393 28.259640 53.383308 63.648460 175.129688 199.129996 45.381062
52.048518 40.197656 52.794624 64.877179 175.205194 199.037977 45.509225
53.014242 52.225480 52.196088 66.105604 175.292366 198.948270 45.637263
53.979555 64.366973 51.598270 67.333727 175.391043 198.860930 45.765156
54.944447 76.645077 51.011548 68.561539 175.501055 198.776009 45.892882
55.908907 89.085052 50.445894 69.789028 175.622225 198.693551 46.020418
56.872922 101.716761 49.910687 71.016180 175.754370 198.613599 46.147741
57.836479 114.575261 49.414550 72.242981 175.897299 198.536192 46.274826
58.799570 127.699052 48.965236 73.469418 176.050815 198.461368 46.401650
59.762188 141.125512 48.569542 74.695481 176.214721 198.389161 46.528192
60.724333 154.883411 48.233272 75.921162 176.388814 198.319607 46.654433
61.686013 168.983073 47.961232 77.146459 176.572893 198.252741 46.780360
62.647243 183.405919 47.757265 78.371377 176.766759 198.188598 46.905962
63.608044 198.096462 47.624298 79.595924 176.970212 198.127214 47.031232
64.568446 212.960641 47.564418 80.820111 177.183056 198.068620 47.156163
65.528477 227.873449 47.578950 82.043950 177.405094 198.012844 47.280745
66.488164 242.695592 47.668554 83.267448 177.636131 197.959904 47.404962
67.447531 257.294831 47.833312 84.490611 177.875977 197.909815 47.528795
68.406597 271.565382 48.072826 85.713441 178.124448 197.862586 47.652218
69.365381 285.440007 48.386311 86.935940 178.381370 197.818227 47.775208
70.323898 298.893069 48.772678 88.158112 178.646581 197.776749 47.897742
71.282166 311.936285 49.230617 89.379961 178.919929 197.738169 48.019802
72.240201 324.610456 49.758661 90.601494 179.201271 197.702503 48.141370
73.198018 336.976140 50.355245 91.822718 179.490469 197.669771 48.262433
74.155630 349.105118 51.018760 93.043638 179.787392 197.639992 48.382977
75.113048 1.073447 51.747587 94.264259 180.091910 197.613183 48.502987
76.070281 12.956146 52.540139 95.484585 180.403893 197.589362 48.622452
77.027336 24.823297 53.394883 96.704617 180.723217 197.568544 48.741355
77.984216 36.737305 54.310361 97.924355 181.049755 197.550739 48.859681
78.940924 48.751114 55.285209 99.143793 181.383382 197.535958 48.977413
79.897456 60.907328 56.318164 100.362928 181.723973 197.524207 49.094532
80.853806 73.238219 57.408075 101.581747 182.071400 197.515489 49.211018
81.809966 85.766596 58.553900 102.800239 182.425535 197.509803 49.326848
82.765924 98.507379 59.754714 104.018388 182.786250 197.507144 49.441999
83.721667 111.469552 61.009699 105.236175 183.153411 197.507508 49.556445
84.677181 124.657981 62.318141 106.453581 183.526887 197.510883 49.670164
85.632458 138.074499 63.679419 107.670588 183.906546 197.517263 49.783134
86.587491 151.717727 65.092993 108.887183 184.292259 197.526638 49.895335
87.542281 165.581333 66.558383 110.103353 184.683898 197.539001 50.006754
88.496835 179.650869 68.075145 111.319090 185.081339 197.554347 50.117380
89.451167 193.899867 69.642841 112.534393 185.484459 197.572669 50.227204
90.405294 208.286410 71.261002 113.749258 185.893140 197.593962 50.336219
91.359238 222.751647 72.929086 114.963687 186.307262 197.618214 50.444415
92.313020 237.221582 74.646427 116.177677 186.726709 197.645410 50.551779
93.266663 251.612577 76.412190 117.391224 187.151365 197.675530 50.658294
94.220186 265.839888 78.225313 118.604325 187.581115 197.708551 50.763937
95.173608 279.827426 80.084453 119.816975 188.015854 197.744446 50.868684
96.126952 293.516551 81.987940 121.029171 188.455484 197.783193 50.972513
97.080238 306.872104 83.933723 122.240916 188.899918 197.824772 51.075403
98.033491 319.884875 85.919339 123.452214 189.349078 197.869166 51.177337
98.986734 332.570717 87.941880 124.663070 189.802893 197.916363 51.278301
99.939989 344.967229 89.997991 125.873491 190.261298 197.966353 51.378280
100.893275 357.129099 92.083885 127.083483 190.724232 198.019125 51.477262
101.846610 9.123057 94.195382 128.293050 191.191635 198.074668 51.575234
102.800009 21.023019 96.327976 129.502194 191.663448 198.132970 51.672181
103.753481 32.905649 98.476923 130.710915 192.139613 198.194018 51.768090
104.707037 44.846324 100.637346 131.919210 192.620072 198.257797 51.862944
105.660679 56.915372 102.804346 133.127073 193.104766 198.324291 51.956724
106.614409 69.174428 104.973121 134.334496 193.593637 198.393479 52.049412
107.568225 81.672923 107.139075 135.541467 194.086622 198.465340 52.140986
108.522117 94.444865 109.297898 136.747969 194.583660 198.539851 52.231423
109.476075 107.506315 111.445616 137.953983 195.084686 198.616983 52.320700
110.430086 120.854143 113.578698 139.159486 195.589632 198.696711 52.408791
111.384137 134.466621 115.694043 140.364455 196.098433 198.779006 52.495676
112.338216 148.306201 117.788986 141.568868 196.611020 198.863842 52.581333
113.292317 162.324244 119.861297 142.772705 197.127329 198.951195 52.665750
114.246440 176.466870 121.909145 143.975949 197.647297 199.041044 52.748916
115.200588 190.680575 123.931071 145.178586 198.170861 199.133369 52.830822
116.154772 204.916296 125.925939 146.380601 198.697959 199.228149 52.911462
117.109002 219.131114 127.892897 147.581983 199.228527 199.325361 52.990829
118.063292 233.287609 129.831327 148.782716 199.762501 199.424980 53.068909
119.017655 247.351700 131.740811 149.982786 200.299814 199.526973 53.145689
119.972106 261.290247 133.621088 151.182176 200.840403 199.631309 53.221149
120.926658 275.069674 135.472022 152.380871 201.384203 199.737951 53.295268
121.881331 288.656449 137.293578 153.578859 201.931158 199.846867 53.368025
122.836144 302.019599 139.085793 154.776132 202.481218 199.958025 53.439400
123.791122 315.134676 140.848754 155.972687 203.034339 200.071399 53.509377
124.746292 327.988143 142.582578 157.168523 203.590487 200.186966 53.577941
125.701678 340.581052 144.287397 158.363645 204.149632 200.304706 53.645081
126.657308 352.931184 145.963337 159.558055 204.711748 200.424601 53.710786
127.613205 5.073375 147.610506 160.751759 205.276813 200.546634 53.775046
128.569390 17.058217 149.228984 161.944756 205.844803 200.670787 53.837848
129.525880 28.949566 150.818813 163.137049 206.415696 200.797042 53.899182
130.482690 40.821287 152.379986 164.328634 206.989469 200.925378 53.959034
131.439831 52.753493 153.912441 165.519506 207.566099 201.055775 54.017388
132.397310 64.828259 155.416053 166.709659 208.145560 201.188208 54.074230
133.355130 77.124633 156.890626 167.899082 208.727827 201.322654 54.129542
134.313291 89.712680 158.335891 169.087761 209.312872 201.459087 54.183304
135.271787 102.646490 159.751489 170.275680 209.900665 201.597476 54.235497
136.230609 115.956563 161.136976 171.462816 210.491175 201.737793 54.286099
137.189744 129.642800 162.491805 172.649148 211.084368 201.880008 54.335092
138.149180 143.670224 163.815330 173.834649 211.680212 202.024091 54.382457
139.108904 157.969915 165.106793 175.019294 212.278673 202.170016 54.428183
140.068909 172.446798 166.365317 176.203060 212.879721 202.317761 54.472262
141.029190 186.993586 167.589902 177.385923 213.483323 202.467304 54.514692
141.989747 201.507350 168.779408 178.567860 214.089448 202.618626 54.555470
142.950582 215.903739 169.932546 179.748844 214.698060 202.771704 54.594595
143.911697 230.124887 171.047867 180.928847 215.309119 202.926513 54.632061
144.873095 244.139847 172.123748 182.107840 215.922585 203.083021 54.667859
145.834779 257.939181 173.158385 183.285791 216.538413 203.241197 54.701976
146.796756 271.526679 174.149777 184.462669 217.156561 203.401006 54.734399
147.759035 284.911122 175.095722 185.638448 217.776990 203.562416 54.765112
148.721632 298.100131 175.993797 186.813104 218.399667 203.725395 54.794104
149.684564 311.097117 176.841354 187.986619 219.024562 203.889917 54.821363
150.647854 323.901439 177.635504 189.158980 219.651653 204.055959 54.846882
151.611526 336.511194 178.373110 190.330178 220.280924 204.223500 54.870655
152.575606 348.927535 179.050779 191.500206 220.912363 204.392522 54.892680
153.540121 1.159296 179.664860 192.669061 221.545959 204.563010 54.912953
154.505094 13.226848 180.211453 193.836735 222.181705 204.734946 54.931472
155.470546 25.164510 180.686418 195.003224 222.819592 204.908314 54.948234
156.436497 37.021323 181.085413 196.168517 223.459613 205.083096 54.963234
157.402960 48.860305 181.403934 197.332605 224.101757 205.259272 54.976468
158.369949 60.756417 181.637387 198.495475 224.746015 205.436823 54.987928
159.337471 72.793330 181.781187 199.657110 225.392376 205.615725 54.997609
160.305532 85.058834 181.830885 200.817493 226.040827 205.795955 55.005501
161.274131 97.638492 181.782341 201.976602 226.691353 205.977488 55.011596
162.243267 110.607032 181.631937 203.134412 227.343940 206.160297 55.015885
163.212933 124.017340 181.376842 204.290897 227.998572 206.344355 55.018359
164.183117 137.887965 181.015326 205.446025 228.655230 206.529635 55.019011
165.153809 152.191832 180.547126 206.599764 229.313899 206.716111 55.017838
166.124998 166.850774 179.973831 207.752079 229.974562 206.903763 55.014842
167.096675 181.740752 179.299300 208.902934 230.637205 207.092571 55.010032
168.068829 196.709666 178.530040 210.052290 231.301813 207.282520 55.003420
169.041455 211.603771 177.675535 211.200102 231.968365 207.473590 54.995019
170.014542 226.293764 176.748455 212.346318 232.636836 207.665761 54.984840
170.988081 240.691739 175.764699 213.490880 233.307194 207.859005 54.972888
171.962062 254.755271 174.743226 214.633725 233.979405 208.053291 54.959166
172.936479 268.480757 173.705651 215.774790 234.653432 208.248587 54.943674
173.911331 281.891164 172.675590 216.914015 235.329242 208.444862 54.926413
174.886620 295.023034 171.677818 218.051343 236.006807 208.642087 54.907385
175.862356 307.915766 170.737274 219.186721 236.686101 208.840237 54.886598
176.838554 320.604475 169.878039 220.320100 237.367106 209.039290 54.864058
177.815230 333.116569 169.122364 221.451437 238.049809 209.239227 54.839777
178.792405 345.471637 168.489837 222.580689 238.734198 209.440031 54.813769
179.770101 357.683903 167.996769 223.707816 239.420266 209.641688 54.786047
180.748341 9.766292 167.655799 224.832778 240.108008 209.844182 54.756628
181.727144 21.735119 167.475742 225.955533 240.797420 210.047500 54.725525
182.706530 33.614444 167.461639 227.076040 241.488495 210.251625 54.692755
183.686515 45.439413 167.614969 228.194252 242.181230 210.456540 54.658330
184.667113 57.258207 167.933985 229.310121 242.875618 210.662227 54.622264
185.648334 69.132457 168.414121 230.423595 243.571653 210.868666 54.584569
186.630186 81.136086 169.048445 231.534620 244.269325 211.075836 54.545259
187.612673 93.352440 169.828132 232.643137 244.968627 211.283713 54.504343
188.595796 105.869309 170.742923 233.749084 245.669548 211.492274 54.461836
189.579556 118.771221 171.781576 234.852394 246.372078 211.701495 54.417748
190.563946 132.128399 172.932279 235.952999 247.076207 211.911350 54.372094
191.548960 145.982460 174.183024 237.050826 247.781924 212.121817 54.324891
192.534590 160.330702 175.521931 238.145798 248.489220 212.332873 54.276161
193.520827 175.113513 176.937517 239.237834 249.198090 212.544500 54.225931
194.507661 190.211659 178.418906 240.326846 249.908525 212.756684 54.174234
195.495080 205.459033 179.955977 241.412736 250.620517 212.969409 54.121107
196.483066 220.670379 181.539461 242.495392 251.334050 213.182657 54.066584
197.471601 235.675200 183.160991 243.574688 252.049101 213.396405 54.010698
198.460661 250.345298 184.813107 244.650483 252.765640 213.610625 53.953476
199.450222 264.607460 186.489240 245.722628 253.483630 213.825283 53.894939
200.440268 278.440995 188.183673 246.790969 254.203036 214.040347 53.835112
201.430787 291.865659 189.891477 247.855353 254.923829 214.255788 53.774020
202.421774 304.926510 191.608449 248.915629 255.645981 214.471580 53.711690
203.413234 317.680195 193.331035 249.971648 256.369472 214.687701 53.648155
204.405173 330.184659 195.056258 251.023259 257.094287 214.904133 53.583449
205.397603 342.492604 196.781648 252.070313 257.820411 215.120860 53.517608
206.390538 354.648304 198.505176 253.112657 258.547837 215.337866 53.450670
207.383992 6.687159 200.225192 254.150136 259.276554 215.555137 53.382673
208.377981 18.637361 201.940373 255.182590 260.006557 215.772658 53.313657
209.372520 30.523011 203.649675 256.209855 260.737839 215.990415 53.243658
210.367622 42.368022 205.352287 257.231758 261.470392 216.208390 53.172714
211.363299 54.200121 207.047600 258.248122 262.204210 216.426566 53.100862
212.359561 66.054342 208.735171 259.258761 262.939283 216.644924 53.028137
213.356415 77.975520 210.414697 260.263482 263.675605 216.863443 52.954573
214.353866 90.019402 212.085994 261.262084 264.413164 217.082102 52.880206
215.351917 102.252073 213.748971 262.254354 265.151951 217.300877 52.805068
216.350569 114.747292 215.403621 263.240075 265.891955 217.519742 52.729196
217.349822 127.581224 217.050008 264.219019 266.633168 217.738647 52.652624
218.349673 140.823982 218.688354 265.190947 267.375580 217.957532 52.575392
219.350118 154.527671 220.318594 266.155613 268.119184 218.176499 52.497539
220.351153 168.711720 221.941046 267.112759 268.863974 218.395493 52.419113
221.352772 183.348305 223.555936 268.062111 269.609948 218.614469 52.340162
222.354965 198.353179 225.163505 269.003381 270.357100 218.833409 52.260743
223.357718 213.588186 226.764008 269.936255 271.105425 219.052300 52.180909
224.361010 228.878881 228.357705 270.860390 271.854906 219.271120 52.100716
225.364812 244.043827 229.944854 271.775410 272.605520 219.489842 52.020210
226.369088 258.925673 231.525710 272.680908 273.357235 219.708435 51.939434
227.373803 273.413279 233.100522 273.576453 274.110014 219.926863 51.858427
228.378929 287.449613 234.669538 274.461593 274.863820 220.145093 51.777229
229.384443 301.027055 236.233004 275.335865 275.618622 220.363094 51.695881
230.390334 314.175568 237.791157 276.198794 276.374394 220.580843 51.614429
231.396596 326.949093 239.344228 277.049891 277.131117 220.798319 51.532922
232.403230 339.413510 240.892430 277.888654 277.888772 221.015504 51.451409
233.410239 351.637504 242.435958 278.714565 278.647346 221.232382 51.369941
234.417627 3.686435 243.974979 279.527086 279.406827 221.448935 51.288568
235.425404 15.618784 245.509634 280.325661 280.167204 221.665148 51.207339
236.433574 27.484694 247.040027 281.109712 280.928465 221.881004 51.126304
237.442146 39.326164 248.566222 281.878640 281.690600 222.096486 51.045510
238.451127 51.178524 250.088236 282.631820 282.453598 222.311573 50.965000
239.460522 63.072832 251.606033 283.368607 283.217447 222.526244 50.884821
240.470335 75.038776 253.119518 284.088328 283.982134 222.740478 50.805012
241.480571 87.107627 254.628524 284.790288 284.747649 222.954250 50.725615
242.491231 99.314712 256.132807 285.473766 285.513977 223.167534 50.646669
243.502316 111.700900 257.632034 286.138016 286.281106 223.380305 50.568212
244.513828 124.312569 259.125769 286.782265 287.049026 223.592537 50.490285
245.525765 137.199541 260.613457 287.405717 287.817725 223.804204 50.412928
246.538129 150.410547 262.094413 288.007547 288.587197 224.015283 50.336184
247.550918 163.985962 263.567794 288.586908 289.357435 224.225750 50.260097
248.564132 177.948102 265.032581 289.142920 290.128435 224.435585 50.184717
249.577767 192.290375 266.487547 289.674675 290.900195 224.644771 50.110095
250.591816 206.967949 267.931225 290.181229 291.672710 224.853287 50.036283
251.606265 221.893772 269.361868 290.661598 292.445973 225.061113 49.963332
252.621091 236.943470 270.777401 291.114752 293.219968 225.268223 49.891290
253.636260 251.970119 272.175376 291.539614 293.994670 225.474585 49.820198
254.651731 266.825758 273.552913 291.935071 294.770047 225.680161 49.750089
255.667464 281.383339 274.906646 292.299974 295.546062 225.884912 49.680996
256.683419 295.552749 276.232654 292.633166 296.322679 226.088804 49.612952
257.699568 309.287604 277.526391 292.933486 297.099868 226.291804 49.545990
258.715890 322.583349 278.782596 293.199787 297.877602 226.493886 49.480149
259.732372 335.469653 279.995204 293.430948 298.655860 226.695030 49.415468
260.749006 348.000511 281.157244 293.625881 299.434624 226.895215 49.351986
261.765788 0.244585 282.260748 293.783545 300.213880 227.094422 49.289744
262.782714 12.277090 283.296658 293.902959 300.993610 227.292633 49.228777
263.799785 24.173610 284.254758 293.983218 301.773802 227.489827 49.169121
264.816998 36.005691 285.123642 294.023509 302.554441 227.685983 49.110809
265.834355 47.837891 285.890730 294.023133 303.335511 227.881079 49.053873
266.851854 59.726017 286.542377 293.981522 304.116999 228.075092 48.998340
267.869495 71.716333 287.064095 293.898268 304.898888 228.267996 48.944237
268.887279 83.845643 287.440938 293.773145 305.681164 228.459764 48.891587
269.905205 96.142158 287.658102 293.606133 306.463810 228.650369 48.840413
270.923272 108.627013 287.701760 293.397443 307.246813 228.839781 48.790734
271.941482 121.316205 287.560182 293.147545 308.030157 229.027970 48.742571
272.959837 134.222538 287.225098 292.857184 308.813832 229.214909 48.695945
273.978339 147.357094 286.693262 292.527403 309.597828 229.400569 48.650877
274.996992 160.729638 285.968029 292.159558 310.382139 229.584925 48.607393
276.015801 174.347490 285.060733 291.755326 311.166762 229.767953 48.565519
277.034768 188.212598 283.991530 291.316708 311.951695 229.949631 48.525285
278.053895 202.316997 282.789407 290.846029 312.736936 230.129935 48.486719
279.073176 216.637398 281.491124 290.345923 313.522479 230.308843 48.449851
280.092599 231.130328 280.139071 289.819322 314.308317 230.486326 48.414706
281.112141 245.729695 278.778278 289.269426 315.094433 230.662351 48.381303
282.131770 260.348610 277.453053 288.699684 315.880802 230.836881 48.349657
283.151448 274.886406 276.203817 288.113764 316.667394 231.009874 48.319778
284.171133 289.240165 275.064645 287.515527 317.454177 231.181290 48.291673
285.190788 303.318246 274.061811 286.908989 318.241119 231.351090 48.265352
286.210378 317.052377 273.213382 286.298288 319.028192 231.519242 48.240825
287.229880 330.405393 272.529672 285.687631 319.815371 231.685719 48.218107
288.249275 343.373384 272.014295 285.081248 320.602637 231.850497 48.197211
289.268547 355.982918 271.665498 284.483327 321.389973 232.013553 48.178154
290.287688 8.285125 271.477551 283.897964 322.177362 232.174866 48.160949
291.306687 20.348584 271.442010 283.329103 322.964789 232.334414 48.145606
292.325536 32.252381 271.548786 282.780490 323.752236 232.492173 48.132134
293.344230 44.080018 271.786983 282.255631 324.539688 232.648118 48.120541
294.362762 55.914260 272.145517 281.757756 325.327129 232.802223 48.110831
295.381125 67.832718 272.613550 281.289793 326.114541 232.954461 48.103005
296.399316 79.903897 273.180767 280.854353 326.901908 233.104804 48.097064
297.417330 92.183575 273.837554 280.453712 327.689213 233.253221 48.093006
298.435165 104.711602 274.575072 280.089817 328.476440 233.399682 48.090827
299.452819 117.509544 275.385290 279.764283 329.263572 233.544155 48.090523
300.470295 130.579783 276.260973 279.478402 330.050598 233.686608 48.092089
301.487597 143.906726 277.195646 279.233158 330.837506 233.827012 48.095523
302.504734 157.460423 278.183541 279.029241 331.624292 233.965340 48.100825
303.521716 171.202201 279.219546 278.867063 332.410954 234.101565 48.107998
304.538555 185.091122 280.299137 278.746785 333.197492 234.235664 48.117049
305.555260 199.089556 281.418324 278.668328 333.983908 234.367613 48.127982
306.571838 213.166257 282.573593 278.631405 334.770201 234.497386 48.140805
307.588286 227.296072 283.761850 278.635541 335.556368 234.624955 48.155519
308.604594 241.456499 284.980375 278.680098 336.342398 234.750288 48.172124
309.620745 255.622334 286.226780 278.764298 337.128276 234.873346 48.190612
310.636712 269.760362 287.498972 278.887255 337.913980 234.994091 48.210976
311.652462 283.826228 288.795122 279.047998 338.699486 235.112481 48.233201
312.667962 297.765153 290.113638 279.245494 339.484767 235.228478 48.257276
313.683180 311.517037 291.453139 279.478671 340.269800 235.342046 48.283189
314.698088 325.024912 292.812441 279.746441 341.054561 235.453155 48.310934
315.712661 338.244444 294.190525 280.047706 341.839034 235.561781 48.340505
316.726879 351.151834 295.586527 280.381371 342.623200 235.667901 48.371895
317.740726 3.748248 296.999718 280.746349 343.407046 235.771494 48.405102
318.754188 16.060333 298.429484 281.141567 344.190556 235.872541 48.440118
319.767252 28.137557 299.875318 281.565966 344.973717 235.971020 48.476934
320.779906 40.047655 301.336809 282.018507 345.756512 236.066910 48.515541
321.792141 51.871336 302.813624 282.498172 346.538926 236.160188 48.555926
322.803945 63.696901 304.305510 283.003967 347.320943 236.250829 48.598075
323.815310 75.614896 305.812280 283.534923 348.102547 236.338811 48.641971
324.826229 87.712576 307.333806 284.090101 348.883722 236.424106 48.687597
325.836694 100.067811 308.870017 284.668588 349.664452 236.506690 48.734935
326.846703 112.742250 310.420894 285.269504 350.444722 236.586536 48.783966
327.856254 125.774083 311.986462 285.891998 351.224518 236.663619 48.834669
328.865350 139.171559 313.566789 286.535253 352.003830 236.737913 48.887026
329.874002 152.909277 315.161982 287.198480 352.782652 236.809396 48.941022
330.882222 166.929546 316.772185 287.880920 353.560983 236.878049 48.996645
331.890030 181.150206 318.397573 288.581838 354.338827 236.943855 49.053887
332.897446 195.477982 320.038346 289.300525 355.116190 237.006798 49.112741
333.904489 209.823885 321.694720 290.036285 355.893077 237.066863 49.173202
334.911171 224.115968 323.366923 290.788440 356.669493 237.124029 49.235261
335.917496 238.305821 325.055187 291.556324 357.445433 237.178274 49.298904
336.923458 252.367886 326.759743 292.339288 358.220891 237.229569 49.364116
337.929046 266.293206 328.480818 293.136696 358.995851 237.277887 49.430875
338.934240 280.080531 330.218628 293.947938 359.770299 237.323197 49.499159
339.939020 293.727784 331.973376 294.772425 0.544215 237.365473 49.568946
340.943363 307.226178 333.745243 295.609597 1.317583 237.404691 49.640217
341.947247 320.558306 335.534381 296.458922 2.090387 237.440833 49.712952
342.950651 333.700383 337.340901 297.319898 2.862613 237.473886 49.787135
343.953560 346.627744 339.164859 298.192053 3.634250 237.503841 49.862754
344.955955 359.321863 341.006238 299.074939 4.405286 237.530693 49.939793
345.957823 11.776938 342.864930 299.968137 5.175712 237.554436 50.018240
346.959151 24.004518 344.740712 300.871248 5.945515 237.575070 50.098079
347.959923 36.035534 346.633218 301.783897 6.714685 237.592589 50.179293
348.960129 47.919875 348.541916 302.705723 7.483207 237.606991 50.261864
349.959756 59.724154 350.466063 303.636387 8.251070 237.618272 50.345769
350.958792 71.528301 352.404663 304.575566 9.018260 237.626430 50.430988
351.957228 83.421345 354.356443 305.522950 9.784761 237.631459 50.517498
352.955054 95.496359 356.319807 306.478246 10.550562 237.633359 50.605274
353.952264 107.844186 358.292778 307.441177 11.315648 237.632126 50.694292
354.948854 120.545459 0.272953 308.411478 12.080007 237.627759 50.784527
355.944822 133.660726 2.257458 309.388901 12.843631 237.620260 50.875957
356.940174 147.219360 4.242906 310.373211 13.606511 237.609631 50.968558
357.934922 161.209480 6.225371 311.364190 14.368646 237.595878 51.062313
358.929084 175.572643 8.200362 312.361630 15.130041 237.579011 51.157207
359.922687 190.207395 10.162824 313.365336 15.890703 237.559045 51.253228
0.915757 204.983492 12.107154 314.375118 16.650646 237.535993 51.350369
1.908323 219.763953 14.027240 315.390785 17.409878 237.509870 51.448619
2.900402 234.427889 15.916531 316.412142 18.168406 237.480684 51.547963
3.892006 248.886621 17.768128 317.438988 18.926229 237.448440 51.648381
4.883137 263.089198 19.574903 318.471122 19.683342 237.413143 51.749850
5.873791 277.018293 21.329636 319.508341 20.439735 237.374797 51.852345
6.863959 290.680396 23.025145 320.550445 21.195397 237.333408 51.955841
7.853632 304.094583 24.654432 321.597246 21.950319 237.288991 52.060315
8.842799 317.282913 26.210792 322.648561 22.704492 237.241564 52.165747
9.831449 330.264041 27.687924 323.704219 23.457910 237.191152 52.272119
10.819574 343.050491 29.079995 324.764060 24.210567 237.137785 52.379414
11.807163 355.649259 30.381697 325.827931 24.962457 237.081498 52.487618
12.794207 8.064907 31.588272 326.895688 25.713575 237.022327 52.596714
13.780696 20.303999 32.695521 327.967196 26.463916 236.960312 52.706688
14.766618 32.379727 33.699803 329.042327 27.213472 236.895495 52.817522
15.751963 44.315745 34.598035 330.120956 27.962234 236.827915 52.929195
16.736719 56.148662 35.387689 331.202967 28.710194 236.757617 53.041688
17.720874 67.929010 36.066804 332.288250 29.457340 236.684641 53.154978
18.704417 79.720781 36.634008 333.376696 30.203662 236.609033 53.269041
19.687338 91.599665 37.088559 334.468207 30.949148 236.530837 53.383854
20.669629 103.649971 37.430401 335.562687 31.693788 236.450098 53.499391
21.651281 115.959977 37.660244 336.660046 32.437572 236.366866 53.615629
22.632292 128.615215 37.779644 337.760202 33.180491 236.281189 53.732544
23.612661 141.689203 37.791105 338.863078 33.922540 236.193120 53.850113
24.592394 155.231621 37.698178 339.968607 34.663716 236.102715 53.968316
25.571503 169.255202 37.505548 341.076728 35.404021 236.010033 54.087136
26.550010 183.724550 37.219110 342.187390 36.143463 235.915136 54.206561
27.527941 198.551816 36.846007 343.300547 36.882054 235.818091 54.326582
28.505330 213.603821 36.394624 344.416157 37.619809 235.718963 54.447189
29.482205 228.721459 35.874537 345.534170 38.356741 235.617817 54.568371
30.458593 243.746315 35.296394 346.654530 39.092858 235.514711 54.690111
31.434511 258.545536 34.671748 347.777170 39.828160 235.409699 54.812387
32.409968 273.027222 34.012839 348.902017 40.562644 235.302836 54.935174
33.384971 287.143817 33.332330 350.028994 41.296308 235.194177 55.058445
34.359521 300.886066 32.643020 351.158025 42.029145 235.083784 55.182178
35.333621 314.272224 31.957543 352.289036 42.761155 234.971728 55.306353
36.307273 327.336685 31.288079 353.421958 43.492337 234.858084 55.430954
37.280476 340.120519 30.646083 354.556725 44.222691 234.742931 55.555964
38.253232 352.664905 30.042063 355.693277 44.952218 234.626353 55.681369
39.225537 5.007513 29.485411 356.831552 45.680918 234.508437 55.807156
40.197389 17.181430 28.984282 357.971495 46.408791 234.389271 55.933309
41.168783 29.216031 28.545545 359.113052 47.135833 234.268942 56.059813
42.139711 41.139164 28.174777 0.256168 47.862042 234.147541 56.186649
43.110165 52.979973 27.876307 1.400792 48.587411 234.025154 56.313799
44.080137 64.771795 27.653296 2.546876 49.311933 233.901871 56.441240
45.049614 76.554643 27.507846 3.694370 50.035600 233.777777 56.568952
46.018588 88.376904 27.441120 4.843231 50.758404 233.652962 56.696911
46.987048 100.296008 27.453470 5.993415 51.480336 233.527510 56.825094
47.954985 112.377804 27.544570 7.144883 52.201388 233.401511 56.953477
48.922395 124.694355 27.713542 8.297600 52.921553 233.275050 57.082038
49.889272 137.319749 27.959068 9.451533 53.640825 233.148218 57.210755
50.855617 150.323477 28.279497 10.606657 54.359202 233.021103 57.339610
51.821437 163.761099 28.672940 11.762952 55.076686 232.893796 57.468585
52.786743 177.662621 29.137347 12.920405 55.793281 232.766391 57.597666
53.751554 192.020325 29.670576 14.079008 56.508999 232.638981 57.726843
54.715897 206.779486 30.270447 15.238759 57.223852 232.511660 57.856109
55.679801 221.836538 30.934784 16.399659 57.937856 232.384520 57.985452
56.643297 237.048196 31.661444 17.561702 58.651023 232.257646 58.114858
57.606409 252.251207 32.448347 18.724878 59.363361 232.131115 58.244299
58.569161 267.287529 33.293488 19.889167 60.074874 232.005002 58.373750
59.531568 282.027067 34.194962 21.054542 60.785562 231.879378 58.503205
60.493646 296.381690 35.150980 22.220976 61.495427 231.754315 58.632649
61.455408 310.308582 36.159877 23.388441 62.204474 231.629895 58.762054
62.416868 323.805068 37.220120 24.556909 62.912709 231.506202 58.891397
63.378038 336.898852 38.330316 25.726356 63.620122 231.383323 59.020662
64.338929 349.637247 39.489208 26.896758 64.326551 231.261349 59.149837
65.299547 2.077700 40.695675 28.068091 65.032211 231.140371 59.278909
66.259898 14.280575 41.948728 29.240332 65.737213 231.020478 59.407864
67.219984 26.304360 43.247510 30.413457 66.441422 230.901757 59.536688
68.179805 38.202995 44.591282 31.587443 67.144824 230.784294 59.665364
69.139357 50.024949 45.979423 32.762263 67.847421 230.668172 59.793874
70.098635 61.813612 47.411416 33.937895 68.549210 230.553471 59.922198
71.057630 73.608639 48.886841 35.114312 69.250187 230.440267 60.050315
72.016336 85.447869 50.405358 36.291491 69.950347 230.328636 60.178203
72.974742 97.369435 51.966694 37.469410 70.649683 230.218649 60.305840
73.932839 109.413689 53.570624 38.648046 71.348187 230.110377 60.433203
74.890618 121.624515 55.216951 39.827380 72.045854 230.003886 60.560269
75.848073 134.049609 56.905477 41.007397 72.742678 229.899245 60.687017
76.805202 146.739281 58.635977 42.188085 73.438658 229.796518 60.813429
77.762004 159.743352 60.408161 43.369436 74.133793 229.695770 60.939486
78.718484 173.105817 62.221641 44.551449 74.828087 229.597066 61.065176
79.674653 186.857263 64.075877 45.734126 75.521547 229.500470 61.190485
80.630528 201.005634 65.970140 46.917475 76.214184 229.406043 61.315405
81.586129 215.526954 67.903450 48.101509 76.906011 229.313846 61.439928
82.541481 230.358685 69.874533 49.286238 77.597041 229.223932 61.564042
83.496607 245.399039 71.881761 50.471674 78.287284 229.136346 61.687732
84.451530 260.514701 73.923111 51.657819 78.976745 229.051129 61.810979
85.406273 275.556920 75.996139 52.844676 79.665428 228.968312 61.933757
86.360856 290.382467 78.097955 54.032239 80.353334 228.887928 62.056041
87.315302 304.873646 80.225238 55.220507 81.040468 228.810010 62.177810
88.269633 318.951916 82.374254 56.409476 81.726837 228.734598 62.299045
89.223872 332.582525 84.540912 57.599146 82.412450 228.661736 62.419731
90.178042 345.771062 86.720829 58.789515 83.097319 228.591469 62.539856
91.132160 358.554969 88.909425 59.980581 83.781453 228.523842 62.659409
92.086240 10.993326 91.102030 61.172339 84.464859 228.458898 62.778377
93.040293 23.157303 93.294011 62.364784 85.147544 228.396680 62.896745
93.994324 35.122423 95.480811 63.557907 85.829509 228.337223 63.014498
94.948338 46.962889 97.658137 64.751699 86.510755 228.280564 63.131617
95.902333 58.747733 99.822017 65.946149 87.191282 228.226733 63.248085
96.856308 70.538458 101.968837 67.141244 87.871085 228.175758 63.363880
97.810257 82.387854 104.095395 68.336970 88.550160 228.127663 63.478980
98.764173 94.339787 106.198914 69.533315 89.228501 228.082471 63.593362
99.718047 106.429834 108.277040 70.730264 89.906101 228.040200 63.707004
100.671870 118.686644 110.327823 71.927805 90.582953 228.000869 63.819883
101.625634 131.133814 112.349682 73.125925 91.259051 227.964493 63.931978
102.579332 143.791964 114.341375 74.324617 91.934392 227.931088 64.043267
103.532959 156.680521 116.301950 75.523876 92.608974 227.900667 64.153735
104.486516 169.818621 118.230703 76.723701 93.282799 227.873244 64.263365
105.440006 183.224520 120.127137 77.924095 93.955872 227.848835 64.372146
106.393436 196.913019 121.990923 79.125066 94.628200 227.827451 64.480068
107.346819 210.890723 123.821856 80.326623 95.299794 227.809103 64.587120
108.300168 225.149486 125.619829 81.528779 95.970662 227.793797 64.693291
109.253499 239.659199 127.384796 82.731544 96.640815 227.781535 64.798569
110.206828 254.361976 129.116752 83.934928 97.310257 227.772312 64.902936
111.160173 269.170497 130.815708 85.138936 97.978993 227.766116 65.006369
112.113551 283.972956 132.481676 86.343575 98.647025 227.762935 65.108844
113.066985 298.645299 134.114654 87.548849 99.314357 227.762755 65.210337
114.020500 313.068522 135.714617 88.754766 99.980996 227.765567 65.310829
114.974125 327.146225 137.281502 89.961336 100.646952 227.771368 65.410302
115.927889 340.817309 138.815194 91.168570 101.312238 227.780158 65.508744
116.881820 354.060926 140.315519 92.376478 101.976867 227.791941 65.606144
117.835942 6.894003 141.782228 93.585067 102.640852 227.806719 65.702491
118.790273 19.363897 143.214988 94.794340 103.304200 227.824493 65.797770
119.744829 31.539180 144.613378 96.004299 103.966917 227.845261 65.891967
120.699618 43.500751 145.976875 97.214940 104.629006 227.869019 65.985065
121.654647 55.334327 147.304856 98.426260 105.290467 227.895760 66.077045
122.609918 67.124480 148.596583 99.638251 105.951299 227.925476 66.167887
123.565432 78.949955 149.851199 100.850905 106.611497 227.958155 66.257571
124.521183 90.879927 151.067720 102.064209 107.271057 227.993784 66.346073
125.477168 102.970974 152.245029 103.278153 107.929972 228.032348 66.433372
126.433378 115.264840 153.381865 104.492723 108.588234 228.073832 66.519444
127.389804 127.787272 154.476816 105.707908 109.245836 228.118217 66.604269
128.346438 140.548349 155.528313 106.923696 109.902774 228.165489 66.687826
129.303272 153.544639 156.534620 108.140076 110.559042 228.215630 66.770096
130.260301 166.763079 157.493830 109.357044 111.214640 228.268625 66.851067
131.217522 180.185942 158.403853 110.574596 111.869569 228.324461 66.930725
132.174934 193.795647 159.262415 111.792732 112.523835 228.383123 67.009061
133.132542 207.577969 160.067050 113.011453 113.177442 228.444594 67.086066
134.090349 221.522438 160.815099 114.230763 113.830398 228.508857 67.161730
135.048361 235.619397 161.503712 115.450664 114.482708 228.575890 67.236041
136.006584 249.854165 162.129856 116.671157 115.134375 228.645667 67.308985
136.965026 264.199764 162.690327 117.892243 115.785402 228.718155 67.380542
137.923697 278.610600 163.181775 119.113921 116.435789 228.793323 67.450691
138.882611 293.019885 163.600740 120.336191 117.085538 228.871137 67.519410
139.841786 307.343052 163.943697 121.559057 117.734655 228.951565 67.586681
140.801248 321.487535 164.207119 122.782528 118.383147 229.034583 67.652486
141.761027 335.366743 164.387556 124.006613 119.031027 229.120170 67.716815
142.721153 348.914078 164.481733 125.231325 119.678310 229.208309 67.779656
143.681657 2.092928 164.486675 126.456674 120.325008 229.298987 67.841002
144.642565 14.900505 164.399863 127.682669 120.971133 229.392188 67.900843
145.603898 27.365911 164.219414 128.909314 121.616692 229.487895 67.959168
146.565673 39.544404 163.944298 130.136608 122.261692 229.586092 68.015962
147.527902 51.510118 163.574582 131.364549 122.906132 229.686757 68.071211
148.490592 63.348806 163.111687 132.593129 123.550012 229.789868 68.124898
149.453748 75.151296 162.558656 133.822341 124.193330 229.895402 68.177005
150.417371 87.007686 161.920408 135.052174 124.836079 230.003335 68.227515
151.381460 99.001934 161.203954 136.282614 125.478254 230.113640 68.276408
152.346010 111.206521 160.418556 137.513648 126.119846 230.226292 68.323667
153.311015 123.677129 159.575788 138.745260 126.760849 230.341263 68.369272
154.276468 136.447775 158.689485 139.977436 127.401252 230.458527 68.413208
155.242360 149.527402 157.775557 141.210159 128.041050 230.578060 68.455460
156.208682 162.899297 156.851657 142.443417 128.680238 230.699836 68.496017
157.175426 176.524463 155.936724 143.677198 129.318813 230.823836 68.534872
158.142588 190.349036 155.050410 144.911493 129.956776 230.950037 68.572021
159.110161 204.314311 154.212458 146.146295 130.594128 231.078419 68.607459
160.078141 218.366585 153.442046 147.381595 131.230871 231.208957 68.641185
161.046523 232.463929 152.757186 148.617384 131.867007 231.341627 68.673192
162.015301 246.578000 152.174198 149.853653 132.502534 231.476395 68.703473
162.984473 260.690827 151.707294 151.090390 133.137452 231.613229 68.732015
163.954035 274.788063 151.368302 152.327584 133.771756 231.752091 68.758806
164.923992 288.851160 151.166508 153.565226 134.405446 231.892944 68.783833
165.894350 302.851153 151.108628 154.803310 135.038523 232.035756 68.807084
166.865126 316.746296 151.198859 156.041835 135.670992 232.180494 68.828549
167.836341 330.484681 151.439007 157.280805 136.302862 232.327135 68.848224
168.808020 344.011381 151.828659 158.520227 136.934146 232.475657 68.866107
169.780192 357.278058 152.365382 159.760109 137.564855 232.626042 68.882197
170.752885 10.252212 153.044941 161.000459 138.195002 232.778272 68.896495
171.726123 22.923652 153.861520 162.241283 138.824595 232.932330 68.908999
172.699927 35.307084 154.807952 163.482581 139.453642 233.088196 68.919707
173.674313 47.441119 155.875961 164.724354 140.082143 233.245849 68.928615
174.649293 59.384812 157.056400 165.966596 140.710098 233.405268 68.935715
175.624875 71.212981 158.339499 167.209300 141.337505 233.566427 68.941003
176.601063 83.011113 159.715112 168.452455 141.964356 233.729302 68.944471
177.577861 94.870182 161.172960 169.696052 142.590645 233.893866 68.946112
178.555268 106.881225 162.702849 170.940076 143.216364 234.060094 68.945921
179.533281 119.129287 164.294878 172.184515 143.841503 234.227959 68.943890
180.511896 131.686453 165.939609 173.429354 144.466051 234.397436 68.940018
181.491106 144.604051 167.628202 174.674578 145.090000 234.568499 68.934301
182.470904 157.904959 169.352511 175.920172 145.713340 234.741125 68.926740
183.451281 171.577901 171.105145 177.166124 146.336063 234.915292 68.917341
184.432228 185.576251 172.879493 178.412422 146.958165 235.090980 68.906113
185.413736 199.823363 174.669722 179.659053 147.579642 235.268171 68.893068
186.395792 214.224394 176.470742 180.906005 148.200491 235.446843 68.878218
187.378383 228.681795 178.278168 182.153263 148.820707 235.626974 68.861576
188.361492 243.109785 180.088262 183.400810 149.440284 235.808534 68.843150
189.345100 257.443590 181.897871 184.648627 150.059213 235.991490 68.822945
190.329194 271.641667 183.704370 185.896692 150.677485 236.175808 68.800966
191.313760 285.681886 185.505598 187.144990 151.295092 236.361451 68.777216
192.298795 299.554335 187.299805 188.393507 151.912032 236.548387 68.751700
193.284301 313.253659 189.085593 189.642235 152.528304 236.736587 68.724428
194.270287 326.773204 190.861875 190.891173 153.143913 236.926027 68.695413
195.256769 340.102250 192.627818 192.140323 153.758866 237.116685 68.664671
196.243767 353.226565 194.382812 193.389691 154.373173 237.308544 68.632221
197.231301 6.131666 196.126430 194.639283 154.986843 237.501588 68.598080
198.219393 18.807553 197.858403 195.889105 155.599884 237.695800 68.562268
199.208062 31.253524 199.578589 197.139164 156.212301 237.891163 68.524804
200.197325 43.481938 201.286904 198.389462 156.824095 238.087658 68.485704
201.187195 55.520335 202.983384 199.639999 157.435265 238.285265 68.444984
202.177681 67.411828 204.668139 200.890772 158.045806 238.483962 68.402658
203.168789 79.214085 206.341322 202.141779 158.655711 238.683726 68.358741
204.160525 90.997251 208.003125 203.393014 159.264970 238.884533 68.313249
205.152889 102.841051 209.653776 204.644471 159.873573 239.086359 68.266195
206.145882 114.831071 211.293524 205.896144 160.481508 239.289180 68.217598
207.139502 127.053951 212.922636 207.148026 161.088763 239.492972 68.167476
208.133747 139.591085 214.541392 208.400105 161.695324 239.697712 68.115849
209.128611 152.510552 216.150076 209.652372 162.301178 239.903378 68.062740
210.124089 165.857487 217.748974 210.904816 162.906312 240.109950 68.008178
211.120174 179.644138 219.338368 212.157432 163.510716 240.317410 67.952191
212.116857 193.842147 220.918534 213.410217 164.114378 240.525739 67.894815
213.114125 208.380463 222.489732 214.663162 164.717289 240.734923 67.836087
214.111961 223.151635 224.052207 215.916258 165.319438 240.944940 67.776044
215.110341 238.026560 225.606176 217.169490 165.920811 241.155767 67.714722
216.109237 252.874057 227.151831 218.422838 166.521391 241.367375 67.652151
217.108619 267.579401 228.689333 219.676276 167.121158 241.579728 67.588360
218.108458 282.056665 230.218815 220.929782 167.720096 241.792792 67.523376
219.108732 296.252820 231.740382 222.183338 168.318192 242.006532 67.457226
220.109428 310.144802 233.254107 223.436930 168.915438 242.220921 67.389944
221.110543 323.732442 234.760027 224.690554 169.511831 242.435935 67.321566
222.112080 337.030264 236.258139 225.944210 170.107375 242.651553 67.252134
223.114045 350.060264 237.748389 227.197902 170.702072 242.867759 67.181688
224.116452 2.846751 239.230666 228.451635 171.295926 243.084538 67.110271
225.119311 15.413549 240.704792 229.705418 171.888941 243.301873 67.037927
226.122636 27.783302 242.170513 230.959256 172.481117 243.519748 66.964697
227.126438 39.978394 243.627487 232.213155 173.072453 243.738146 66.890621
228.130726 52.022848 245.075271 233.467120 173.662943 243.957049 66.815739
229.135509 63.944623 246.513311 234.721153 174.252581 244.176434 66.740088
230.140792 75.777796 247.940923 235.975255 174.841354 244.396282 66.663706
231.146579 87.564266 249.357279 237.229427 175.429249 244.616568 66.586630
232.152872 99.354757 250.761386 238.483668 176.016252 244.837270 66.508897
233.159671 111.208933 252.152060 239.737976 176.602345 245.058365 66.430544
234.166976 123.194499 253.527903 240.992351 177.187512 245.279830 66.351613
235.174787 135.385031 254.887273 242.246792 177.771732 245.501643 66.272142
236.183102 147.856218 256.228242 243.501300 178.354988 245.723782 66.192176
237.191918 160.680108 257.548564 244.755874 178.937261 245.946228 66.111761
238.201232 173.917074 258.845623 246.010516 179.518532 246.168962 66.030944
239.211040 187.605661 260.116380 247.265227 180.098782 246.391967 65.949777
240.221333 201.751493 261.357310 248.520010 180.677992 246.615227 65.868313
241.232100 216.317771 262.564339 249.774861 181.256142 246.838726 65.786610
242.243320 231.221078 263.732760 251.029775 181.833208 247.062443 65.704719
243.254965 246.336055 264.857151 252.284737 182.409164 247.286353 65.622692
244.266997 261.510199 265.931292 253.539725 182.983979 247.510424 65.540573
245.279376 276.585981 266.948081 254.794713 183.557620 247.734621 65.458404
246.292063 291.424046 267.899452 256.049675 184.130058 247.958912 65.376225
247.305026 305.920743 268.776311 257.304591 184.701271 248.183269 65.294079
248.318244 320.016010 269.568487 258.559446 185.271244 248.407567 65.212014
249.331705 333.691753 270.264721 259.814236 185.839969 248.631811 65.130082
250.345406 346.963789 270.852713 261.068960 186.407440 248.856194 65.048334
251.359345 359.871200 271.319265 262.323619 186.973654 249.080542 64.966824
252.373527 12.466062 271.650551 263.578217 187.538605 249.304841 64.885603
253.387954 24.805199 271.832568 264.832757 188.102284 249.529077 64.804721
254.402629 36.944451 271.851812 266.087243 188.664684 249.753235 64.724226
255.417558 48.935344 271.696221 267.341676 189.225789 249.977296 64.644164
256.432741 60.823764 271.356400 268.596058 189.785586 250.201240 64.564577
257.448181 72.650215 270.827110 269.850390 190.344054 250.425046 64.485507
258.463879 84.451207 270.108908 271.104670 190.901173 250.648689 64.406995
259.479835 96.261388 269.209750 272.358900 191.456918 250.872147 64.329080
260.496050 108.116006 268.146258 273.613078 192.011264 251.095395 64.251802
261.512524 120.053301 266.944286 274.867204 192.564184 251.318411 64.175200
262.529257 132.116406 265.638470 276.121279 193.115648 251.541170 64.099313
263.546250 144.354347 264.270565 277.375305 193.665627 251.763652 64.024185
264.563502 156.821711 262.886661 278.629284 194.214092 251.985835 63.949856
265.581015 169.576524 261.533675 279.883220 194.761011 252.207699 63.876372
266.598788 182.675878 260.255709 281.137118 195.306353 252.429226 63.803778
267.616820 196.168923 259.090940 282.390982 195.850084 252.650399 63.732122
268.635107 210.087229 258.069500 283.644815 196.392172 252.871198 63.661453
269.653637 224.433288 257.212555 284.898619 196.932577 253.091606 63.591816
270.672393 239.169397 256.532486 286.152385 197.471257 253.311597 63.523257
271.691345 254.210697 256.033878 287.406100 198.008165 253.531142 63.455814
272.710456 269.426963 255.714973 288.659740 198.543249 253.750205 63.389521
273.729680 284.656157 255.569265 289.913276 199.076458 253.968749 63.324407
274.748974 299.728289 255.587012 291.166680 199.607743 254.186736 63.260501
275.768301 314.492906 255.756525 292.419924 200.137065 254.404133 63.197835
276.787633 328.841202 256.065186 293.672991 200.664393 254.620916 63.136446
277.806951 342.716495 256.500199 294.925868 201.189704 254.837063 63.076371
278.826244 356.112483 257.049107 296.178548 201.712977 255.052556 63.017650
279.845506 9.063198 257.700127 297.431025 202.234191 255.267380 62.960319
280.864730 21.629788 258.442340 298.683292 202.753322 255.481516 62.904411
281.883913 33.887978 259.265780 299.935344 203.270344 255.694944 62.849959
282.903052 45.918055 260.161461 301.187175 203.785227 255.907642 62.796989
283.922142 57.797737 261.121347 302.438778 204.297938 256.119590 62.745528
284.941182 69.597554 262.138303 303.690146 204.808442 256.330761 62.695598
285.960168 81.378244 263.206026 304.941271 205.316699 256.541133 62.647220
286.979098 93.189716 264.318974 306.192146 205.822668 256.750679 62.600414
287.997970 105.071379 265.472289 307.442764 206.326303 256.959372 62.555198
289.016785 117.053641 266.661723 308.693119 206.827559 257.167188 62.511591
290.035544 129.160449 267.883574 309.943207 207.326386 257.374102 62.469610
291.054248 141.412552 269.134620 311.193025 207.822733 257.580088 62.429274
292.072901 153.831021 270.412063 312.442572 208.316549 257.785123 62.390604
293.091508 166.440359 271.713481 313.691848 208.807779 257.989186 62.353619
294.110074 179.270424 273.036777 314.940857 209.296366 258.192256 62.318343
295.128605 192.356395 274.380145 316.189600 209.782253 258.394312 62.284799
296.147103 205.736054 275.742029 317.438081 210.265378 258.595334 62.253010
297.165567 219.443893 277.121092 318.686300 210.745674 258.795301 62.222998
298.183991 233.501947 278.516190 319.934255 211.223071 258.994186 62.194783
299.202361 247.908180 279.926344 321.181936 211.697492 259.191962 62.168382
300.220652 262.624691 281.350718 322.429327 212.168853 259.388593 62.143806
301.238831 277.569835 282.788606 323.676403 212.637068 259.584040 62.121060
302.256859 292.619286 284.239416 324.923134 213.102048 259.778264 62.100150
303.274696 307.619387 285.702663 326.169490 213.563714 259.971227 62.081080
304.292306 322.411194 287.177961 327.415443 214.021989 260.162895 62.063857
305.309659 336.857906 288.665016 328.660969 214.476811 260.353241 62.048493
306.326735 350.866196 290.163613 329.906047 214.928120 260.542245 62.035002
307.343517 4.395394 291.673606 331.150661 215.375861 260.729886 62.023395
308.359991 17.454571 293.194911 332.394795 215.819976 260.916145 62.013683
309.376148 30.091913 294.727496 333.638432 216.260405 261.100999 62.005873
310.391977 42.381552 296.271375 334.881554 216.697084 261.284426 61.999968
311.407470 54.411383 297.826601 336.124144 217.129943 261.466400 61.995970
312.422620 66.273345 299.393267 337.366185 217.558910 261.646895 61.993877
313.437421 78.056237 300.971495 338.607660 217.983908 261.825884 61.993686
314.451866 89.840561 302.561437 339.848552 218.404857 262.003339 61.995393
315.465953 101.694843 304.163271 341.088845 218.821672 262.179232 61.998991
316.479679 113.673157 305.777196 342.328524 219.234267 262.353534 62.004476
317.493046 125.813859 307.403430 343.567576 219.642550 262.526217 62.011842
318.506056 138.139817 309.042207 344.805990 220.046428 262.697254 62.021083
319.518716 150.660394 310.693773 346.043759 220.445802 262.866621 62.032195
320.531033 163.375239 312.358382 347.280877 220.840571 263.034291 62.045177
321.543020 176.279415 314.036293 348.517344 221.230632 263.200242 62.060028
322.554689 189.368875 315.727760 349.753159 221.615874 263.364453 62.076749
323.566051 202.644908 317.433029 350.988322 221.996183 263.526899 62.095341
324.577115 216.116168 319.152328 352.222836 222.371438 263.687557 62.115804
325.587886 229.797243 320.885859 353.456697 222.741510 263.846401 62.138138
326.598364 243.703327 322.633785 354.689898 223.106262 264.003399 62.162338
327.608538 257.841416 324.396224 355.922430 223.465552 264.158517 62.188396
328.618392 272.199508 326.173231 357.154273 223.819229 264.311717 62.216300
329.627902 286.736619 327.964787 358.385404 224.167141 264.462957 62.246035
330.637040 301.377511 329.770789 359.615798 224.509136 264.612197 62.277588
331.645776 316.015951 331.591027 0.845428 224.845068 264.759400 62.310946
332.654083 330.527863 333.425161 2.074267 225.174796 264.904535 62.346098
333.661937 344.791581 335.272700 3.302290 225.498190 265.047573 62.383039
334.669319 358.708741 337.132976 4.529476 225.815124 265.188494 62.421764
335.676210 12.219100 339.005102 5.755800 226.125474 265.327274 62.462267
336.682596 25.305885 340.887933 6.981237 226.429114 265.463893 62.504539
337.688462 37.992523 342.780019 8.205763 226.725914 265.598327 62.548569
338.693797 50.334175 344.679556 9.429350 227.015741 265.730550 62.594344
339.698588 62.407605 346.584337 10.651972 227.298456 265.860535 62.641845
340.702826 74.301713 348.491700 11.873601 227.573916 265.988255 62.691057
341.706503 86.109616 350.398471 13.094211 227.841972 266.113681 62.741958
342.709613 97.922234 352.300914 14.313777 228.102474 266.236785 62.794531
343.712152 109.822935 354.194689 15.532274 228.355264 266.357540 62.848755
344.714120 121.882853 356.074813 16.749679 228.600184 266.475917 62.904611
345.715518 134.156765 357.935647 17.965973 228.837070 266.591890 62.962081
346.716352 146.679874 359.770895 19.181136 229.065755 266.705434 63.021148
347.716632 159.466203 1.573632 20.395155 229.286068 266.816525 63.081797
348.716373 172.509448 3.336365 21.608019 229.497834 266.925140 63.144014
349.715591 185.786798 5.051113 22.819723 229.700870 267.031260 63.207788
350.714307 199.265366 6.709528 24.030262 229.894992 267.134863 63.273111
351.712540 212.909890 8.303029 25.239634 230.080003 267.235929 63.339972
352.710306 226.689578 9.822957 26.447837 230.255704 267.334433 63.408360
353.707617 240.582096 11.260742 27.654863 230.421882 267.430349 63.478261
354.704478 254.573444 12.608066 28.860702 230.578323 267.523643 63.549658
355.700886 268.653740 13.857018 30.065339 230.724805 267.614282 63.622530
356.696833 282.810119 15.000237 31.268756 230.861109 267.702229 63.696855
357.692306 297.018902 16.031033 32.470930 230.987018 267.787447 63.772611
358.687289 311.239708 16.943498 33.671838 231.102322 267.869904 63.849776
359.681768 325.413982 17.732605 34.871455 231.206827 267.949570 63.928332
0.675725 339.469368 18.394288 36.069757 231.300348 268.026421 64.008265
1.669146 353.329334 18.925538 37.266719 231.382715 268.100438 64.089561
2.662019 6.925434 19.324498 38.462314 231.453771 268.171604 64.172208
3.654327 20.208584 19.590560 39.656512 231.513366 268.239905 64.256193
4.646058 33.156412 19.724488 40.849279 231.561359 268.305324 64.341498
5.637196 45.775559 19.728533 42.040579 231.597616 268.367844 64.428106
6.627729 58.099622 19.606555 43.230373 231.622005 268.427447 64.515995
7.617644 70.184383 19.364124 44.418621 231.634402 268.484114 64.605143
8.606930 82.101939 19.008593 45.605281 231.634690 268.537826 64.695524
9.595578 93.934792 18.549119 46.790315 231.622760 268.588566 64.787115
10.583584 105.770319 17.996620 47.973681 231.598508 268.636316 64.879893
11.570944 117.695546 17.363651 49.155340 231.561845 268.681060 64.973833
12.557657 129.791936 16.664195 50.335254 231.512689 268.722782 65.068914
13.543727 142.129950 15.913365 51.513387 231.450972 268.761471 65.165113
14.529161 154.763429 15.127039 52.689704 231.376635 268.797114 65.262412
15.513972 167.724318 14.321432 53.864175 231.289636 268.829704 65.360792
16.498176 181.018802 13.512649 55.036772 231.189941 268.859233 65.460240
17.481796 194.626235 12.716247 56.207472 231.077532 268.885698 65.560741
18.464858 208.501954 11.946823 57.376256 230.952403 268.909094 65.662285
19.447386 222.584045 11.217678 58.543104 230.814558 268.929416 65.764859
20.429404 236.802702 10.540558 59.707996 230.664016 268.946654 65.868446
21.410929 251.089711 9.925489 60.870911 230.500811 268.960795 65.973030
22.391972 265.385533 9.380711 62.031822 230.324999 268.971823 66.078586
23.372539 279.642488 8.912694 63.190699 230.136662 268.979720 66.185091
24.352631 293.824029 8.526224 64.347512 229.935917 268.984471 66.292520
25.332248 307.901367 8.224545 65.502226 229.722921 268.986062 66.400851
26.311385 321.849245 8.009532 66.654807 229.497872 268.984487 66.510064
27.290041 335.642596 7.881881 67.805219 229.261015 268.979744 66.620144
28.268210 349.255229 7.841299 68.953425 229.012639 268.971836 66.731074
29.245888 2.660897 7.886699 70.099382 228.753077 268.960773 66.842843
30.223068 15.836327 8.016361 71.243044 228.482704 268.946563 66.955436
31.199741 28.765233 8.228095 72.384358 228.201932 268.929219 67.068837
32.175896 41.442185 8.519369 73.523265 227.911210 268.908752 67.183028
33.151520 53.875460 8.887428 74.659701 227.611018 268.885175 67.297988
34.126601 66.088414 9.329384 75.793596 227.301868 268.858499 67.413695
35.101127 78.119393 9.842296 76.924880 226.984303 268.828738 67.530125
36.075089 90.020451 10.423233 78.053475 226.658892 268.795905 67.647255
37.048476 101.855228 11.069315 79.179307 226.326232 268.760017 67.765058
38.021284 113.696237 11.777756 80.302295 225.986942 268.721091 67.883513
38.993510 125.621627 12.545887 81.422362 225.641668 268.679149 68.002597
39.965153 137.711320 13.371175 82.539427 225.291074 268.634212 68.122289
40.936218 150.042296 14.251237 83.653411 224.935842 268.586308 68.242568
41.906711 162.682829 15.183849 84.764234 224.576671 268.535466 68.363417
42.876646 175.685694 16.166948 85.871816 224.214270 268.481716 68.484820
43.846041 189.080875 17.198635 86.976079 223.849357 268.425094 68.606764
44.814917 202.868945 18.277173 88.076949 223.482653 268.365638 68.729236
45.783302 217.016965 19.400982 89.174350 223.114880 268.303384 68.852227
46.751223 231.458841 20.568633 90.268209 222.746754 268.238368 68.975722
47.718706 246.101360 21.778839 91.358451 222.378989 268.170623 69.099705
48.685774 260.835412 23.030446 92.444997 222.012291 268.100176 69.224156
49.652444 275.550043 24.322430 93.527766 221.647368 268.027054 69.349051
50.618728 290.145869 25.653893 94.606676 221.284931 267.951283 69.474364
51.584639 304.544715 27.024056 95.681643 220.925694 267.872897 69.600074
52.550187 318.693871 28.432261 96.752579 220.570380 267.791932 69.726161
53.515380 332.565251 29.877957 97.819398 220.219714 267.708435 69.852609
54.480227 346.151028 31.360701 98.882004 219.874418 267.622458 69.979405
55.444734 359.457776 32.880142 99.940296 219.535205 267.534057 70.106537
56.408901 12.500843 34.436017 100.994166 219.202769 267.443293 70.233992
57.372729 25.300033 36.028135 102.043492 218.877788 267.350225 70.361756
58.336213 37.877032 37.656369 103.088146 218.560908 267.254919 70.489813
59.299346 50.254543 39.320639 104.127985 218.252748 267.157436 70.618142
60.262119 62.456771 41.020897 105.162860 217.953891 267.057841 70.746725
61.224521 74.510774 42.757110 106.192609 217.664884 266.956198 70.875538
62.186542 86.448185 44.529235 107.217063 217.386239 266.852573 71.004559
63.148172 98.306854 46.337197 108.236045 217.118426 266.747034 71.133764
64.109403 110.132080 48.180855 109.249369 216.861878 266.639650 71.263131
65.070230 121.977172 50.059972 110.256844 216.616989 266.530494 71.392638
66.030650 133.903188 51.974173 111.258272 216.384115 266.419639 71.522264
66.990662 145.977647 53.922905 112.253447 216.163574 266.307162 71.651990
67.950269 158.272021 55.905390 113.242157 215.955644 266.193142 71.781800
68.909479 170.857707 57.920575 114.224184 215.760569 266.077661 71.911678
69.868302 183.800184 59.967092 115.199303 215.578556 265.960802 72.041609
70.826754 197.151196 62.043209 116.167282 215.409773 265.842650 72.171579
71.784854 210.939281 64.146795 117.127884 215.254357 265.723293 72.301562
72.742626 225.159835 66.275295 118.080867 215.112406 265.602814 72.431539
73.700096 239.767119 68.425721 119.025979 214.983987 265.481297 72.561540
74.657287 254.671598 70.594659 119.962966 214.869137 265.358816 72.691550
75.614224 269.745830 72.778304 120.891564 214.767865 265.235444 72.821531
76.570927 284.839880 74.972514 121.811503 214.680166 265.111251 72.951454
77.527417 299.803348 77.172910 122.722512 214.606026 264.986308 73.081294
78.483714 314.507679 79.374973 123.624310 214.545428 264.860691 73.211030
79.439840 328.862066 81.574047 124.516612 214.498354 264.734485 73.340647
80.395814 342.819277 83.765652 125.399119 214.464780 264.607779 73.470132
81.351654 356.372140 85.945435 126.271515 214.444680 264.480668 73.599476
82.307371 9.544211 88.109307 127.133464 214.438013 264.353247 73.728667
83.262974 22.378629 90.253508 127.984607 214.444724 264.225614 73.857691
84.218467 34.928023 92.374668 128.824564 214.464747 264.097862 73.986533
85.173847 47.246849 94.469827 129.652927 214.497995 263.970087 74.115176
86.129113 59.386469 96.536446 130.469265 214.544372 263.842382 74.243601
87.084257 71.392726 98.572394 131.273123 214.603762 263.714837 74.371784
88.039270 83.305565 100.575923 132.064019 214.676039 263.587545 74.499706
88.994145 95.160212 102.545630 132.841448 214.761064 263.460595 74.627342
89.948873 106.989400 104.480419 133.604879 214.858685 263.334077 74.754670
90.903447 118.826154 106.379453 134.353756 214.968744 263.208081 74.881669
91.857861 130.706630 108.242107 135.087497 215.091070 263.082697 75.008317
92.812111 142.672534 110.067929 135.805497 215.225488 262.958014 75.134596
93.766197 154.772687 111.856596 136.507123 215.371814 262.834123 75.260488
94.720119 167.063320 113.607881 137.191717 215.529859 262.711113 75.385977
95.673884 179.606688 115.321618 137.858595 215.699431 262.589075 75.511049
96.627499 192.467548 116.997673 138.507046 215.880330 262.468098 75.635691
97.580976 205.707015 118.635921 139.136332 216.072354 262.348269 75.759891
98.534329 219.373435 120.236223 139.745691 216.275294 262.229674 75.883638
99.487576 233.490483 121.798410 140.334336 216.488936 262.112394 76.006920
100.440735 248.043977 123.322264 140.901456 216.713065 261.996503 76.129721
101.393826 262.970875 124.807504 141.446222 216.947458 261.882069 76.252021
102.346869 278.155787 126.253780 141.967788 217.191896 261.769154 76.373798
103.299886 293.440051 127.660659 142.465296 217.446166 261.657817 76.495028
104.252901 308.644430 129.027623 142.937883 217.710068 261.548117 76.615686
105.205942 323.599665 130.354061 143.384676 217.983421 261.440119 76.735755
106.159040 338.174308 131.639258 143.804791 218.266060 261.333891 76.855222
107.112222 352.290663 132.882386 144.197332 218.557836 261.229508 76.974076
108.065513 5.926142 134.082493 144.561381 218.858604 261.127044 77.092307
109.018931 19.103724 135.238492 144.896001 219.168226 261.026573 77.209903
109.972488 31.877600 136.349157 145.200239 219.486562 260.928163 77.326848
110.926190 44.318992 137.413120 145.473130 219.813472 260.831880 77.443125
111.880039 56.504689 138.428861 145.713706 220.148816 260.737789 77.558716
112.834034 68.508951 139.394709 145.921000 220.492450 260.645950 77.673598
113.788171 80.398469 140.308842 146.094062 220.844231 260.556418 77.787750
114.742443 92.229804 141.169285 146.231965 221.204015 260.469249 77.901148
115.696845 104.048811 141.973909 146.333816 221.571657 260.384496 78.013770
116.651367 115.891703 142.720443 146.398778 221.947014 260.302209 78.125593
117.606005 127.787444 143.406479 146.426074 222.329942 260.222438 78.236596
118.560751 139.761120 144.029485 146.415011 222.720299 260.145230 78.346759
119.515602 151.837807 144.586829 146.364998 223.117941 260.070634 78.456063
120.470554 164.046329 145.075800 146.275564 223.522728 259.998694 78.564492
121.425608 176.422205 145.493652 146.146379 223.934519 259.929455 78.672031
122.380765 189.009087 145.837647 145.977279 224.353175 259.862961 78.778666
123.336030 201.858016 146.105115 145.768288 224.778556 259.799251 78.884385
124.291409 215.023832 146.293533 145.519644 225.210523 259.738363 78.989175
125.246909 228.558170 146.400612 145.231818 225.648934 259.680332 79.093023
126.202540 242.498777 146.424415 144.905547 226.093646 259.625184 79.195916
127.158312 256.855792 146.363477 144.541848 226.544514 259.572943 79.297834
128.114237 271.597396 146.216963 144.142046 227.001392 259.523622 79.398758
129.070329 286.639688 145.984823 143.707788 227.464137 259.477233 79.498663
130.026607 301.847130 145.667978 143.241053 227.932614 259.433784 79.597525
130.983095 317.048001 145.268494 142.744156 228.406698 259.393285 79.695324
131.939825 332.062946 144.789755 142.219732 228.886283 259.355752 79.792045
132.896832 346.737324 144.236611 141.670720 229.371278 259.321207 79.887674
133.854149 0.965544 143.615497 141.100324 229.861603 259.289671 79.982203
134.811805 14.700448 142.934499 140.511981 230.357184 259.261170 80.075622
135.769823 27.948593 142.203359 139.909323 230.857950 259.235722 80.167917
136.728217 40.757253 141.433415 139.296135 231.363830 259.213344 80.259071
137.686995 53.199306 140.637447 138.676312 231.874752 259.194051 80.349065
138.646162 65.359872 139.829453 138.053821 232.390643 259.177852 80.437879
139.605717 77.326104 139.024333 137.432649 232.911427 259.164755 80.525491
140.565659 89.180081 138.237525 136.816755 233.437030 259.154766 80.611877
141.525984 100.994192 137.484599 136.210024 233.967378 259.147889 80.697017
142.486686 112.828459 136.780840 135.616222 234.502396 259.144126 80.780886
143.447758 124.729494 136.140859 135.038952 235.042008 259.143480 80.863465
144.409194 136.730997 135.578242 134.481617 235.586141 259.145951 80.944733
145.370989 148.855798 135.105269 133.947388 236.134722 259.151541 81.024672
146.333136 161.119282 134.732713 133.439182 236.687678 259.160249 81.103266
147.295630 173.533800 134.469710 132.959640 237.244935 259.172075 81.180500
148.258469 186.113316 134.323711 132.511117 237.806421 259.187020 81.256360
149.221650 198.877305 134.300487 132.095679 238.372061 259.205081 81.330836
150.185171 211.852852 134.404189 131.715102 238.941781 259.226253 81.403917
151.149031 225.074018 134.637430 131.370876 239.515503 259.250531 81.475589
152.113231 238.577765 135.001389 131.064216 240.093144 259.277902 81.545841
153.077770 252.396151 135.495917 130.796076 240.674623 259.308352 81.614657
154.042649 266.545198 136.119639 130.567165 241.259851 259.341860 81.682019
155.007870 281.012090 136.870045 130.377963 241.848740 259.378403 81.747907
155.973441 295.744152 137.743580 130.228742 242.441204 259.417954 81.812300
156.939376 310.644536 138.735718 130.119583 243.037163 259.460488 81.875180
157.905695 325.579168 139.841036 130.050394 243.636546 259.505983 81.936529
158.872428 340.395787 141.053302 130.020923 244.239294 259.554425 81.996337
159.839610 354.950087 142.365553 130.030771 244.845361 259.605801 82.054597
160.807274 9.130004 143.770212 130.079401 245.454708 259.660104 82.111301
161.775449 22.870393 145.259203 130.166158 246.067300 259.717325 82.166442
162.744161 36.155599 146.824103 130.290280 246.683103 259.777450 82.220007
163.713423 49.012632 148.456301 130.450919 247.302084 259.840467 82.271982
164.683247 61.499751 150.147168 130.647162 247.924206 259.906358 82.322349
165.653637 73.694538 151.888223 130.878042 248.549433 259.975104 82.371091
166.624595 85.683634 153.671284 131.142563 249.177725 260.046684 82.418189
167.596119 97.554751 155.488606 131.439703 249.809046 260.121078 82.463624
168.568208 109.390719 157.332976 131.768430 250.443356 260.198265 82.507379
169.540856 121.265082 159.197796 132.127710 251.080616 260.278223 82.549437
170.514058 133.238899 161.077120 132.516514 251.720789 260.360930 82.589783
171.487808 145.358689 162.965671 132.933822 252.363836 260.446367 82.628402
172.462100 157.655708 164.858836 133.378632 253.009719 260.534513 82.665284
173.436926 170.146837 166.752634 133.849963 253.658401 260.625347 82.700419
174.412279 182.837236 168.643677 134.346859 254.309842 260.718853 82.733799
175.388153 195.724504 170.529121 134.868392 254.964005 260.815009 82.765420
176.364538 208.803583 172.406612 135.413665 255.620845 260.913796 82.795277
177.341427 222.071220 174.274227 135.981812 256.280320 261.015191 82.823365
178.318810 235.528641 176.130424 136.572003 256.942378 261.119169 82.849679
179.296675 249.181404 177.973987 137.183437 257.606965 261.225700 82.874212
180.275012 263.035910 179.803986 137.815350 258.274024 261.334752 82.896953
181.253812 277.092888 181.619729 138.467010 258.943492 261.446289 82.917893
182.233070 291.339109 183.420708 139.137720 259.615310 261.560274 82.937019
183.212784 305.739546 185.206600 139.826815 260.289417 261.676670 82.954322
184.192962 320.232931 186.977236 140.533665 260.965759 261.795445 82.969795
185.173620 334.733426 188.732561 141.257668 261.644292 261.916571 82.983435
186.154781 349.139506 190.472619 141.998251 262.324978 262.040023 82.995242
187.136473 3.348383 192.197532 142.754859 263.007787 262.165783 83.005220
188.118725 17.271821 193.907478 143.526956 263.692695 262.293831 83.013371
189.101563 30.848730 195.602683 144.314015 264.379681 262.424149 83.019698
190.085008 44.051588 197.283399 145.115522 265.068722 262.556714 83.024197
191.069075 56.886487 198.949899 145.930971 265.759797 262.691504 83.026866
192.053772 69.388552 200.602469 146.759869 266.452883 262.828491 83.027697
193.039107 81.615088 202.241398 147.601734 267.147957 262.967650 83.026685
194.025080 93.638327 203.866977 148.456104 267.844994 263.108952 83.023824
195.011690 105.538804 205.479495 149.322530 268.543971 263.252372 83.019109
195.998938 117.399659 207.079229 150.200580 269.244865 263.397882 83.012536
196.986818 129.301722 208.666446 151.089839 269.947652 263.545457 83.004105
197.975326 141.319139 210.241394 151.989910 270.652309 263.695071 82.993816
198.964457 153.515353 211.804304 152.900408 271.358814 263.846700 82.981672
199.954205 165.939501 213.355379 153.820967 272.067145 264.000321 82.967678
200.944561 178.623578 214.894797 154.751235 272.777280 264.155911 82.951842
201.935516 191.580912 216.422702 155.690874 273.489198 264.313449 82.934175
202.927060 204.806536 217.939202 156.639563 274.202873 264.472914 82.914689
203.919178 218.279698 219.444360 157.596994 274.918279 264.634281 82.893397
204.911854 231.968221 220.938195 158.562872 275.635383 264.797526 82.870313
205.905069 245.833730 222.420667 159.536917 276.354148 264.962618 82.845447
206.898799 259.836454 223.891679 160.518862 277.074528 265.129524 82.818809
207.893022 273.938364 225.351071 161.508455 277.796475 265.298207 82.790406
208.887719 288.104031 226.798611 162.505458 278.519940 265.468630 82.760247
209.882875 302.299351 228.233996 163.509650 279.244872 265.640755 82.728341
210.878482 316.489037 229.656840 164.520827 279.971225 265.814551 82.694701
211.874542 330.634168 231.066666 165.538797 280.698961 265.989986 82.659343
212.871063 344.691094 232.462896 166.563384 281.428043 266.167038 82.622290
213.868060 358.612517 233.844834 167.594422 282.158444 266.345684 82.583562
214.865552 12.350831 235.211650 168.631750 282.890141 266.525905 82.543186
215.863558 25.863053 236.562360 169.675209 283.623112 266.707682 82.501184
216.862097 39.116138 237.895803 170.724641 284.357338 266.890994 82.457578
217.861183 52.091478 239.210617 171.779889 285.092799 267.075819 82.412387
218.860828 64.787745 240.505209 172.840791 285.829475 267.262132 82.365628
219.861037 77.221797 241.777731 173.907185 286.567346 267.449908 82.317319
220.861817 89.427865 243.026039 174.978912 287.306393 267.639118 82.267476
221.863167 101.455469 244.247659 176.055812 288.046597 267.829739 82.216117
222.865089 113.366572 245.439741 177.137731 288.787939 268.021743 82.163262
223.867580 125.232321 246.599008 178.224517 289.530403 268.215106 82.108933
224.870638 137.129524 247.721704 179.316023 290.273971 268.409805 82.053154
225.874260 149.136840 248.803530 180.412104 291.018628 268.605816 81.995952
226.878441 161.330511 249.839579 181.512620 291.764359 268.803117 81.937356
227.883175 173.779475 250.824265 182.617436 292.511150 269.001688 81.877398
228.888456 186.539808 251.751252 183.726419 293.258987 269.201509 81.816111
229.894273 199.648780 252.613382 184.839440 294.007856 269.402560 81.753534
230.900614 213.119260 253.402610 185.956372 294.757741 269.604821 81.689703
231.907462 226.935693 254.109961 187.077090 295.508624 269.808271 81.624659
232.914792 241.053156 254.725508 188.201472 296.260478 270.012883 81.558437
233.922577 255.400725 255.238407 189.329396 297.013271 270.218629 81.491075
234.930783 269.889400 255.636998 190.460747 297.766965 270.425473 81.422604
235.939375 284.423349 255.909021 191.595412 298.521516 270.633380 81.353056
236.948325 298.911918 256.041967 192.733292 299.276878 270.842312 81.282466
237.957608 313.279429 256.023621 193.874294 300.033010 271.052239 81.210869
238.967211 327.470656 255.842827 195.018342 300.789874 271.263131 81.138306
239.977127 341.451435 255.490510 196.165364 301.547438 271.474966 81.064821
240.987359 355.205448 254.960955 197.315301 302.305675 271.687723 80.990462
241.997911 8.729003 254.253283 198.468094 303.064561 271.901385 80.915276
243.008794 22.025663 253.372997 199.623687 303.824075 272.115934 80.839310
244.020016 35.102084 252.333364 200.782024 304.584196 272.331351 80.762609
245.031586 47.965722 251.156320 201.943046 305.344903 272.547616 80.685216
246.043511 60.624512 249.872560 203.106692 306.106178 272.764705 80.607171
247.055795 73.088151 248.520531 204.272898 306.867999 272.982596 80.528513
248.068443 85.370377 247.144276 205.441599 307.630349 273.201264 80.449282
249.081456 97.491550 245.790316 206.612728 308.393209 273.420685 80.369515
250.094835 109.480925 244.504065 207.786218 309.156561 273.640834 80.289253
251.108579 121.378191 243.326404 208.962003 309.920392 273.861687 80.208536
252.122689 133.234049 242.291007 210.140016 310.684687 274.083224 80.127409
253.137163 145.109757 241.422774 211.320192 311.449434 274.305422 80.045915
254.152000 157.075633 240.737447 212.502468 312.214623 274.528261 79.964102
255.167196 169.208410 240.242219 213.686781 312.980242 274.751722 79.882019
256.182747 181.587256 239.937019 214.873068 313.746284 274.975787 79.799716
257.198650 194.288099 239.816109 216.061268 314.512740 275.200438 79.717246
258.214896 207.375930 239.869708 217.251319 315.279602 275.425658 79.634661
259.231473 220.895083 240.085462 218.443159 316.046859 275.651426 79.552015
260.248363 234.858286 240.449654 219.636723 316.814499 275.877723 79.469362
261.265542 249.236718 240.948125 220.831941 317.582503 276.104522 79.386752
262.282976 263.954740 241.566946 222.028744 318.350842 276.331794 79.304231
263.300625 278.893465 242.292851 223.227058 319.119486 276.559503 79.221843
264.318447 293.905314 243.113515 224.426816 319.888394 276.787615 79.139631
265.336405 308.837210 244.017690 225.627957 320.657530 277.016094 79.057638
266.354468 323.555411 244.995252 226.830432 321.426857 277.244912 78.975914
267.372616 337.963878 246.037186 228.034201 322.196347 277.474046 78.894508
268.390836 352.011393 247.135528 229.239235 322.965974 277.703475 78.813475
269.409123 5.687954 248.283286 230.445511 323.735716 277.933184 78.732870
270.427474 19.014475 249.474349 231.653006 324.505553 278.163156 78.652744
271.445891 32.030456 250.703395 232.861698 325.275465 278.393373 78.573146
272.464372 44.782917 251.965807 234.071564 326.045432 278.623816 78.494124
273.482919 57.318199 253.257588 235.282581 326.815435 278.854462 78.415718
274.501531 69.677018 254.575286 236.494722 327.585455 279.085292 78.337972
275.520209 81.892542 255.915927 237.707959 328.355473 279.316280 78.260923
276.538951 93.990975 257.276956 238.922266 329.125472 279.547405 78.184610
277.557759 105.994023 258.656183 240.137613 329.895436 279.778647 78.109070
278.576633 117.922510 260.051739 241.353973 330.665352 280.009990 78.034342
279.595573 129.800413 261.462030 242.571317 331.435208 280.241466 77.960463
280.614581 141.658602 262.885706 243.789617 332.204994 280.471982 77.887475
281.633657 153.537720 264.321630 245.008848 332.974702 280.704054 77.815417
282.652804 165.489817 265.768847 246.228981 333.744326 280.935568 77.744331
283.672022 177.578469 267.226565 247.449992 334.513861 281.167036 77.674260
284.691311 189.877117 268.694130 248.671854 335.283305 281.398465 77.605248
285.710670 202.465286 270.171012 249.894540 336.052652 281.629845 77.537336
286.730094 215.422098 271.656787 251.118022 336.821900 281.861158 77.470568
287.749576 228.816470 273.151120 252.342269 337.591044 282.092387 77.404985
288.769101 242.693779 274.653760 253.567247 338.360076 282.323508 77.340628
289.788648 257.060100 276.164518 254.792917 339.128983 282.554497 77.277532
290.808186 271.867596 277.683265 256.019232 339.897744 282.785321 77.215728
291.827677 287.007399 279.209923 257.246146 340.666336 283.015945 77.155246
292.847078 302.316931 280.744464 258.473610 341.434727 283.246334 77.096111
293.866349 317.604215 282.286905 259.701584 342.202889 283.476455 77.038352
294.885456 332.683060 283.837312 260.930035 342.970796 283.706281 76.982003
295.904375 347.406176 285.395790 262.158943 343.738426 283.935790 76.927098
296.923088 1.684458 286.962483 263.388294 344.505761 284.164966 76.873673
297.941584 15.488862 288.537563 264.618081 345.272784 284.393792 76.821765
298.959855 28.839378 290.121223 265.848294 346.039478 284.622250 76.771402
299.977893 41.788588 291.713678 267.078928 346.805825 284.850320 76.722612
300.995692 54.405668 293.315154 268.309972 347.571809 285.077982 76.675416
302.013246 66.763759 294.925889 269.541419 348.337410 285.305211 76.629835
303.030553 78.931344 296.546131 270.773257 349.102614 285.531984 76.585886
304.047608 90.967240 298.176130 272.005478 349.867404 285.758276 76.543586
305.064410 102.918550 299.816139 273.238071 350.631766 285.984064 76.502948
306.080959 114.821023 301.466408 274.471028 351.395690 286.209324 76.463989
307.097257 126.701336 303.127182 275.704340 352.159164 286.434033 76.426724
308.113306 138.580797 304.798692 276.937999 352.922181 286.658169 76.391168
309.129110 150.479882 306.481151 278.171999 353.684737 286.881713 76.357337
310.144676 162.422901 308.174749 279.406334 354.446829 287.104643 76.325248
311.160009 174.442078 309.879643 280.640998 355.208456 287.326942 76.294920
312.175115 186.580407 311.595947 281.875986 355.969618 287.548592 76.266369
313.190001 198.892718 313.323719 283.111291 356.730317 287.769573 76.239614
314.204670 211.444499 315.062947 284.346906 357.490554 287.989868 76.214673
315.219123 224.307902 316.813535 285.582821 358.250331 288.209455 76.191560
316.233359 237.554305 318.575289 286.819023 359.009646 288.428312 76.170291
317.247370 251.242851 320.347891 288.055495 359.768497 288.646415 76.150877
318.261140 265.405145 322.130871 289.292215 0.526875 288.863732 76.133327
319.274646 280.028124 323.923584 290.529154 1.284769 289.080232 76.117644
320.287859 295.040166 325.725172 291.766280 2.042161 289.295877 76.103830
321.300744 310.307967 327.534535 293.003560 2.799031 289.510631 76.091887
322.313267 325.650611 329.350290 294.240965 3.555362 289.724463 76.081819
323.325398 340.870289 331.170730 295.478473 4.311138 289.937345 76.073634
324.337112 355.789637 332.993766 296.716069 5.066346 290.149258 76.067343
325.348391 10.281413 334.816877 297.953746 5.820974 290.360181 76.062956
326.359217 24.281234 336.637040 299.191497 6.575011 290.570098 76.060482
327.369579 37.783595 338.450673 300.429317 7.328443 290.778986 76.059924
328.379462 50.827825 340.253566 301.667201 8.081255 290.986824 76.061280
329.388858 63.481314 342.040829 302.905143 8.833431 291.193586 76.064546
330.397757 75.824669 343.806842 304.143139 9.584958 291.399246 76.069716
331.406155 87.940539 345.545217 305.381183 10.335821 291.603778 76.076782
332.414046 99.906091 347.248784 306.619272 11.086009 291.807155 76.085736
333.421432 111.788478 348.909601 307.857404 11.835513 292.009354 76.096570
334.428311 123.642671 350.518996 309.095575 12.584324 292.210347 76.109277
335.434688 135.511217 352.067643 310.333787 13.332438 292.410113 76.123849
336.440570 147.425667 353.545685 311.572040 14.079851 292.608627 76.140280
337.445964 159.409435 354.942882 312.810337 14.826563 292.805870 76.158565
338.450881 171.481725 356.248807 314.048683 15.572576 293.001819 76.178700
339.455334 183.661955 357.453066 315.287080 16.317895 293.196454 76.200681
340.459335 195.973958 358.545538 316.525534 17.062523 293.389756 76.224507
341.462896 208.449139 359.516631 317.764048 17.806469 293.581704 76.250173
342.466029 221.127804 0.357543 319.002625 18.549737 293.772276 76.277675
343.468742 234.057969 1.060523 320.241262 19.292332 293.961448 76.307010
344.471038 247.291048 1.619140 321.479955 20.034258 294.149192 76.338168
345.472917 260.874015 2.028533 322.718696 20.775513 294.335478 76.371141
346.474372 274.838125 2.285674 323.957470 21.516095 294.520273 76.405915
347.475391 289.185396 2.389612 325.196260 22.255997 294.703540 76.442476
348.475955 303.875904 2.341712 326.435044 22.995211 294.885242 76.480808
349.476043 318.820883 2.145857 327.673801 23.733727 295.065343 76.520897
350.475634 333.886952 1.808608 328.912511 24.471537 295.243810 76.562732
351.474705 348.913653 1.339288 330.151160 25.208636 295.420618 76.606306
352.473240 3.740366 0.749959 331.389735 25.945019 295.595742 76.651613
353.471219 18.233540 0.055279 332.628229 26.680681 295.769163 76.698648
354.468627 32.305155 359.272208 333.866634 27.415615 295.940858 76.747401
355.465446 45.918433 358.419568 335.104941 28.149809 296.110802 76.797859
356.461661 59.082697 357.517480 336.343141 28.883252 296.278969 76.850004
357.457260 71.842275 356.586698 337.581227 29.615930 296.445329 76.903817
358.452232 84.264076 355.647899 338.819192 30.347832 296.609855 76.959276
359.446570 96.426583 354.720992 340.057030 31.078946 296.772518 77.016360
0.440272 108.411276 353.824489 341.294739 31.809265 296.933289 77.075048
1.433337 120.296450 352.975005 342.532317 32.538783 297.092142 77.135322
2.425769 132.152988 352.186900 343.769764 33.267496 297.249052 77.197162
3.417572 144.041695 351.472089 345.007084 33.995402 297.403992 77.260551
4.408757 156.011937 350.839989 346.244280 34.722503 297.556941 77.325472
5.399336 168.101511 350.297613 347.481359 35.448802 297.707874 77.391911
6.389323 180.337722 349.849740 348.718329 36.174304 297.856771 77.459855
7.378736 192.739566 349.499174 349.955199 36.899018 298.003610 77.529290
8.367593 205.320720 349.247017 351.191979 37.622952 298.148369 77.600204
9.355914 218.092777 349.092963 352.428677 38.346116 298.291026 77.672585
10.343716 231.067982 349.035577 353.665301 39.068518 298.431555 77.746420
11.331014 244.260617 349.072555 354.901856 39.790166 298.569928 77.821692
12.317818 257.686334 349.200950 356.138340 40.511065 298.706116 77.898384
13.304135 271.359001 349.417371 357.374751 41.231217 298.840082 77.976477
14.289967 285.285121 349.718146 358.611081 41.950622 298.971791 78.055949
15.275311 299.456626 350.099450 359.847321 42.669279 299.101205 78.136778
16.260163 313.843667 350.557419 1.083460 43.387187 299.228288 78.218943
17.244513 328.389865 351.088225 2.319487 44.104345 299.353006 78.302427
18.228355 343.012555 351.688143 3.555394 44.820753 299.475329 78.387214
19.211679 357.609557 352.353593 4.791172 45.536414 299.595231 78.473292
20.194475 12.071731 353.081169 6.026817 46.251329 299.712691 78.560650
21.176730 26.298189 353.867661 7.262321 46.965499 299.827686 78.649276
22.158430 40.209929 354.710059 8.497675 47.678918 299.940192 78.739154
23.139557 53.758564 355.605566 9.732871 48.391580 300.050185 78.830263
24.120097 66.928979 356.551588 10.967896 49.103473 300.157636 78.922580
25.100034 79.736856 357.545741 12.202741 49.814587 300.262518 79.016081
26.079357 92.223026 358.585838 13.437397 50.524913 300.364804 79.110739
27.058059 104.446610 359.669885 14.671859 51.234441 300.464466 79.206531
28.036137 116.478315 0.796071 15.906124 51.943167 300.561479 79.303431
29.013591 128.394538 1.962760 17.140191 52.651088 300.655820 79.401420
29.990425 140.272444 3.168481 18.374062 53.358202 300.747467 79.500475
30.966646 152.185885 4.411917 19.607741 54.064511 300.836399 79.600579
31.942266 164.201972 5.691901 20.841235 54.770018 300.922597 79.701712
32.917297 176.378172 7.007403 22.074551 55.474729 301.006043 79.803858
33.891757 188.759923 8.357523 23.307701 56.178653 301.086720 79.907004
34.865667 201.378912 9.741485 24.540698 56.881798 301.164611 80.011133
35.839048 214.252244 11.158627 25.773554 57.584176 301.239699 80.116233
36.811924 227.382690 12.608392 27.006282 58.285799 301.311966 80.222288
37.784316 240.760103 14.090320 28.238894 58.986675 301.381391 80.329283
38.756245 254.363799 15.604042 29.471398 59.686813 301.447950 80.437199
39.727727 268.165468 17.149269 30.703800 60.386220 301.511614 80.546013
40.698776 282.131988 18.725788 31.936101 61.084898 301.572356 80.655705
41.669402 296.227515 20.333454 33.168302 61.782851 301.630144 80.766251
42.639611 310.414441 21.972184 34.400402 62.480084 301.684949 80.877630
43.609412 324.653218 23.641950 35.632401 63.176599 301.736747 80.989823
44.578808 338.901465 25.342767 36.864299 63.872403 301.785516 81.102813
45.547804 353.113122 27.074685 38.096099 64.567504 301.831239 81.216587
46.516400 7.238519 28.837769 39.327801 65.261909 301.873903 81.331134
47.484593 21.225975 30.632087 40.559406 65.955623 301.913496 81.446441
48.452378 35.025088 32.457686 41.790910 66.648649 301.950007 81.562493
49.419743 48.591297 34.314572 43.022306 67.340982 301.983424 81.679273
50.386674 61.890830 36.202678 44.253587 68.032620 302.013734 81.796758
51.353156 74.904995 38.121844 45.484741 68.723551 302.040924 81.914924
52.319176 87.632978 40.071776 46.715759 69.413769 302.064980 82.033747
53.284721 100.092728 42.052013 47.946632 70.103265 302.085893 82.153201
54.249784 112.320027 44.061884 49.177354 70.792033 302.103652 82.273263
55.214361 124.366161 46.100465 50.407923 71.480070 302.118251 82.393910
56.178452 136.294728 48.166532 51.638337 72.167373 302.129687 82.515121
57.142061 148.178015 50.258522 52.868599 72.853943 302.137959 82.636878
58.105195 160.093191 52.374486 54.098714 73.539785 302.143066 82.759163
59.067863 172.118304 54.512069 55.328687 74.224902 302.145013 82.881960
60.030080 184.327975 56.668483 56.558529 74.909302 302.143803 83.005253
60.991861 196.788604 58.840516 57.788248 75.592993 302.139443 83.129029
61.953227 209.553039 61.024538 59.017858 76.275985 302.131941 83.253274
62.914199 222.654956 63.216654 60.247372 76.958291 302.121304 83.377975
63.874801 236.103694 65.412423 61.476803 77.639919 302.107538 83.503117
64.835056 249.880770 67.607434 62.706162 78.320881 302.090647 83.628684
65.794987 263.939641 69.797069 63.935460 79.001184 302.070632 83.754655
66.754615 278.209937 71.976712 65.164704 79.680834 302.047492 83.881009
67.713958 292.606224 74.141855 66.393899 80.359835 302.021225 84.007724
68.673035 307.039669 76.288202 67.623050 81.038194 301.991830 84.134777
69.631863 321.429616 78.411755 68.852161 81.715918 301.959313 84.262150
70.590459 335.711947 80.508879 70.081233 82.393017 301.923684 84.389827
71.548838 349.842425 82.576345 71.310248 83.069504 301.884958 84.517796
72.507013 3.795098 84.611346 72.539608 83.745388 301.843156 84.646047
73.464992 17.557407 86.611489 73.768728 84.420680 301.798302 84.774567
74.422780 31.124186 88.574780 74.997730 85.095386 301.750422 84.903344
75.380372 44.492546 90.499584 76.226777 85.769509 301.699541 85.032362
76.337762 57.658904 92.384585 77.455832 86.443047 301.645686 85.161600
77.294940 70.618594 94.228740 78.684879 87.115994 301.588884 85.291038
78.251892 83.367791 96.031230 79.913905 87.788346 301.529164 85.420651
79.208606 95.906893 97.791417 81.142897 88.460094 301.466557 85.550416
80.165073 108.244323 99.508795 82.371845 89.131232 301.401096 85.680309
81.121283 120.399749 101.182954 83.600741 89.801755 301.332818 85.810308
82.077233 132.406089 102.813543 84.829580 90.471662 301.261764 85.940393
83.032921 144.310077 104.400237 86.058358 91.140951 301.187978 86.070547
83.988350 156.171459 105.942708 87.287075 91.809625 301.111507 86.200751
84.943525 168.061050 107.440602 88.515731 92.477687 301.032402 86.330991
85.898454 180.057776 108.893518 89.744329 93.145143 300.950714 86.461232
86.853148 192.244668 110.300990 90.972873 93.811999 300.866499 86.591410
87.807620 204.703520 111.662472 92.201369 94.478264 300.779814 86.721624
88.761886 217.507869 112.977328 93.429823 95.143947 300.690716 86.851854
89.715965 230.714074 114.244821 94.658244 95.809058 300.599264 86.982050
90.669876 244.350954 115.464102 95.886638 96.473605 300.505513 87.112193
91.623641 258.409673 116.634209 97.115011 97.137597 300.409520 87.242265
92.577281 272.837053 117.754056 98.343370 97.801040 300.311335 87.372249
93.530817 287.536365 118.822439 99.571717 98.463938 300.211008 87.502120
94.484272 302.378351 119.838029 100.800060 99.126299 300.108590 87.631858
95.437671 317.221376 120.799377 102.028404 99.788130 300.004135 87.761443
96.391040 331.934970 121.704916 103.256762 100.449443 299.897706 87.890858
97.344406 346.418949 122.552963 104.485146 101.110253 299.789369 88.020092
98.297792 0.612654 123.341726 105.713569 101.770574 299.679197 88.149135
99.251217 14.493616 124.069306 106.942042 102.430420 299.567268 88.277976
100.204696 28.068922 124.733716 108.170571 103.089801 299.453661 88.406604
101.158233 41.363711 125.332901 109.399157 103.748723 299.338455 88.535002
102.111830 54.410384 125.864764 110.627797 104.407188 299.221729 88.663153
103.065481 67.240535 126.327200 111.856483 105.065192 299.103563 88.791036
104.019180 79.880337 126.718146 113.085205 105.722733 298.984039 88.918628
104.972916 92.349297 127.035634 114.313949 106.379804 298.863237 89.045904
105.926679 104.661791 127.277857 115.542704 107.036397 298.741243 89.172843
106.880461 116.830514 127.443245 116.771457 107.692508 298.618142 89.299421
107.834253 128.870836 127.530558 118.000196 108.348127 298.494023 89.425617
108.788051 140.805077 127.538985 119.228913 109.003251 298.368979 89.551412
109.741853 152.665920 127.468253 120.457599 109.657882 298.243101 89.676788
110.695659 164.498523 127.318751 121.686247 110.312033 298.116486 89.801729
111.649471 176.361139 127.091650 122.914853 110.965713 297.989230 89.926218
112.603294 188.324234 126.789031 124.143413 111.618925 297.861430 90.050243
113.557135 200.468032 126.413999 125.371923 112.271672 297.733183 90.173788
114.511003 212.878239 125.970788 126.600381 112.923957 297.604589 90.296841
115.464907 225.639437 125.464839 127.828785 113.575786 297.475741 90.419388
116.418860 238.825563 124.902842 129.057133 114.227167 297.346736 90.541414
117.372875 252.487267 124.292740 130.285422 114.878105 297.217663 90.662902
118.326968 266.637224 123.643678 131.513649 115.528605 297.088610 90.783833
119.281153 281.236728 122.965898 132.741809 116.178672 296.959659 90.904186
120.235451 296.189325 122.270577 133.969901 116.828310 296.830890 91.023938
121.189885 311.347606 121.569618 135.197926 117.477524 296.702382 91.143067
122.144483 326.535211 120.875393 136.425889 118.126327 296.574217 91.261553
123.099278 341.578538 120.200460 137.653803 118.774731 296.446484 91.379384
124.054303 356.336741 119.557269 138.881683 119.422757 296.319275 91.496550
125.009589 10.719701 118.957880 140.109544 120.070420 296.192686 91.613039
125.965160 24.690591 118.413704 141.337396 120.717735 296.066813 91.728843
126.921032 38.256686 117.935290 142.565244 121.364710 295.941749 91.843945
127.877213 51.454881 117.532167 143.793088 122.011351 295.817586 91.958327
128.833705 64.337237 117.212737 145.020922 122.657655 295.694413 92.071969
129.790505 76.959453 116.984221 146.248736 123.303621 295.572317 92.184846
130.747607 89.373132 116.852654 147.476520 123.949244 295.451385 92.296936
131.705004 101.621705 116.822915 148.704260 124.594518 295.331702 92.408214
132.662689 113.739446 116.898793 149.931943 125.239439 295.213353 92.518657
133.620653 125.752930 117.083065 151.159556 125.884003 295.096423 92.628244
134.578891 137.684222 117.377587 152.387085 126.528206 294.980997 92.736953
135.537395 149.555026 117.783383 153.614520 127.172048 294.867160 92.844766
136.496164 161.391013 118.300732 154.841850 127.815528 294.754995 92.951666
137.455194 173.225644 118.929234 156.069064 128.458647 294.644585 93.057635
138.414484 185.102920 119.667869 157.296154 129.101409 294.536010 93.162660
139.374034 197.078722 120.515036 158.523110 129.743816 294.429351 93.266725
140.333847 209.220447 121.468574 159.749924 130.385874 294.324683 93.369815
141.293925 221.604640 122.525770 160.976588 131.027585 294.222081 93.471918
142.254272 234.312139 123.683353 162.203092 131.668954 294.121613 93.573016
143.214890 247.420101 124.937490 163.429425 132.309986 294.023345 93.673095
144.175786 260.990399 126.283774 164.655578 132.950682 293.927336 93.772135
145.136966 275.054696 127.717223 165.881538 133.591044 293.833641 93.870116
146.098438 289.598479 129.232302 167.107294 134.231076 293.742307 93.967017
147.060216 304.549109 130.822953 168.332838 134.870778 293.653380 94.062814
148.022319 319.774884 132.482664 169.558166 135.510158 293.566905 94.157487
148.984776 335.100265 134.204557 170.783284 136.149228 293.482927 94.251019
149.947622 350.335579 135.981498 172.008204 136.788004 293.401498 94.343399
150.910892 5.311310 137.806227 173.232943 137.426507 293.322671 94.434618
151.874622 19.904381 139.671488 174.457518 138.064754 293.246501 94.524667
152.838838 34.048921 141.570173 175.681942 138.702760 293.173037 94.613532
153.803558 47.732298 143.495445 176.906223 139.340530 293.102329 94.701197
154.768791 60.982396 145.440855 178.130360 139.978066 293.034417 94.787642
155.734540 73.852533 147.400429 179.354351 140.615367 292.969342 94.872842
156.700803 86.408072 149.368733 180.578189 141.252427 292.907142 94.956775
157.667576 98.716394 151.340907 181.801864 141.889243 292.847852 95.039416
158.634854 110.840327 153.312676 183.025369 142.525809 292.791507 95.120744
159.602630 122.834596 155.280339 184.248694 143.162119 292.738140 95.200736
160.570898 134.744675 157.240742 185.471828 143.798171 292.687783 95.279373
161.539651 146.607574 159.191241 186.694762 144.433961 292.640469 95.356635
162.508883 158.454069 161.129653 187.917488 145.069488 292.596228 95.432506
163.478589 170.311917 163.054217 189.139997 145.704751 292.555090 95.506970
164.448763 182.209503 164.963527 190.362278 146.339749 292.517080 95.580013
165.419400 194.179352 166.856485 191.584325 146.974484 292.482226 95.651622
166.390495 206.260928 168.732274 192.806125 147.608956 292.450550 95.721782
167.362044 218.502178 170.590309 194.027670 148.243168 292.422071 95.790482
168.334042 230.959329 172.430193 195.248946 148.877119 292.396806 95.857708
169.306484 243.694420 174.251687 196.469941 149.510811 292.374768 95.923445
170.279365 256.770058 176.054681 197.690641 150.144242 292.355962 95.987677
171.252680 270.240964 177.839169 198.911027 150.777412 292.340393 96.050388
172.226427 284.142403 179.605227 200.131085 151.410320 292.328059 96.111559
173.200606 298.476739 181.353001 201.350797 152.042964 292.318955 96.171170
174.175222 313.201294 183.082686 202.570152 152.675347 292.313075 96.229204
175.150289 328.222518 184.794523 203.789143 153.307475 292.310412 96.285645
176.125830 343.401504 186.488784 205.007771 153.939361 292.310965 96.340483
177.101875 358.572433 188.165762 206.226049 154.571022 292.314735 96.393710
178.078460 13.569585 189.825766 207.443992 155.202477 292.321727 96.445322
179.055618 28.253956 191.469098 208.661617 155.833743 292.331945 96.495311
180.033374 42.531026 193.096055 209.878939 156.464833 292.345390 96.543668
181.011747 56.356224 194.706911 211.095965 157.095750 292.362058 96.590378
181.990747 69.730051 196.301920 212.312701 157.726495 292.381943 96.635422
182.970376 82.687493 197.881310 213.529145 158.357064 292.405037 96.678780
183.950635 95.286058 199.445278 214.745294 158.987451 292.431330 96.720433
184.931521 107.595112 200.993993 215.961145 159.617649 292.460814 96.760363
185.913030 119.687579 202.527588 217.176693 160.247655 292.493479 96.798554
186.895155 131.634079 204.046155 218.391932 160.877461 292.529315 96.834991
187.877892 143.499182 205.549747 219.606858 161.507065 292.568315 96.869660
188.861233 155.339381 207.038366 220.821463 162.136463 292.610467 96.902551
189.845172 167.202469 208.511961 222.035742 162.765651 292.655763 96.933655
190.829700 179.128082 209.970424 223.249687 163.394627 292.704192 96.962964
191.814810 191.149212 211.413580 224.463290 164.023390 292.755744 96.990472
192.800492 203.294394 212.841183 225.676542 164.651937 292.810407 97.016173
193.786736 215.590211 214.252904 226.889430 165.280266 292.868166 97.040062
194.773529 228.063623 215.648327 228.101939 165.908375 292.929005 97.062134
195.760859 240.743536 217.026935 229.314054 166.536260 292.992905 97.082384
196.748711 253.661033 218.388100 230.525752 167.163917 293.059842 97.100805
197.737071 266.847714 219.731071 231.737012 167.791340 293.129789 97.117390
198.725923 280.331788 221.054962 232.947808 168.418524 293.202719 97.132130
199.715255 294.131919 222.358734 234.158115 169.045465 293.278599 97.145016
200.705060 308.249408 223.641183 235.367908 169.672159 293.357398 97.156043
201.695333 322.660213 224.900920 236.577168 170.298609 293.439084 97.165205
202.686082 337.309187 226.136348 237.785877 170.924820 293.523629 97.172501
203.677322 352.109324 227.345639 238.994030 171.550805 293.611009 97.177934
204.669073 6.947995 228.526709 240.201625 172.176578 293.701204 97.181510
205.661364 21.699971 229.677171 241.408667 172.802158 293.794195 97.183236
206.654221 36.244347 230.794308 242.615161 173.427559 293.889961 97.183116
207.647666 50.480825 231.875017 243.821113 174.052789 293.988482 97.181152
208.641714 64.341220 232.915768 245.026523 174.677851 294.089732 97.177340
209.636374 77.794209 233.912554 246.231387 175.302742 294.193683 97.171675
210.631651 90.843782 234.860838 247.435702 175.927458 294.300307 97.164150
211.627543 103.523423 235.755501 248.639459 176.551990 294.409577 97.154762
212.624051 115.888368 236.590788 249.842651 177.176334 294.521467 97.143509
213.621170 128.007786 237.360257 251.045269 177.800481 294.635951 97.130390
214.618897 139.957895 238.056735 252.247304 178.424426 294.753005 97.115408
215.617226 151.816357 238.672293 253.448744 179.048164 294.872605 97.098570
216.616150 163.657891 239.198243 254.649578 179.671689 294.994730 97.079881
217.615662 175.550880 239.625176 255.849792 180.294997 295.119355 97.059353
218.615753 187.554762 239.943063 257.049372 180.918084 295.246459 97.036995
219.616412 199.718111 240.141434 258.248301 181.540943 295.376019 97.012821
220.617626 212.077443 240.209672 259.446557 182.163570 295.508010 96.986845
221.619379 224.656844 240.137463 260.644118 182.785959 295.642408 96.959081
222.621653 237.468546 239.915410 261.840954 183.408101 295.779185 96.929544
223.624426 250.514458 239.535874 263.037031 184.029988 295.918310 96.898247
224.627675 263.788439 238.994016 264.232309 184.651610 296.059749 96.865204
225.631373 277.278857 238.289020 265.426744 185.272954 296.203466 96.830426
226.635496 290.970789 237.425416 266.620290 185.894012 296.349424 96.793927
227.640023 304.847139 236.414324 267.812898 186.514774 296.497584 96.755721
228.644938 318.888228 235.274389 269.004521 187.135239 296.647911 96.715825
229.650231 333.069758 234.032137 270.195117 187.755404 296.800370 96.674259
230.655899 347.359674 232.721474 271.384644 188.375278 296.954932 96.631049
231.661950 1.715001 231.382203 272.573070 188.994870 297.111571 96.586222
232.668395 16.080049 230.057610 273.760365 189.614193 297.270262 96.539806
233.675250 30.387383 228.791409 274.946500 190.233260 297.430982 96.491831
234.682531 44.562300 227.624544 276.131451 190.852081 297.593705 96.442323
235.690252 58.530495 226.592369 277.315191 191.470659 297.758405 96.391305
236.698422 72.227374 225.722643 278.497690 192.088996 297.925053 96.338798
237.707048 85.606758 225.034558 279.678919 192.707087 298.093616 96.284818
238.716133 98.646899 224.538764 280.858847 193.324925 298.264065 96.229386
239.725679 111.352731 224.238196 282.037443 193.942501 298.436371 96.172523
240.735685 123.754519 224.129391 283.214674 194.559809 298.610504 96.114252
241.746150 135.903948 224.204012 284.390507 195.176839 298.786441 96.054601
242.757071 147.868910 224.450351 285.564909 195.793586 298.964156 95.993600
243.768444 159.728014 224.854656 286.737841 196.410041 299.143625 95.931280
244.780263 171.565323 225.402216 287.909267 197.026197 299.324825 95.867676
245.792521 183.465412 226.078183 289.079146 197.642047 299.507735 95.802824
246.805210 195.508552 226.868165 290.247432 198.257583 299.692330 95.736762
247.818318 207.765781 227.758600 291.414080 198.872796 299.878589 95.669529
248.831831 220.293758 228.736990 292.579037 199.487676 300.066487 95.601165
249.845731 233.129653 229.791997 293.742245 200.102212 300.256000 95.531710
250.859995 246.286849 230.913475 294.903639 200.716389 300.447098 95.461204
251.874595 259.752659 232.092429 296.063147 201.330192 300.639750 95.389686
252.889501 273.489427 233.320952 297.220685 201.943603 300.833924 95.317192
253.904677 287.439797 234.592139 298.376165 202.556605 301.029581 95.243760
254.920092 301.535662 235.899996 299.529490 203.169181 301.226685 95.169428
255.935715 315.708746 237.239341 300.680563 203.781319 301.425200 95.094235
256.951524 329.899888 238.605720 301.829284 204.393015 301.625096 95.018226
257.967502 344.064448 239.995315 302.975557 205.004268 301.826343 94.941449
258.983643 358.172713 241.404869 304.119287 205.615081 302.028915 94.863953
259.999944 12.205927 242.831610 305.260378 206.225463 302.232792 94.785789
261.016407 26.149847 244.273184 306.398738 206.835423 302.437950 94.707009
262.033038 39.988189 245.727602 307.534273 207.444967 302.644367 94.627661
263.049841 53.698119 247.193187 308.666888 208.054098 302.852019 94.547790
264.066821 67.249232 248.668531 309.796486 208.662818 303.060878 94.467438
265.083983 80.606393 250.152457 310.922971 209.271121 303.270916 94.386646
266.101327 93.735642 251.643989 312.046244 209.879001 303.482105 94.305453
267.118858 106.611436 253.142329 313.166205 210.486449 303.694417 94.223896
268.136576 119.223215 254.646825 314.282756 211.093456 303.907826 94.142019
269.154482 131.579753 256.156962 315.395795 211.700011 304.122308 94.059863
270.172578 143.710689 257.672336 316.505219 212.306105 304.337839 93.977475
271.190864 155.665489 259.192643 317.610923 212.911728 304.554399 93.894903
272.209338 167.510620 260.717666 318.712798 213.516870 304.771967 93.812196
273.227998 179.325659 262.247260 319.810728 214.121520 304.990524 93.729406
274.246840 191.198804 263.781345 320.904596 214.725665 305.210050 93.646582
275.265856 203.221803 265.319897 321.994275 215.329295 305.430525 93.563778
276.285039 215.484018 266.862938 323.079634 215.932393 305.651928 93.481045
277.304376 228.065159 268.410533 324.160535 216.534945 305.874238 93.398436
278.323850 241.026519 269.962777 325.236828 217.136932 306.097431 93.316000
279.343439 254.401209 271.519797 326.308354 217.738332 306.321482 93.233789
280.363116 268.185153 273.081741 327.374940 218.339120 306.546360 93.151848
281.382846 282.331970 274.648774 328.436396 218.939271 306.772034 93.070222
282.402591 296.755274 276.221082 329.492520 219.538758 306.998469 92.988956
283.422315 311.340328 277.798866 330.543097 220.137558 307.225630 92.908093
284.441984 325.963209 279.382342 331.587900 220.735652 307.453487 92.827681
285.461568 340.511763 280.971743 332.626696 221.333031 307.682013 92.747771
286.481050 354.901492 282.567314 333.659245 221.929692 307.911186 92.668415
287.500416 9.082114 284.169306 334.685300 222.525635 308.140985 92.589667
288.519657 23.034800 285.777976 335.704609 223.120863 308.371390 92.511578
289.538769 36.763257 287.393574 336.716912 223.715379 308.602382 92.434197
290.557747 50.282686 289.016343 337.721941 224.309180 308.833939 92.357568
291.576589 63.609879 290.646513 338.719421 224.902264 309.066036 92.281733
292.595293 76.756422 292.284296 339.709068 225.494623 309.298648 92.206729
293.613858 89.725817 293.929878 340.690593 226.086248 309.531749 92.132590
294.632284 102.514428 295.583415 341.663699 226.677128 309.765314 92.059353
295.650573 115.115411 297.245026 342.628084 227.267250 309.999318 91.987051
296.668726 127.524307 298.914791 343.583435 227.856601 310.233739 91.915719
297.686749 139.744794 300.592733 344.529433 228.445166 310.468555 91.845396
298.704645 151.793336 302.278810 345.465748 229.032932 310.703747 91.776118
299.722418 163.702015 303.972896 346.392040 229.619883 310.939297 91.707926
300.740072 175.519398 305.674770 347.307954 230.206004 311.175188 91.640858
301.757608 187.309694 307.384090 348.213120 230.791277 311.411402 91.574955
302.775028 199.150527 309.100378 349.107153 231.375682 311.647922 91.510255
303.792330 211.129501 310.822989 349.989650 231.959201 311.884730 91.446798
304.809510 223.339375 312.551082 350.860188 232.541808 312.121806 91.384621
305.826560 235.871378 314.283584 351.718326 233.123478 312.359132 91.323759
306.843471 248.806060 316.019150 352.563597 233.704183 312.596684 91.264248
307.860225 262.201461 317.756118 353.395510 234.283890 312.834439 91.206119
308.876800 276.079536 319.492455 354.213545 234.862561 313.072367 91.149401
309.893167 290.413837 321.225701 355.017150 235.440159 313.310439 91.094120
310.909291 305.123530 322.952903 355.805739 236.016645 313.548623 91.040301
311.925138 320.079077 324.670554 356.578689 236.591982 313.786892 90.987969
312.940674 335.121442 326.374521 357.335345 237.166143 314.025221 90.937154
313.955871 350.090157 328.059976 358.075019 237.739107 314.263551 90.887885
314.970708 4.850518 329.721321 358.796994 238.310862 314.501730 90.840197
315.985168 19.310778 331.352122 359.500518 238.881401 314.740081 90.794121
316.999237 33.425883 332.945058 0.184815 239.450715 314.978409 90.749684
318.012905 47.190423 334.491884 0.849076 240.018795 315.216681 90.706909
319.026163 60.626196 335.983424 1.492468 240.585628 315.454878 90.665814
320.039002 73.769257 337.409609 2.114134 241.151200 315.692978 90.626414
321.051418 86.659367 338.759552 2.713191 241.715492 315.930957 90.588720
322.063407 99.332968 340.021681 3.288737 242.278485 316.168791 90.552743
323.074971 111.819753 341.183934 3.839847 242.840157 316.406457 90.518495
324.086111 124.142359 342.234010 4.365578 243.400488 316.643933 90.485985
325.096832 136.318434 343.159693 4.864966 243.959453 316.881200 90.455227
326.107141 148.364203 343.949228 5.337034 244.517030 317.118237 90.426232
327.117046 160.298637 344.591754 5.780788 245.073192 317.355028 90.399015
328.126557 172.147381 345.077780 6.195220 245.627913 317.591556 90.373589
329.135682 183.945858 345.399693 6.579314 246.181165 317.827805 90.349968
330.144430 195.741175 345.552279 6.932045 246.732915 318.063758 90.328167
331.152807 207.592682 345.533236 7.252388 247.283131 318.299399 90.308198
332.160819 219.571095 345.343650 7.539320 247.831775 318.534710 90.290074
333.168469 231.756015 344.988386 7.791828 248.378806 318.769671 90.273805
334.175756 244.231476 344.476353 8.008918 248.924181 319.004262 90.259400
335.182678 257.078970 343.820592 8.189622 249.467851 319.238459 90.246866
336.189225 270.367430 343.038120 8.333007 250.009762 319.472238 90.236207
337.195385 284.140259 342.149526 8.438186 250.549857 319.705569 90.227426
338.201139 298.400969 341.178284 8.504331 251.088077 319.938423 90.220523
339.206462 313.101231 340.149850 8.530679 251.624360 320.170768 90.215497
340.211330 328.137019 339.090579 8.516556 252.158648 320.402574 90.212351
341.215716 343.357827 338.026602 8.461393 252.690892 320.633817 90.211088
342.219597 358.589321 336.982744 8.364746 253.221048 320.864475 90.211716
343.222952 13.663004 335.981599 8.226329 253.749083 321.094530 90.214244
344.225765 28.442646 335.042842 8.046039 254.274966 321.323964 90.218678
345.228017 42.839410 334.182806 7.823987 254.798668 321.552758 90.225018
346.229693 56.813790 333.414324 7.560532 255.320156 321.780888 90.233261
347.230780 70.367827 332.746809 7.256306 255.839395 322.008329 90.243399
348.231267 83.532924 332.186511 6.912243 256.356347 322.235055 90.255420
349.231148 96.357531 331.736889 6.529598 256.870973 322.461041 90.269312
350.230421 108.897055 331.399045 6.109964 257.383230 322.686262 90.285065
351.229087 121.206766 331.172175 5.655277 257.893077 322.910695 90.302668
352.227151 133.337586 331.053994 5.167823 258.400468 323.134320 90.322112
353.224620 145.334328 331.041123 4.650234 258.905355 323.357116 90.343387
354.221506 157.235829 331.129421 4.105476 259.407692 323.579064 90.366489
355.217820 169.076481 331.314259 3.536830 259.907426 323.800148 90.391409
356.213577 180.888634 331.590745 2.947861 260.404503 324.020350 90.418143
357.208790 192.705395 331.953890 2.342386 260.898866 324.239652 90.446685
358.203474 204.563343 332.398742 1.724427 261.390451 324.458039 90.477030
359.197643 216.504742 332.920477 1.098162 261.879194 324.675490 90.509170
0.191308 228.578848 333.514465 0.467869 262.365021 324.891987 90.543099
1.184480 240.841934 334.176311 359.837864 262.847855 325.107507 90.578808
2.177166 253.355642 334.901885 359.212446 263.327614 325.322027 90.616287
3.169370 266.183202 335.687331 358.595833 263.804209 325.535521 90.655524
4.161094 279.383107 336.529069 357.992108 264.277544 325.747961 90.696505
5.152333 293.000081 337.423795 357.405161 264.747520 325.959317 90.739217
6.143081 307.053884 338.368471 356.838646 265.214034 326.169557 90.783643
7.133327 321.527811 339.360314 356.295940 265.676981 326.378651 90.829769
8.123059 336.360284 340.396788 355.780119 266.136258 326.586569 90.877583
9.112261 351.443843 341.475589 355.293933 266.591769 326.793285 90.927075
10.100922 6.634664 342.594634 354.839806 267.043424 326.998778 90.978241
11.089025 21.772041 343.752045 354.419834 267.491140 327.203028 91.031074
12.076554 36.702774 344.946134 354.035794 267.934839 327.406015 91.085565
13.063490 51.303027 346.175390 353.689157 268.374443 327.607713 91.141701
14.049815 65.491708 347.438466 353.381106 268.809870 327.808097 91.199463
15.035511 79.233556 348.734166 353.112549 269.241039 328.007136 91.258827
16.020567 92.533913 350.061439 352.884136 269.667863 328.204802 91.319771
17.004974 105.428987 351.419364 352.696280 270.090257 328.401068 91.382270
17.988731 117.975079 352.807146 352.549172 270.508129 328.595907 91.446304
18.971840 130.239005 354.224103 352.442801 270.921389 328.789296 91.511852
19.954310 142.290670 355.669659 352.376972 271.329938 328.981212 91.578898
20.936149 154.197880 357.143335 352.351329 271.733679 329.171634 91.647423
21.917370 166.023141 358.644744 352.365371 272.132507 329.360543 91.717414
22.897990 177.822027 0.173580 352.418480 272.526315 329.547920 91.788855
23.878025 189.642803 1.729616 352.509928 272.914989 329.733743 91.861733
24.857492 201.527019 3.312697 352.638903 273.298409 329.917996 91.936034
25.836412 213.510817 4.922728 352.804521 273.676451 330.100655 92.011744
26.814802 225.626701 6.559675 353.005839 274.048979 330.281701 92.088848
27.792680 237.905449 8.223552 353.241866 274.415852 330.461109 92.167333
28.770062 250.377779 9.914416 353.511578 274.776921 330.638854 92.247179
29.746963 263.075301 11.632356 353.813923 275.132027 330.814908 92.328371
30.723393 276.030283 13.377489 354.147834 275.481002 330.989241 92.410887
31.699361 289.273743 15.149944 354.512231 275.823672 331.161819 92.494708
32.674873 302.831561 16.949852 354.906033 276.159858 331.332611 92.579813
33.649933 316.718585 18.777333 355.328165 276.489376 331.501584 92.666184
34.624544 330.931275 20.632481 355.777560 276.812039 331.668704 92.753801
35.598704 345.440223 22.515339 356.253165 277.127665 331.833942 92.842651
36.572414 0.184747 24.425883 356.753953 277.436075 331.997272 92.932720
37.545668 15.072237 26.363990 357.278921 277.737096 332.158669 93.023998
38.518460 29.984350 28.329406 357.827097 278.030564 332.318111 93.116475
39.490777 44.790244 30.321711 358.397544 278.316318 332.475571 93.210136
40.462601 59.364293 32.340277 358.989361 278.594198 332.631021 93.304962
41.433912 73.603575 34.384230 359.601687 278.864048 332.784428 93.400927
42.404691 87.440379 36.452410 0.233704 279.125710 332.935762 93.498005
43.374925 100.847129 38.543326 0.884634 279.379027 333.084989 93.596169
44.344605 113.834052 40.655124 1.553738 279.623842 333.232081 93.695394
45.313727 126.442037 42.785546 2.240317 279.859995 333.377009 93.795656
46.282295 138.733548 44.931909 2.943702 280.087326 333.519751 93.896935
47.250317 150.783799 47.090973 3.663260 280.305670 333.660281 93.999212
48.217802 162.673318 49.259658 4.398381 280.514860 333.798580 94.102470
49.184765 174.482161 51.433487 5.148487 280.714726 333.934624 94.206692
50.151221 186.285597 53.608394 5.913024 280.905095 334.068394 94.311862
51.117189 198.150917 55.779815 6.691459 281.085789 334.199869 94.417966
52.082688 210.135127 57.943020 7.483286 281.256627 334.329027 94.524989
53.047738 222.283414 60.093206 8.288016 281.417422 334.455845 94.632915
54.012361 234.628444 62.225615 9.105181 281.567983 334.580300 94.741728
54.976578 247.190649 64.335640 9.934329 281.708111 334.702367 94.851411
55.940407 259.979614 66.418922 10.775023 281.837604 334.822016 94.961945
56.903869 272.996497 68.471430 11.626839 281.956255 334.939217 95.073310
57.866979 286.237091 70.489517 12.489365 282.063852 335.053937 95.185485
58.829754 299.694815 72.469959 13.362201 282.160186 335.166143 95.298448
59.792207 313.362712 74.409958 14.244960 282.245049 335.275801 95.412181
60.754353 327.233575 76.307133 15.137266 282.318243 335.382879 95.526664
61.716203 341.297687 78.159492 16.038756 282.379579 335.487347 95.641882
62.677770 355.538294 79.965393 16.949078 282.428887 335.589178 95.757821
63.639061 9.925757 81.723492 17.867894 282.466012 335.688347 95.874471
64.600082 24.412189 83.432689 18.794877 282.490825 335.784831 95.991821
65.560831 38.928985 85.092074 19.729714 282.503218 335.878605 96.109857
66.521299 53.389416 86.700876 20.672100 282.503105 335.969644 96.228563
67.481473 67.697154 88.258416 21.621744 282.490426 336.057919 96.347918
68.441333 81.759284 89.764067 22.578369 282.465141 336.143400 96.467895
69.400863 95.500299 91.217220 23.541717 282.427233 336.226057 96.588469
70.360047 108.873028 92.617258 24.511545 282.376707 336.305863 96.709613
71.318875 121.863849 93.963528 25.487630 282.313589 336.382792 96.831303
72.277344 134.491952 95.255327 26.469763 282.237927 336.456824 96.953518
73.235453 146.804268 96.491879 27.457754 282.149787 336.527939 97.076239
74.193211 158.868309 97.672321 28.451421 282.049259 336.596121 97.199448
75.150625 170.764745 98.795701 29.450594 281.936450 336.661354 97.323130
76.107707 182.580675 99.860963 30.455115 281.811490 336.723625 97.447270
77.064473 194.403830 100.866950 31.464831 281.674532 336.782918 97.571854
78.020938 206.317471 101.812404 32.479598 281.525749 336.839221 97.696866
78.977121 218.395680 102.695974 33.499278 281.365338 336.892520 97.822292
79.933040 230.698824 103.516224 34.523739 281.193518 336.942800 97.948117
80.888716 243.269373 104.271647 35.552857 281.010530 336.990045 98.074326
81.844170 256.128631 104.960688 36.586506 280.816635 337.034239 98.200900
82.799421 269.275333 105.581769 37.624567 280.612118 337.075360 98.327820
83.754492 282.687104 106.133320 38.666922 280.397287 337.113389 98.455067
84.709402 296.325216 106.613819 39.713452 280.172477 337.148302 98.582619
85.664173 310.142082 107.021842 40.764041 279.938054 337.180079 98.710456
86.618826 324.089707 107.356112 41.818577 279.694420 337.208698 98.838560
87.573384 338.126692 107.615567 42.876948 279.442018 337.234143 98.966917
88.527867 352.221716 107.799425 43.939044 279.181335 337.256400 99.095513
89.482295 6.352574 107.907267 45.004757 278.912904 337.275461 99.224338
90.436684 20.501328 107.939112 46.073982 278.637304 337.291316 99.353381
91.391043 34.647357 107.895514 47.146612 278.355161 337.303958 99.482631
92.345375 48.760769 107.777652 48.222540 278.067138 337.313381 99.612073
93.299676 62.798682 107.587417 49.301660 277.773940 337.319576 99.741688
94.253934 76.706189 107.327512 50.383865 277.476301 337.322533 99.871454
95.208135 90.422334 107.001522 51.469056 277.174985 337.322245 100.001345
96.162262 103.889647 106.613981 52.557136 276.870774 337.318704 100.131337
97.116303 117.064421 106.170415 53.648018 276.564470 337.311908 100.261407
98.070246 129.924821 105.677340 54.741626 276.256881 337.301859 100.391534
99.024087 142.474996 105.142242 55.837889 275.948824 337.288562 100.521704
99.977825 154.745027 104.573501 56.936747 275.641110 337.272027 100.651908
100.931463 166.787721 103.980280 58.038145 275.334548 337.252266 100.781905
101.885007 178.673690 103.372376 59.142034 275.029935 337.229293 100.912023
102.838466 190.485855 102.760036 60.248368 274.728058 337.203126 101.042178
103.791850 202.313953 102.153753 61.357107 274.429684 337.173780 101.172274
104.745171 214.249075 101.564051 62.468210 274.135563 337.141275 101.302305
105.698443 226.377948 101.001262 63.581643 273.846418 337.105630 101.432261
106.651681 238.776588 100.475325 64.697371 273.562948 337.066863 101.562128
107.604901 251.503271 99.995604 65.815361 273.285822 337.024994 101.691889
108.558120 264.591328 99.570738 66.935583 273.015674 336.980041 101.821528
109.511357 278.043203 99.208530 68.058006 272.753106 336.932021 101.951025
110.464631 291.827897 98.915875 69.182599 272.498687 336.880949 102.080359
111.417965 305.883922 98.698725 70.309332 272.252955 336.826844 102.209510
112.371382 320.128511 98.562095 71.438174 272.016422 336.769724 102.338459
113.324909 334.471383 98.510093 72.569098 271.789579 336.709612 102.467190
114.278577 348.829152 98.545976 73.702076 271.572903 336.646538 102.595690
115.232412 3.135972 98.672224 74.837079 271.366852 336.580532 102.723948
116.186442 17.347732 98.890618 75.974077 271.171873 336.511634 102.851955
117.140685 31.439732 99.202331 77.113035 270.988392 336.439881 102.979699
118.095154 45.399954 99.608008 78.253915 270.816812 336.365313 103.107167
119.049852 59.220864 100.107852 79.396674 270.657513 336.287969 103.234340
120.004778 72.892469 100.701689 80.541266 270.510844 336.207892 103.361195
120.959923 86.398503 101.389037 81.687644 270.377123 336.125122 103.487711
121.915275 99.716523 102.169148 82.835761 270.256635 336.039705 103.613860
122.870823 112.821564 103.041042 83.985575 270.149632 335.951690 103.739620
123.826553 125.692033 104.003523 85.137045 270.056328 335.861130 103.864966
124.782458 138.316035 105.055183 86.290139 269.976904 335.768082 103.989877
125.738532 150.696503 106.194388 87.444827 269.911502 335.672611 104.114336
126.694770 162.854141 107.419250 88.601087 269.860233 335.574783 104.238324
127.651173 174.828021 108.727594 89.758899 269.823170 335.474667 104.361828
128.607743 186.674238 110.116909 90.918245 269.800356 335.372336 104.484830
129.564483 198.463252 111.584306 92.079112 269.791801 335.267863 104.607318
130.521398 210.276394 113.126472 93.241488 269.797487 335.161324 104.729276
131.478496 222.201695 114.739633 94.405362 269.817367 335.052794 104.850689
132.435782 234.328865 116.419532 95.570723 269.851370 334.942349 104.971541
133.393266 246.743047 118.161431 96.737563 269.899399 334.830066 105.091815
134.350957 259.516973 119.960130 97.905874 269.961335 334.716021 105.211493
135.308865 272.701625 121.810019 99.075649 270.037036 334.600289 105.330557
136.267004 286.316431 123.705160 100.246879 270.126340 334.482943 105.448984
137.225388 300.341346 125.639385 101.419559 270.229073 334.364057 105.566755
138.184036 314.714182 127.606422 102.593685 270.345048 334.243705 105.683848
139.142975 329.336126 129.600019 103.769255 270.474075 334.121963 105.800244
140.102233 344.085863 131.614077 104.946268 270.615969 333.998913 105.915930
141.061844 358.838910 133.642763 106.124727 270.770552 333.874640 106.030894
142.021842 13.486140 135.680610 107.304631 270.937656 333.749234 106.145125
142.982257 27.946023 137.722585 108.485977 271.117122 333.622787 106.258615
143.943110 42.168296 139.764146 109.668753 271.308793 333.495391 106.371348
144.904413 56.130353 141.801258 110.852942 271.512514 333.367136 106.483306
145.866173 69.829526 143.830407 112.038520 271.728129 333.238113 106.594469
146.828385 83.274524 145.848583 113.225459 271.955479 333.108413 106.704810
147.791045 96.478329 147.853259 114.413730 272.194400 332.978128 106.814305
148.754144 109.453677 149.842336 115.603306 272.444725 332.847352 106.922929
149.717671 122.211366 151.814118 116.794157 272.706284 332.716183 107.030657
150.681618 134.760988 153.767275 117.986260 272.978900 332.584720 107.137468
151.645976 147.113303 155.700784 119.179593 273.262393 332.453065 107.243342
152.610739 159.283369 157.613885 120.374136 273.556579 332.321325 107.348260
153.575901 171.293597 159.506044 121.569874 273.861268 332.189603 107.452206
154.541458 183.176140 161.376915 122.766793 274.176267 332.058008 107.555163
155.507408 194.974298 163.226305 123.964879 274.501376 331.926644 107.657116
156.473749 206.742855 165.054144 125.164122 274.836393 331.795617 107.758050
157.440478 218.547370 166.860464 126.364512 275.181113 331.665029 107.857949
158.407596 230.462408 168.645370 127.566038 275.535326 331.534984 107.956797
159.375103 242.568583 170.409026 128.768691 275.898821 331.405580 108.054576
160.342998 254.948090 172.151638 129.972461 276.271383 331.276913 108.151269
161.311282 267.678304 173.873439 131.177339 276.652794 331.149077 108.246856
162.279957 280.823170 175.574679 132.383317 277.042836 331.022162 108.341317
163.249029 294.422642 177.255613 133.590386 277.441287 330.896256 108.434631
164.218504 308.481584 178.916499 134.798541 277.847929 330.771443 108.526777
165.188397 322.961013 180.557588 136.007780 278.262545 330.647806 108.617736
166.158727 337.775630 182.179122 137.218102 278.684928 330.525428 108.707490
167.129524 352.800817 183.781327 138.429516 279.114884 330.404396 108.796028
168.100822 7.889281 185.364412 139.642030 279.552236 330.284797 108.883339
169.072655 22.893243 186.928552 140.855651 279.996823 330.166721 108.969414
170.045056 37.685469 188.473889 142.070383 280.448494 330.050255 109.054243
171.018045 52.173299 190.000512 143.286218 280.907111 329.935482 109.137810
171.991637 66.303340 191.508462 144.503143 281.372539 329.822481 109.220092
172.965834 80.058164 192.997720 145.721138 281.844647 329.711328 109.301067
173.940637 93.448283 194.468207 146.940179 282.323309 329.602100 109.380708
174.916039 106.502707 195.919781 148.160240 282.808400 329.494871 109.458992
175.892034 119.260395 197.352231 149.381296 283.299797 329.389717 109.535894
176.868615 131.763747 198.765271 150.603325 283.797379 329.286713 109.611394
177.845773 144.054474 200.158531 151.826303 284.301025 329.185934 109.685471
178.823501 156.171638 201.531554 153.050210 284.810617 329.087456 109.758110
179.801791 168.151468 202.883781 154.275026 285.326032 328.991353 109.829292
180.780635 180.028459 204.214546 155.500733 285.847153 328.897698 109.899005
181.760026 191.837247 205.523058 156.727314 286.373856 328.806559 109.967235
182.739956 203.614795 206.808395 157.954752 286.906019 328.718004 110.033966
183.720417 215.402476 208.069483 159.183030 287.443517 328.632098 110.099185
184.701400 227.247686 209.305082 160.412132 287.986225 328.548899 110.162880
185.682897 239.204679 210.513770 161.642041 288.534014 328.468464 110.225033
186.664899 251.334316 211.693919 162.872740 289.086754 328.390844 110.285631
187.647398 263.702389 212.843674 164.104212 289.644314 328.316086 110.344657
188.630385 276.376143 213.960930 165.336440 290.206562 328.244234 110.402095
189.613853 289.418583 215.043299 166.569410 290.773362 328.175326 110.457926
190.597796 302.880358 216.088087 167.803105 291.344581 328.109396 110.512135
191.582215 316.789526 217.092260 169.037514 291.920083 328.046478 110.564705
192.567114 331.140528 218.052408 170.272629 292.499740 327.986600 110.615621
193.552505 345.885089 218.964715 171.508449 293.083425 327.929795 110.664874
194.538412 0.928823 219.824919 172.744977 293.671025 327.876093 110.712455
195.524863 16.137059 220.628275 173.982221 294.262436 327.825528 110.758362
196.511889 31.350843 221.369514 175.220190 294.857567 327.778132 110.802590
197.499520 46.410006 222.042810 176.458887 295.456331 327.733934 110.845131
198.487776 61.176730 222.641753 177.698308 296.058652 327.692957 110.885971
199.476670 75.552759 223.159345 178.938441 296.664455 327.655220 110.925093
200.466205 89.486434 223.588023 180.179269 297.273670 327.620740 110.962476
201.456381 102.970006 223.919714 181.420769 297.886229 327.589532 110.998101
202.447196 116.030637 224.145956 182.662922 298.502068 327.561614 111.031948
203.438642 128.719085 224.258074 183.905705 299.121125 327.537001 111.064004
204.430715 141.099018 224.247459 185.149100 299.743341 327.515713 111.094255
205.423408 153.238484 224.105962 186.393087 300.368656 327.497764 111.122691
206.416711 165.203890 223.826422 187.637648 300.997009 327.483172 111.149305
207.410616 177.056306 223.403357 188.882765 301.628340 327.471951 111.174088
208.405114 188.849668 222.833802 190.128420 302.262589 327.464115 111.197036
209.400193 200.630500 222.118276 191.374596 302.899693 327.459673 111.218143
210.395841 212.438809 221.261813 192.621274 303.539587 327.458635 111.237404
211.392044 224.309858 220.274928 193.868436 304.182206 327.461004 111.254816
212.388786 236.276487 219.174368 195.116062 304.827480 327.466783 111.270374
213.386051 248.371621 217.983434 196.364134 305.475337 327.475969 111.284072
214.383822 260.630505 216.731695 197.612630 306.125703 327.488558 111.295906
215.382080 273.092177 215.453965 198.861531 306.778500 327.504541 111.305870
216.380809 285.799631 214.188550 200.110815 307.433651 327.523905 111.313958
217.379990 298.798143 212.974921 201.360465 308.091073 327.546636 111.320166
218.379612 312.131260 211.851125 202.610463 308.750686 327.572719 111.324490
219.379663 325.834164 210.851330 203.860795 309.412409 327.602137 111.326928
220.380140 339.924539 210.003838 205.111454 310.076164 327.634872 111.327483
221.381047 354.391966 209.329828 206.362436 310.741877 327.670910 111.326157
222.382396 9.188173 208.842909 207.613743 311.409481 327.710237 111.322961
223.384206 24.221873 208.549380 208.865385 312.078913 327.752843 111.317904
224.386501 39.362275 208.449057 210.117369 312.750118 327.798714 111.310996
225.389300 54.453487 208.536424 211.369701 313.423045 327.847835 111.302242
226.392622 69.337662 208.801911 212.622381 314.097645 327.900184 111.291642
227.396475 83.880204 209.233148 213.875402 314.773874 327.955739 111.279193
228.400865 97.988895 209.816088 215.128755 315.451690 328.014475 111.264889
229.405792 111.621920 210.535926 216.382428 316.131058 328.076370 111.248727
230.411256 124.784932 211.377830 217.636408 316.811945 328.141402 111.230708
231.417253 137.521048 212.327456 218.890685 317.494322 328.209554 111.210836
232.423778 149.898399 213.371308 220.145248 318.178161 328.280808 111.189118
233.430827 161.998503 214.496944 221.400085 318.863435 328.355148 111.165565
234.438390 173.906966 215.693086 222.655187 319.550116 328.432557 111.140188
235.446459 185.706671 216.949643 223.910543 320.238176 328.513017 111.113001
236.455022 197.473097 218.257685 225.166142 320.927585 328.596509 111.084019
237.464065 209.271257 219.609380 226.421970 321.618312 328.683014 111.053258
238.473574 221.153959 220.997908 227.678016 322.310324 328.772510 111.020734
239.483529 233.161284 222.417366 228.934264 323.003586 328.864974 110.986463
240.493910 245.321318 223.862675 230.190699 323.698059 328.960379 110.950462
241.504694 257.652188 225.329486 231.447303 324.393702 329.058696 110.912749
242.515855 270.165263 226.814088 232.704057 325.090470 329.159895 110.873339
243.527368 282.869107 228.313332 233.960943 325.788316 329.263942 110.832250
244.539206 295.773396 229.824556 235.217942 326.487189 329.370803 110.789499
245.551346 308.891838 231.345522 236.475037 327.187039 329.480442 110.745107
246.563765 322.243047 232.874359 237.732213 327.887814 329.592823 110.699093
247.576447 335.848541 234.409513 238.989459 328.589464 329.707914 110.651485
248.589381 349.727408 235.949706 240.246771 329.291941 329.825683 110.602308
249.602561 3.887825 237.493895 241.504146 329.995200 329.946099 110.551595
250.615992 18.316598 239.041244 242.761590 330.699198 330.069134 110.499378
251.629679 32.969250 240.591088 244.019109 331.403896 330.194763 110.445693
252.643635 47.764495 242.142909 245.276710 332.109259 330.322955 110.390571
253.657871 62.587157 243.696316 246.534401 332.815251 330.453681 110.334041
254.672394 77.301515 245.251017 247.792184 333.521837 330.586905 110.276125
255.687213 91.772647 246.806812 249.050059 334.228987 330.722592 110.216845
256.702330 105.889205 248.363577 250.308023 334.936674 330.860706 110.156223
257.717749 119.580120 249.921254 251.566074 335.644877 331.001214 110.094281
258.733471 132.821069 251.479844 252.824211 336.353579 331.144086 110.031046
259.749497 145.631253 253.039398 254.082433 337.062768 331.289295 109.966551
260.765826 158.064199 254.600009 255.340739 337.772434 331.436816 109.900830
261.782455 170.196590 256.161805 256.599128 338.482566 331.586626 109.833920
262.799377 182.117861 257.724943 257.857598 339.193155 331.738699 109.765860
263.816584 193.921647 259.289604 259.116146 339.904189 331.893012 109.696691
264.834066 205.699074 260.855991 260.374768 340.615657 332.049539 109.626453
265.851810 217.533448 262.424319 261.633456 341.327545 332.208253 109.555187
266.869799 229.495880 263.994817 262.892205 342.039837 332.369128 109.482936
267.888015 241.641681 265.567721 264.151004 342.752515 332.532133 109.409741
268.906433 254.007751 267.143271 265.409841 343.465559 332.697238 109.335644
269.925029 266.611535 268.721710 266.668702 344.178945 332.864409 109.260685
270.943773 279.452222 270.303280 267.927569 344.892647 333.033611 109.184905
271.962634 292.514561 271.888217 269.186426 345.606634 333.204806 109.108346
272.981580 305.774971 273.476745 270.445255 346.320875 333.377958 109.031048
274.000582 319.208698 275.069080 271.704038 347.035337 333.553030 108.953057
275.019613 332.796153 276.665433 272.962763 347.749987 333.729986 108.874418
276.038651 346.526514 278.266003 274.221421 348.464794 333.908795 108.795180
277.057680 0.397306 279.870968 275.480005 349.179728 334.089426 108.715396
278.076690 14.409703 281.480481 276.738515 349.894761 334.271850 108.635119
279.095675 28.560437 283.094664 277.996952 350.609867 334.456040 108.554401
280.114635 42.832247 284.713600 279.255320 351.325020 334.641968 108.473296
281.133568 57.185745 286.337319 280.513624 352.040194 334.829605 108.391851
282.152477 71.555941 287.965794 281.771873 352.755362 335.018918 108.310110
283.171363 85.855967 289.598925 283.030073 353.470499 335.209874 108.228114
284.190228 99.988293 291.236529 284.288216 354.185584 335.402437 108.145902
285.209076 113.860649 292.878323 285.546281 354.900596 335.596573 108.063511
286.227909 127.401743 294.523913 286.804270 355.615523 335.792254 107.980983
287.246735 140.572154 296.172764 288.062191 356.330357 335.989451 107.898361
288.265557 153.368232 297.824185 289.320055 357.045095 336.188140 107.815693
289.284379 165.819714 299.477292 290.577867 357.759736 336.388300 107.733029
290.303204 177.983430 301.130979 291.835631 358.474280 336.589908 107.650417
291.322029 189.935562 302.783877 293.093350 359.188727 336.792944 107.567911
292.340851 201.764084 304.434310 294.351025 359.903075 336.997384 107.485562
293.359663 213.562023 306.080245 295.608654 0.617324 337.203207 107.403419
294.378456 225.421482 307.719236 296.866234 1.331468 337.410388 107.321534
295.397216 237.428016 309.348361 298.123759 2.045504 337.618901 107.239956
296.415928 249.655023 310.964148 299.381221 2.759423 337.828719 107.158733
297.434571 262.158139 312.562499 300.638610 3.473217 338.039815 107.077912
298.453123 274.970157 314.138610 301.895913 4.186874 338.252156 106.997539
299.471555 288.097614 315.686881 303.153112 4.900378 338.465712 106.917659
300.489836 301.520493 317.200836 304.410189 5.613711 338.680448 106.838315
301.507934 315.196135 318.673043 305.667126 6.326856 338.896331 106.759552
302.525819 329.067260 320.095051 306.923905 7.039791 339.113329 106.681416
303.543462 343.072363 321.457346 308.180509 7.752498 339.331412 106.603953
304.560840 357.155573 322.749342 309.436927 8.464958 339.550555 106.527216
305.577935 11.273109 323.959419 310.693151 9.177153 339.770732 106.451254
306.594732 25.394758 325.075019 311.949175 9.889068 339.991920 106.376117
307.611220 39.500577 326.082825 313.204992 10.600684 340.214095 106.301853
308.627391 53.574507 326.969034 314.460598 11.311981 340.437231 106.228505
309.643238 67.597273 327.719737 315.715987 12.022940 340.661301 106.156111
310.658757 81.541037 328.321416 316.971151 12.733541 340.886275 106.084706
311.673943 95.367613 328.761562 318.226085 13.443764 341.112122 106.014322
312.688799 109.031009 329.029399 319.480784 14.153594 341.338813 105.944987
313.703325 122.483674 329.116696 320.735245 14.863017 341.566320 105.876733
314.717528 135.684615 329.018622 321.989469 15.572027 341.794618 105.809592
315.731418 148.607089 328.734581 323.243458 16.280621 342.023686 105.743596
316.745002 161.243987 328.268948 324.497216 16.988802 342.253504 105.678782
317.758290 173.610089 327.631595 325.750749 17.696572 342.484054 105.615186
318.771291 185.741426 326.838112 327.004061 18.403938 342.715319 105.552845
319.784009 197.692597 325.909605 328.257156 19.110905 342.947282 105.491796
320.796448 209.532967 324.872044 329.510035 19.817477 343.179924 105.432073
321.808607 221.342410 323.755143 330.762698 20.523660 343.413225 105.373711
322.820483 233.206832 322.590875 332.015142 21.229453 343.647164 105.316741
323.832070 245.213368 321.411771 333.267362 21.934860 343.881720 105.261194
324.843358 257.444965 320.249219 334.519351 22.639879 344.116868 105.207098
325.854335 269.974067 319.131948 335.771100 23.344507 344.352583 105.154482
326.864984 282.855452 318.084877 337.022597 24.048741 344.588839 105.103369
327.875285 296.118881 317.128401 338.273827 24.752574 344.825606 105.053784
328.885214 309.763014 316.278123 339.524773 25.455998 345.062856 105.005749
329.894743 323.752697 315.544979 340.775417 26.159002 345.300559 104.959286
330.903847 338.021531 314.935653 342.025740 26.861577 345.538689 104.914421
331.912501 352.480331 314.453166 343.275728 27.563715 345.777221 104.871180
332.920682 7.029896 314.097548 344.525367 28.265407 346.016136 104.829591
333.928372 21.574706 313.866501 345.774644 28.966645 346.255412 104.789681
334.935555 36.033820 313.756019 347.023548 29.667418 346.495030 104.751476
335.942214 50.346634 313.760913 348.272066 30.367712 346.734968 104.714995
336.948338 64.473289 313.875254 349.520183 31.067512 346.975202 104.680254
337.953915 78.391150 314.092718 350.767886 31.766800 347.215703 104.647262
338.958937 92.089507 314.406855 352.015161 32.465560 347.456446 104.616027
339.963400 105.564420 314.811280 353.261996 33.163778 347.697403 104.586554
340.967304 118.814998 315.299814 354.508384 33.861442 347.938549 104.558850
341.970655 131.841657 315.866572 355.754319 34.558547 348.179862 104.532920
342.973461 144.646280 316.506023 356.999800 35.255089 348.421322 104.508773
343.975733 157.233788 317.213012 358.244828 35.951070 348.662913 104.486419
344.977485 169.614420 317.982780 359.489408 36.646495 348.904618 104.465868
345.978732 181.806052 318.810953 0.733544 37.341371 349.146423 104.447132
346.979486 193.836051 319.693532 1.977241 38.035706 349.388314 104.430223
347.979761 205.742374 320.626877 3.220504 38.729508 349.630277 104.415149
348.979566 217.573817 321.607684 4.463334 39.422784 349.872288 104.401920
349.978909 229.389434 322.632963 5.705734 40.115543 350.114289 104.390544
350.977793 241.257132 323.700015 6.947703 40.807789 350.356284 104.381026
351.976221 253.251404 324.806411 8.189238 41.499527 350.598332 104.373370
352.974192 265.449997 325.949967 9.430336 42.190759 350.840366 104.367579
353.971703 277.929242 327.128726 10.670989 42.881489 351.082349 104.363654
354.968747 290.757767 328.340939 11.911192 43.571716 351.324254 104.361595
355.965313 303.988530 329.585044 13.150934 44.261441 351.566056 104.361402
356.961389 317.649704 330.859652 14.390203 44.950661 351.807730 104.363071
357.956958 331.735830 332.163534 15.628989 45.639375 352.049251 104.366604
358.952003 346.201704 333.495608 16.867277 46.327582 352.290595 104.372001
359.946508 0.961918 334.854929 18.105058 47.015281 352.531741 104.379266
0.940455 15.898170 336.240677 19.342321 47.702471 352.772673 104.388406
1.933828 30.874116 337.652149 20.579052 48.389151 353.013372 104.399424
2.926607 45.754498 339.088745 21.815237 49.075314 353.253819 104.412321
3.918777 60.423341 340.549962 23.050858 49.760949 353.493992 104.427091
4.910318 74.796416 342.035383 24.285894 50.446040 353.733864 104.443725
5.901217 88.825721 343.544676 25.520324 51.130572 353.973407 104.462207
6.891463 102.496725 345.077584 26.754131 51.814531 354.212596 104.482524
7.881055 115.821078 346.633923 27.987300 52.497906 354.451406 104.504659
8.869993 128.827757 348.213575 29.219821 53.180690 354.689814 104.528600
9.858284 141.554931 349.816482 30.451688 53.862881 354.927802 104.554336
10.845942 154.043730 351.442640 31.682901 54.544481 355.165352 104.581858
11.832980 166.334305 353.092095 32.913459 55.225494 355.402450 104.611158
12.819414 178.464016 354.764934 34.143366 55.905927 355.639080 104.642229
13.805264 190.467358 356.461278 35.372625 56.585788 355.875229 104.675064
14.790547 202.377160 358.181278 36.601242 57.265086 356.110883 104.709656
15.775280 214.226543 359.925104 37.829221 57.943832 356.346025 104.745998
16.759478 226.051175 1.692937 39.056565 58.622033 356.580640 104.784081
17.743157 237.891402 3.484961 40.283277 59.299698 356.814710 104.823894
18.726327 249.793871 5.301348 41.509358 59.976834 357.048214 104.865427
19.708998 261.812328 7.142251 42.734809 60.653448 357.281132 104.908667
20.691177 274.007284 9.007779 43.959627 61.329545 357.513440 104.953601
21.672870 286.444213 10.897989 45.183811 62.005130 357.745116 105.000214
22.654080 299.189911 12.812857 46.407357 62.680206 357.976133 105.048492
23.634807 312.306607 14.752259 47.630261 63.354777 358.206468 105.098419
24.615050 325.843575 16.715936 48.852519 64.028847 358.436093 105.149983
25.594805 339.826501 18.703468 50.074125 64.702420 358.664986 105.203170
26.574067 354.245914 20.714238 51.295075 65.375502 358.893124 105.257970
27.552830 9.047554 22.747388 52.515364 66.048098 359.120486 105.314376
28.531085 24.128906 24.801779 53.734984 66.720213 359.347056 105.372382
29.508819 39.346106 26.875947 54.953926 67.391851 359.572814 105.431979
30.486014 54.532448 28.968059 56.172173 68.063007 359.797738 105.493155
31.462651 69.524621 31.075874 57.389699 68.733670 0.021801 105.555892
32.438708 84.188448 33.196792 58.606479 69.403827 0.244975 105.620165
33.414168 98.435894 35.327544 59.822485 70.073463 0.467230 105.685948
34.389018 112.229635 37.464648 61.037692 70.742564 0.688537 105.753217
35.363257 125.576986 39.604093 62.252082 71.411122 0.908873 105.821949
36.336886 138.518011 41.741485 63.465640 72.079136 1.128216 105.892124
37.309916 151.112524 43.872102 64.678356 72.746604 1.346547 105.963724
38.282359 163.428890 45.990979 65.890225 73.413531 1.563849 106.036733
39.254232 175.535753 48.093002 67.101243 74.079924 1.780108 106.111138
40.225553 187.496705 50.173028 68.311408 74.745791 1.995306 106.186925
41.196342 199.367433 52.225993 69.520718 75.411140 2.209428 106.264079
42.166620 211.194878 54.247027 70.729174 76.075981 2.422458 106.342587
43.136405 223.017958 56.231540 71.936775 76.740323 2.634377 106.422433
44.105718 234.869515 58.175303 73.143519 77.404176 2.845166 106.503603
45.074576 246.779099 60.074496 74.349405 78.067547 3.054804 106.586078
46.042997 258.776181 61.925727 75.554432 78.730445 3.263268 106.669843
47.010995 270.893289 63.726039 76.758595 79.392876 3.470535 106.754877
47.978586 283.168506 65.472884 77.961891 80.054848 3.676578 106.841162
48.945780 295.646767 67.164092 79.164316 80.716365 3.881370 106.928679
49.912591 308.379371 68.797822 80.365866 81.377435 4.084884 107.017408
50.879027 321.421115 70.372512 81.566537 82.038064 4.287094 107.107331
51.845097 334.824503 71.886822 82.766327 82.698261 4.487972 107.198431
52.810810 348.630663 73.339584 83.965231 83.358033 4.687493 107.290694
53.776172 2.857246 74.729748 85.163248 84.017391 4.885634 107.384107
54.741185 17.484955 76.056342 86.360375 84.676344 5.082372 107.478659
55.705851 32.446447 77.318426 87.556605 85.334903 5.277686 107.574341
56.670163 47.623177 78.515060 88.751924 85.993071 5.471552 107.671140
57.634104 62.855315 79.645277 89.946310 86.650847 5.663943 107.769038
58.597656 77.965383 80.708067 91.139734 87.308220 5.854828 107.868011
59.560795 92.789184 81.702369 92.332156 87.965177 6.044171 107.968032
60.523500 107.203097 82.627075 93.523540 88.621705 6.231940 108.069072
61.485760 121.138806 83.481041 94.713849 89.277791 6.418104 108.171105
62.447568 134.583434 84.263099 95.903052 89.933431 6.602637 108.274106
63.408928 147.569259 84.972077 97.091124 90.588623 6.785516 108.378057
64.369847 160.159190 85.606825 98.278043 91.243369 6.966720 108.482940
65.330340 172.432748 86.166251 99.463791 91.897675 7.146231 108.588739
66.290421 184.474829 86.649358 100.648349 92.551548 7.324029 108.695439
67.250109 196.367693 87.055300 101.831704 93.204996 7.500096 108.803026
68.209423 208.185698 87.383436 103.013839 93.858028 7.674413 108.911484
69.168383 219.992225 87.633401 104.194741 94.510653 7.846957 109.020798
70.127009 231.838305 87.805178 105.374393 95.162879 8.017708 109.130952
71.085320 243.762767 87.899179 106.552781 95.814714 8.186640 109.241928
72.043338 255.793791 87.916330 107.729890 96.466167 8.353729 109.353709
73.001080 267.951760 87.858156 108.905703 97.117245 8.518947 109.466276
73.958567 280.253084 87.726863 110.080205 97.767954 8.682266 109.579608
74.915815 292.714447 87.525412 111.253381 98.418303 8.843655 109.693686
75.872844 305.356667 87.257583 112.425215 99.068297 9.003083 109.808491
76.829672 318.207227 86.928020 113.595694 99.717945 9.160521 109.924004
77.786315 331.300586 86.542248 114.764806 100.367257 9.315938 110.040207
78.742791 344.675456 86.106667 115.932539 101.016243 9.469304 110.157086
79.699117 358.368515 85.628510 117.098884 101.664916 9.620593 110.274627
80.655308 12.404531 85.115761 118.263830 102.313288 9.769778 110.392819
81.611376 26.783810 84.577052 119.427366 102.961373 9.916834 110.511651
82.567327 41.469591 84.021512 120.589476 103.609180 10.061733 110.631113
83.523160 56.379928 83.458602 121.750135 104.256714 10.204446 110.751189
84.478862 71.389425 82.897930 122.909310 104.903973 10.344941 110.871860
85.434417 86.344015 82.349068 124.066955 105.550948 10.483181 110.993100
86.389803 101.086323 81.821365 125.223018 106.197629 10.619128 111.114881
87.345000 115.483399 81.323780 126.377443 106.844001 10.752746 111.237176
88.299991 129.447107 80.864735 127.530176 107.490057 10.884002 111.359961
89.254772 142.941798 80.451986 128.681162 108.135792 11.012871 111.483212
90.209341 155.980165 80.092532 129.830355 108.781205 11.139327 111.606914
91.163705 168.612105 79.792547 130.977708 109.426301 11.263349 111.731049
92.117874 180.911644 79.557353 132.123175 110.071085 11.384918 111.855605
93.071860 192.965147 79.391417 133.266715 110.715563 11.504012 111.980566
94.025679 204.862031 79.298384 134.408283 111.359743 11.620612 112.105919
94.979347 216.687938 79.281120 135.547837 112.003633 11.734694 112.231648
95.932881 228.519852 79.341786 136.685332 112.647240 11.846236 112.357739
96.886298 240.422684 79.481905 137.820722 113.290571 11.955215 112.484175
97.839617 252.447123 79.702453 138.953964 113.933634 12.061603 112.610938
98.792855 264.628795 80.003935 140.085011 114.576434 12.165375 112.738010
99.746033 276.988982 80.386469 141.213817 115.218979 12.266501 112.865373
100.699169 289.537055 80.849862 142.340336 115.861274 12.364952 112.993007
101.652284 302.274479 81.393675 143.464523 116.503327 12.460698 113.120893
102.605399 315.199761 82.017288 144.586336 117.145146 12.553708 113.249011
103.558537 328.313267 82.719948 145.705732 117.786741 12.643952 113.377346
104.511722 341.620581 83.500817 146.822674 118.428122 12.731403 113.505881
105.464977 355.133200 84.358996 147.937124 119.069305 12.816034 113.634605
106.418327 8.865781 85.293556 149.049046 119.710303 12.897821 113.763506
107.371791 22.829821 86.303542 150.158402 120.351131 12.976738 113.892573
108.325387 37.024544 87.387983 151.265152 120.991803 13.052763 114.021797
109.279124 51.426917 88.545879 152.369249 121.632326 13.125869 114.151163
110.233003 65.983902 89.776188 153.470634 122.272705 13.196029 114.280655
111.187018 80.610655 91.077800 154.569240 122.912938 13.263211 114.410253
112.141154 95.197396 92.449507 155.664987 123.553016 13.327383 114.539932
113.095392 109.624629 93.889962 156.757786 124.192930 13.388514 114.669674
114.049715 123.782605 95.397635 157.847542 124.832670 13.446574 114.799495
115.004108 137.588821 96.970762 158.934156 125.472228 13.501541 114.928132
115.958562 150.998512 98.607289 160.017527 126.111602 13.553397 115.058681
116.913075 164.006651 100.304815 161.097556 126.750793 13.602126 115.188431
117.867649 176.643202 102.060541 162.174140 127.389804 13.647719 115.318092
118.822288 188.964838 103.871233 163.247174 128.028640 13.690164 115.447680
119.777000 201.045889 105.733195 164.316552 128.667306 13.729452 115.577187
120.731796 212.970145 107.642271 165.382167 129.305808 13.765572 115.706600
121.686686 224.824047 109.593868 166.443904 129.944153 13.798514 115.835905
122.641681 236.691129 111.583010 167.501650 130.582345 13.828267 115.965086
123.596794 248.647385 113.604419 168.555285 131.220390 13.854819 116.094126
124.552039 260.757296 115.652611 169.604687 131.858292 13.878158 116.223008
125.507429 273.070522 117.722015 170.649730 132.496058 13.898272 116.351713
126.462980 285.619576 119.807095 171.690286 133.133691 13.915147 116.480222
127.418710 298.418996 121.902470 172.726226 133.771198 13.928770 116.608514
128.374638 311.466538 124.003019 173.757418 134.408584 13.939129 116.736571
129.330787 324.746512 126.103977 174.783732 135.045859 13.946211 116.864375
130.287181 338.234763 128.200997 175.805040 135.683033 13.950009 116.991909
131.243849 351.904127 130.290197 176.821212 136.320121 13.950515 117.119161
132.200820 5.728840 132.368180 177.832122 136.957139 13.947727 117.246119
133.158121 19.686558 134.432008 178.837639 137.594103 13.941642 117.372773
134.115776 33.757378 136.479210 179.837626 138.231027 13.932260 117.499110
135.073805 47.920171 138.507752 180.831940 138.867924 13.919581 117.625119
136.032218 62.147478 140.515983 181.820422 139.504800 13.903601 117.750782
136.991017 76.400842 142.502595 182.802900 140.141657 13.884320 117.876078
137.950196 90.628619 144.466581 183.779187 140.778491 13.861733 118.000982
138.909746 104.767706 146.407193 184.749076 141.415295 13.835840 118.125469
139.869651 118.749448 148.323903 185.712349 142.052062 13.806642 118.249511
140.829897 132.508410 150.216370 186.668771 142.688783 13.774147 118.373086
141.790472 145.991671 152.084404 187.618096 143.325454 13.738369 118.496170
142.751366 159.166208 153.927939 188.560065 143.962074 13.699327 118.618746
143.712574 172.022874 155.747003 189.494406 144.598640 13.657045 118.740797
144.674092 184.576781 157.541702 190.420836 145.235153 13.611551 118.862309
145.635921 196.864888 159.312188 191.339059 145.871614 13.562874 118.983267
146.598062 208.941942 161.058654 192.248765 146.508030 13.511045 119.103656
147.560518 220.875799 162.781308 193.149632 147.144410 13.456097 119.223460
148.523290 232.742738 164.480370 194.041322 147.780764 13.398060 119.342662
149.486385 244.622961 166.156055 194.923485 148.417094 13.336968 119.461245
150.449807 256.596230 167.808565 195.795753 149.053399 13.272853 119.579190
151.413562 268.737428 169.438087 196.657745 149.689681 13.205752 119.696478
152.377658 281.111914 171.044776 197.509065 150.325941 13.135697 119.813089
153.342105 293.770739 172.628760 198.349300 150.962182 13.062726 119.929002
154.306913 306.746110 174.190126 199.178024 151.598407 12.986875 120.044197
155.272099 320.047871 175.728922 199.994799 152.234624 12.908184 120.158655
156.237683 333.661946 177.245151 200.799176 152.870839 12.826693 120.272358
157.203689 347.551597 178.738765 201.590696 153.507067 12.742449 120.385290
158.170148 1.661728 180.209662 202.368890 154.143322 12.655500 120.497440
159.137089 15.925610 181.657677 203.133280 154.779622 12.565900 120.608796
160.104543 30.272637 183.082574 203.883370 155.415984 12.473703 120.719347
161.072536 44.635354 184.484039 204.618645 156.052423 12.378966 120.829081
162.041087 58.954406 185.861665 205.338562 156.688947 12.281742 120.937980
163.010204 73.180771 187.214947 206.042548 157.325562 12.182089 121.046023
163.979891 87.275552 188.543271 206.729999 157.962264 12.080060 121.153184
164.950142 101.208221 189.845907 207.400272 158.599051 11.975716 121.259439
165.920949 114.954423 191.122000 208.052692 159.235915 11.869118 121.364759
166.892301 128.494313 192.370557 208.686549 159.872850 11.760333 121.469120
167.864187 141.811989 193.590438 209.301094 160.509853 11.649436 121.572499
168.836597 154.896143 194.780340 209.895547 161.146919 11.536505 121.674875
169.809521 167.741630 195.938782 210.469090 161.784049 11.421626 121.776232
170.782950 180.351452 197.064087 211.020870 162.421243 11.304886 121.876552
171.756878 192.738618 198.154364 211.550004 163.058502 11.186377 121.975821
172.731299 204.927457 199.207483 212.055571 163.695829 11.066192 122.074022
173.706206 216.954160 200.221054 212.536623 164.333223 10.944422 122.171140
174.681595 228.866479 201.192404 212.992183 164.970686 10.821162 122.267158
175.657459 240.722662 202.118552 213.421248 165.608219 10.696505 122.362057
176.633796 252.589692 202.996179 213.822792 166.245822 10.570544 122.455819
177.610600 264.540848 203.821606 214.195773 166.883495 10.443373 122.548424
178.587871 276.652496 204.590768 214.539134 167.521237 10.315083 122.639853
179.565606 288.999935 205.299192 214.851811 168.159050 10.185769 122.730085
180.543807 301.652077 205.941980 215.132743 168.796934 10.055524 122.819099
181.522478 314.664854 206.513803 215.380877 169.434893 9.924442 122.906878
182.501626 328.073632 207.008908 215.595184 170.072930 9.792617 122.993401
183.481265 341.885490 207.421143 215.774674 170.711056 9.660145 123.078653
184.461416 356.073094 207.744008 215.918407 171.349282 9.527125 123.162620
185.442106 10.572465 207.970749 216.025513 171.987624 9.393658 123.245292
186.423364 25.286863 208.094483 216.095203 172.626102 9.259846 123.326660
187.405220 40.097602 208.108401 216.126779 173.264731 9.125791 123.406712
188.387699 54.880136 208.006030 216.119645 173.903526 8.991593 123.485435
189.370819 69.521340 207.781598 216.073316 174.542494 8.857349 123.562808
190.354587 83.933190 207.430494 215.987431 175.181633 8.723153 123.638809
191.339005 98.059571 206.949845 215.861770 175.820943 8.589100 123.713411
192.324068 111.875779 206.339183 215.696276 176.460416 8.455287 123.786588
193.309771 125.382692 205.601176 215.491070 177.100047 8.321814 123.858317
194.296105 138.598527 204.742372 215.246482 177.739833 8.188785 123.928575
195.283061 151.550732 203.773862 214.963066 178.379771 8.056305 123.997343
196.270629 164.269601 202.711742 214.641624 179.019858 7.924484 124.064606
197.258800 176.784287 201.577263 214.283226 179.660094 7.793432 124.130349
198.247563 189.121218 200.396537 213.889227 180.300480 7.663258 124.194558
199.236907 201.304533 199.199733 213.461278 180.941014 7.534071 124.257219
200.226820 213.357972 198.019781 213.001341 181.581696 7.405977 124.318320
201.217289 225.307538 196.890679 212.511687 182.222524 7.279081 124.377847
202.208302 237.184304 195.845586 211.994898 182.863497 7.153484 124.435783
203.199845 249.026830 194.914962 211.453857 183.504611 7.029282 124.492115
204.191904 260.882778 194.124972 210.891734 184.145864 6.906572 124.546827
205.184468 272.809481 193.496341 210.311956 184.787253 6.785444 124.599901
206.177524 284.873279 193.043737 209.718184 185.428776 6.665986 124.651322
207.171063 297.147406 192.775700 209.114268 186.070430 6.548286 124.701074
208.165075 309.708111 192.695000 208.504210 186.712214 6.432425 124.749143
209.159555 322.628600 192.799341 207.892114 187.354131 6.318485 124.795513
210.154503 335.970374 193.082243 207.282137 187.996183 6.206546 124.840173
211.149922 349.771970 193.534014 206.678439 188.638378 6.096686 124.883115
212.145826 4.036174 194.142686 206.085133 189.280729 5.988983 124.924330
213.142234 18.718574 194.894883 205.506227 189.923251 5.883514 124.963815
214.139168 33.722221 195.776551 204.945575 190.565963 5.780355 125.001568
215.136656 48.903539 196.773557 204.406819 191.208881 5.679577 125.037583
216.134717 64.091598 197.872141 203.893338 191.852015 5.581247 125.071850
217.133367 79.116687 199.059250 203.408207 192.495371 5.485424 125.104354
218.132613 93.838716 200.322753 202.954170 193.138948 5.392166 125.135075
219.132457 108.165819 201.651572 202.533622 193.782740 5.301527 125.163994
220.132896 122.058917 203.035734 202.148610 194.426743 5.213564 125.191093
221.133925 135.524518 204.466376 201.800842 195.070951 5.128336 125.216357
222.135540 148.601415 205.935701 201.491693 195.715363 5.045904 125.239777
223.137731 161.346509 207.436908 201.222230 196.359977 4.966327 125.261343
224.140491 173.822926 208.964116 200.993226 197.004791 4.889666 125.281052
225.143808 186.091537 210.512275 200.805188 197.649804 4.815979 125.298899
226.147670 198.205886 212.077070 200.658376 198.295014 4.745321 125.314880
227.152062 210.210050 213.654843 200.552831 198.940420 4.677744 125.328994
228.156969 222.138893 215.242504 200.488396 199.586017 4.613295 125.341236
229.162372 234.020183 216.837465 200.464745 200.231802 4.552019 125.351605
230.168250 245.878016 218.437564 200.481401 200.877769 4.493955 125.360095
231.174585 257.736900 220.041013 200.537763 201.523914 4.439139 125.366704
232.181354 269.625865 221.646344 200.633123 202.170228 4.387601 125.371429
233.188537 281.581933 223.252362 200.766688 202.816708 4.339370 125.374266
234.196114 293.652438 224.858105 200.937597 203.463347 4.294470 125.375212
235.204065 305.895714 226.462814 201.144932 204.110141 4.252921 125.374267
236.212374 318.379762 228.065900 201.387742 204.757088 4.214744 125.371431
237.221026 331.178389 229.666921 201.665046 205.404187 4.179955 125.366705
238.230013 344.364197 231.265562 201.975851 206.051443 4.148569 125.360096
239.239330 357.997829 232.861614 202.319162 206.698860 4.120601 125.351611
240.248978 12.113484 234.454962 202.693986 207.346451 4.096066 125.341260
241.258967 26.702363 236.045569 203.099340 207.994229 4.074976 125.329056
242.269310 41.698482 237.633466 203.534254 208.642211 4.057343 125.315013
243.280024 56.974026 239.218733 203.997763 209.290411 4.043173 125.299142
244.291123 72.351005 240.801493 204.488911 209.938838 4.032467 125.281447
245.302617 87.630058 242.381900 205.006737 210.587496 4.025222 125.261930
246.314513 102.627756 243.960134 205.550287 211.236382 4.021429 125.240588
247.326814 117.208258 245.536396 206.118612 211.885493 4.021084 125.217419
248.339520 131.298673 247.110909 206.710776 212.534823 4.024181 125.192426
249.352631 144.886922 248.683916 207.325862 213.184371 4.030723 125.165617
250.366145 158.008217 250.255686 207.962978 213.834136 4.040710 125.137003
251.380056 170.727829 251.826454 208.621257 214.484115 4.054147 125.106599
252.394357 183.125410 253.396455 209.299861 215.134308 4.071034 125.074423
253.409038 195.283037 254.965962 209.997979 215.784712 4.091373 125.040491
254.424084 207.277134 256.535237 210.714833 216.435324 4.115160 125.004824
255.439480 219.173676 258.104528 211.449671 217.086139 4.142391 124.967440
256.455207 231.025985 259.674072 212.201774 217.737152 4.173058 124.928358
257.471243 242.874667 261.244091 212.970447 218.388355 4.207150 124.887598
258.487567 254.749368 262.814793 213.755028 219.039741 4.244653 124.845180
259.504152 266.672054 264.386362 214.554880 219.691300 4.285551 124.801123
260.520972 278.661382 265.958961 215.369396 220.343023 4.329823 124.755448
261.538000 290.737516 267.532720 216.197995 220.994902 4.377448 124.708175
262.555211 302.926640 269.107739 217.040125 221.646929 4.428404 124.659329
263.572579 315.264325 270.684077 217.895261 222.299098 4.482666 124.608932
264.590081 327.797036 272.261748 218.762905 222.951403 4.540210 124.557012
265.607698 340.581078 273.840713 219.642587 223.603845 4.601010 124.503597
266.625412 353.678394 275.420871 220.533864 224.256426 4.665042 124.448721
267.643214 7.148609 277.002048 221.436317 224.909151 4.732283 124.392416
268.661096 21.037057 278.583988 222.349554 225.562031 4.802709 124.334721
269.679057 35.359496 280.166332 223.273208 226.215076 4.876295 124.275672
270.697100 50.086276 281.748604 224.206929 226.868301 4.953017 124.215309
271.715231 65.131448 283.330189 225.150383 227.521716 5.032845 124.153663
272.733454 80.353862 284.910306 226.103246 228.175329 5.115746 124.090765
273.751776 95.574764 286.487985 227.065200 228.829142 5.201684 124.026640
274.770199 110.608981 288.062033 228.035932 229.483153 5.290620 123.961310
275.788729 125.298934 289.630998 229.015133 230.137361 5.382521 123.894801
276.807372 139.538970 291.193134 230.002500 230.791763 5.477355 123.827141
277.826131 153.283569 292.746346 230.997738 231.446359 5.575098 123.758367
278.845012 166.541297 294.288135 232.000560 232.101149 5.675728 123.688516
279.864013 179.360981 295.815534 233.010687 232.756134 5.779223 123.617630
280.883131 191.816330 297.325035 234.027847 233.411310 5.885562 123.545754
281.902358 203.992640 298.812509 235.051778 234.066675 5.994722 123.472929
282.921684 215.976772 300.273122 236.082225 234.722222 6.106678 123.399199
283.941093 227.850199 301.701246 237.118942 235.377947 6.221403 123.324607
284.960569 239.684499 303.090358 238.161691 236.033839 6.338869 123.249198
285.980090 251.538763 304.432952 239.210242 236.689889 6.459045 123.173013
286.999633 263.458621 305.720452 240.264373 237.346087 6.581899 123.096095
288.019175 275.476835 306.943143 241.323871 238.002420 6.707397 123.018488
289.038686 287.615416 308.090130 242.388531 238.658877 6.835504 122.940233
290.058140 299.889111 309.149349 243.458154 239.315445 6.966183 122.861376
291.077508 312.309781 310.107635 244.532555 239.972114 7.099398 122.781960
292.096762 324.890935 310.950897 245.611557 240.628876 7.235113 122.702032
293.115877 337.651410 311.664394 246.694994 241.285725 7.373293 122.621640
294.134830 350.617232 312.233173 247.782714 241.942659 7.513903 122.540835
295.153602 3.820780 312.642672 248.874573 242.599679 7.656911 122.459670
296.172179 17.296693 312.879508 249.970440 243.256791 7.802284 122.378198
297.190547 31.074350 312.932453 251.070196 243.914002 7.949992 122.296473
298.208700 45.167492 312.793554 252.173730 244.571321 8.100002 122.214549
299.226632 59.562664 312.459339 253.280935 245.228759 8.252281 122.132477
300.244339 74.209687 311.931982 254.391712 245.886322 8.406791 122.050302
301.261818 89.018398 311.220273 255.505963 246.544014 8.563493 121.968066
302.279070 103.865284 310.340191 256.623592 247.201839 8.722344 121.885807
303.296096 118.610314 309.314908 257.744503 247.859795 8.883306 121.803563
304.312904 133.119622 308.174086 258.868602 248.517883 9.046341 121.721371
305.329501 147.286696 306.952438 259.995798 249.176105 9.211416 121.639275
306.345900 161.045772 305.687704 261.126000 249.834461 9.378505 121.557320
307.362111 174.375218 304.418262 262.259118 250.492954 9.547585 121.475557
308.378142 187.292808 303.180752 263.395061 251.151585 9.718632 121.394037
309.393996 199.846622 302.008021 264.533737 251.810350 9.891623 121.312810
310.409672 212.104909 300.927645 265.675054 252.469246 10.066533 121.231926
311.425163 224.146961 299.961140 266.818919 253.128263 10.243337 121.151435
312.440462 236.055694 299.123823 267.965242 253.787393 10.422005 121.071383
313.455555 247.911930 298.425205 269.113930 254.446625 10.602509 120.991816
314.470426 259.790031 297.869729 270.264896 255.105946 10.784817 120.912780
315.485059 271.754585 297.457690 271.418049 255.765341 10.968897 120.834319
316.499432 283.858024 297.186181 272.573305 256.424796 11.154716 120.756476
317.513522 296.139227 297.049984 273.730577 257.084296 11.342240 120.679294
318.527306 308.623318 297.042333 274.889784 257.743824 11.531436 120.602815
319.540757 321.322811 297.155541 276.050848 258.403368 11.722269 120.527083
320.553852 334.240044 297.381487 277.213693 259.062915 11.914706 120.452140
321.566564 347.370504 297.711980 278.378254 259.722456 12.108716 120.378033
322.578874 0.706279 298.139009 279.544467 260.381989 12.304270 120.304808
323.590762 14.238680 298.654918 280.712280 261.041512 12.501339 120.232511
324.602211 27.959180 299.252509 281.881644 261.701029 12.699896 120.161191
325.613207 41.858172 299.925099 283.052516 262.360543 12.899911 120.090890
326.623738 55.921647 300.666546 284.224858 263.020060 13.101356 120.021650
327.633793 70.126597 301.471239 285.398632 263.679585 13.304198 119.953507
328.643363 84.436558 302.334090 286.573804 264.339121 13.508403 119.886494
329.652442 98.799077 303.250500 287.750341 264.998670 13.713934 119.820638
330.661025 113.146639 304.216333 288.928210 265.658233 13.920755 119.755965
331.669117 127.401729 305.227880 290.107383 266.317810 14.128833 119.692500
332.676724 141.485290 306.281825 291.287834 266.977405 14.338137 119.630268
333.683860 155.326611 307.375210 292.469538 267.637019 14.548642 119.569301
334.690540 168.872218 308.505400 293.652472 268.296657 14.760328 119.509629
335.696782 182.091844 309.670054 294.836613 268.956319 14.973175 119.451286
336.702601 194.980720 310.867091 296.021934 269.616007 15.187165 119.394307
337.708007 207.558543 312.094666 297.208407 270.275717 15.402279 119.338724
338.713007 219.866115 313.351146 298.395999 270.935440 15.618497 119.284568
339.717605 231.960779 314.635088 299.584674 271.595166 15.835796 119.231867
340.721798 243.911543 315.945224 300.774394 272.254882 16.054152 119.180647
341.725583 255.794357 317.280441 301.965122 272.914572 16.273540 119.130934
342.728951 267.687716 318.639768 303.156817 273.574219 16.493933 119.082751
343.731894 279.668505 320.022363 304.349439 274.233805 16.715304 119.036120
344.734399 291.807926 321.427501 305.542946 274.893310 16.937626 118.991063
345.736452 304.167401 322.854562 306.737296 275.552713 17.160869 118.947599
346.738037 316.794499 324.303022 307.932450 276.211994 17.385006 118.905748
347.739136 329.719206 325.772448 309.128367 276.871134 17.610009 118.865531
348.739731 342.951085 327.262488 310.325009 277.530114 17.835851 118.826968
349.739802 356.478073 328.772866 311.522341 278.188922 18.062509 118.790082
350.739334 10.267594 330.303374 312.720333 278.847546 18.289958 118.754896
351.738309 24.270263 331.853872 313.918958 279.505982 18.518178 118.721433
352.736711 38.425822 333.424274 315.118194 280.164226 18.747145 118.689714
353.734523 52.670204 335.014550 316.318018 280.822277 18.976835 118.659757
354.731732 66.942162 336.624713 317.518412 281.480133 19.207222 118.631573
355.728321 81.188015 338.254820 318.719358 282.137791 19.438276 118.605171
356.724279 95.363694 339.904966 319.920837 282.795250 19.669964 118.580554
357.719599 109.434178 341.575279 321.122836 283.452506 19.902258 118.557723
358.714278 123.371202 343.265920 322.325343 284.109559 20.135126 118.536680
359.708320 137.150495 344.977074 323.528352 284.766408 20.368544 118.517425
0.701736 150.749727 346.708947 324.731859 285.423055 20.602488 118.499964
1.694542 164.147954 348.461758 325.935862 286.079501 20.836942 118.484304
2.686756 177.326776 350.235726 327.140364 286.735748 21.071888 118.470451
3.678400 190.272870 352.031067 328.345362 287.391795 21.307313 118.458415
4.669494 202.981176 353.847974 329.550857 288.047637 21.543202 118.448205
5.660056 215.457908 355.686607 330.756842 288.703266 21.779541 118.439828
6.650099 227.722682 357.547076 331.963310 289.358669 22.016312 118.433289
7.639635 239.809402 359.429427 333.170247 290.013829 22.253497 118.428590
8.628670 251.765850 1.333616 334.377641 290.668727 22.491075 118.425734
9.617208 263.652172 3.259492 335.585472 291.323338 22.729024 118.424720
10.605253 275.538498 5.206768 336.793724 291.977638 22.967322 118.425548
11.592802 287.501841 7.174986 338.002377 292.631600 23.205946 118.428215
12.579854 299.622258 9.163491 339.211409 293.285196 23.444872 118.432719
13.566406 311.978081 11.171384 340.420800 293.938396 23.684076 118.439058
14.552451 324.639958 13.197486 341.630527 294.591170 23.923535 118.447229
15.537982 337.663583 15.240303 342.840569 295.243489 24.163227 118.457230
16.522990 351.081449 17.297979 344.050905 295.895324 24.403130 118.469062
17.507467 4.894747 19.368179 345.261515 296.546650 24.643226 118.482725
18.491402 19.067608 21.448210 346.472382 297.197446 24.883495 118.498222
19.474781 33.526510 23.534881 347.683489 297.847692 25.123921 118.515555
20.457591 48.167156 25.624507 348.894821 298.497372 25.364483 118.534722
21.439815 62.868818 27.712926 350.106360 299.146472 25.605160 118.555720
22.421432 77.512870 29.795516 351.318090 299.794977 25.845924 118.578537
23.402427 91.999971 31.867252 352.529995 300.442873 26.086749 118.603157
24.382783 106.260892 33.922780 353.742063 301.090147 26.327604 118.629562
25.362494 120.258932 35.956513 354.954283 301.736788 26.568461 118.657736
26.341558 133.985245 37.962743 356.166652 302.382788 26.809274 118.687663
27.319983 147.450225 39.935761 357.379173 303.028141 27.049993 118.719329
28.297781 160.674222 41.869977 358.591850 303.672842 27.290691 118.752724
29.274970 173.679852 43.760027 359.804693 304.316884 27.531347 118.787840
30.251573 186.487083 45.600868 1.017710 304.960261 27.771921 118.824669
31.227610 199.111345 47.387840 2.230911 305.602960 28.012394 118.863205
32.203105 211.564335 49.116717 3.444304 306.244968 28.252755 118.903438
33.178080 223.856791 50.783717 4.657894 306.886262 28.492991 118.945361
34.152551 236.002292 52.385497 5.871685 307.526819 28.733084 118.988962
35.126537 248.021151 53.919131 7.085676 308.166608 28.973019 119.034229
36.100051 259.943607 55.382064 8.299865 308.805595 29.212777 119.081148
37.073104 271.811858 56.772071 9.514248 309.443742 29.452336 119.129707
38.045707 283.680716 58.087206 10.728820 310.081008 29.691676 119.179888
39.017868 295.616889 59.325746 11.943574 310.717351 29.930777 119.231679
39.989593 307.696859 60.486156 13.158501 311.352725 30.169615 119.285064
40.960890 320.003230 61.567043 14.373596 311.987082 30.408170 119.340029
41.931761 332.619144 62.567135 15.588849 312.620376 30.646422 119.396560
42.902212 345.620290 63.485255 16.804252 313.252555 30.884350 119.454646
43.872243 359.064156 64.320319 18.019797 313.883572 31.121935 119.514277
44.841856 12.977040 65.071337 19.235477 314.513379 31.359160 119.575443
45.811049 27.341018 65.737428 20.451284 315.141930 31.596009 119.638137
46.779814 42.085281 66.317844 21.667210 315.769182 31.832465 119.702352
47.748140 57.087474 66.812009 22.883242 316.395091 32.068507 119.768074
48.716010 72.188743 67.219566 24.099367 317.019619 32.304112 119.835288
49.683402 87.220425 67.540444 25.315566 317.642723 32.539250 119.903970
50.650295 102.033782 67.774935 26.531824 318.264367 32.773891 119.974095
51.616670 116.522237 67.923776 27.748127 318.884517 33.008006 120.045636
52.582521 130.629904 67.988243 28.964471 319.503144 33.241569 120.118568
53.547845 144.347153 67.970238 30.180855 320.120223 33.474558 120.192870
54.512652 157.698440 67.872374 31.397286 320.735731 33.706957 120.268526
55.476956 170.728102 67.698051 32.613775 321.349643 33.938750 120.345520
56.440775 183.487900 67.451514 33.830336 321.961933 34.169926 120.423839
57.404130 196.028002 67.137896 35.046982 322.572571 34.400471 120.503469
58.367045 208.391654 66.763235 36.263728 323.181524 34.630374 120.584398
59.329541 220.613198 66.334456 37.480586 323.788749 34.859619 120.666611
60.291640 232.718812 65.859317 38.697566 324.394202 35.088190 120.750093
61.253362 244.729273 65.346328 39.914679 324.997831 35.316071 120.834827
62.214727 256.663965 64.804622 41.131932 325.599576 35.543241 120.920794
63.175753 268.545292 64.243800 42.349330 326.199376 35.769681 121.007977
64.136456 280.402750 63.673750 43.566879 326.797163 35.995368 121.096357
65.096852 292.276051 63.104446 44.784582 327.392863 36.220282 121.185914
66.056957 304.216889 62.545748 46.002442 327.986401 36.444398 121.276631
67.016783 316.289103 62.007200 47.220461 328.577697 36.667696 121.368488
67.976346 328.566987 61.497851 48.438644 329.166668 36.890153 121.461469
68.935658 341.131389 61.026094 49.656992 329.753228 37.111748 121.555559
69.894733 354.063005 60.599547 50.875508 330.337290 37.332460 121.650744
70.853581 7.432242 60.224964 52.094196 330.918765 37.552271 121.747011
71.812212 21.285474 59.908179 53.313058 331.497560 37.771162 121.844349
72.770632 35.628954 59.654098 54.532096 332.073585 37.989114 121.942749
73.728841 50.414289 59.466706 55.751308 332.646749 38.206107 122.042197
74.686832 65.532042 59.349116 56.970686 333.216958 38.422117 122.142679
75.644589 80.820241 59.303633 58.190219 333.784123 38.637116 122.244173
76.602088 96.089552 59.331833 59.409888 334.348154 38.851071 122.346652
77.559306 111.158157 59.434659 60.629676 334.908966 39.063947 122.450088
78.516224 125.883331 59.612515 61.849570 335.466484 39.275712 122.554452
79.472830 140.178904 59.865358 63.069565 336.020637 39.486340 122.659719
80.429123 154.016052 60.192780 64.289661 336.571359 39.695809 122.765871
81.385111 167.412276 60.594089 65.509867 337.118587 39.904101 122.872890
82.340806 180.415688 61.068370 66.730195 337.662253 40.111203 122.980763
83.296225 193.090011 61.614550 67.950658 338.202287 40.317097 123.089475
84.251386 205.502855 62.231451 69.171270 338.738610 40.521770 123.199013
85.206310 217.717824 62.917835 70.392045 339.271137 40.725203 123.309363
86.161017 229.790068 63.672441 71.612995 339.799776 40.927378 123.420507
87.115527 241.764662 64.494023 72.834132 340.324429 41.128276 123.532430
88.069858 253.677215 65.381370 74.055466 340.844986 41.327873 123.645113
89.024032 265.556198 66.333332 75.277007 341.361333 41.526147 123.758536
89.978066 277.426431 67.348826 76.498762 341.873348 41.723074 123.872682
90.931980 289.313152 68.426851 77.720741 342.380902 41.918628 123.987530
91.885793 301.245998 69.566489 78.942950 342.883860 42.112783 124.103062
92.839523 313.262311 70.766900 80.165398 343.382078 42.305514 124.219259
93.793191 325.409204 72.027319 81.388091 343.875408 42.496794 124.336104
94.746816 337.743918 73.347038 82.611039 344.363698 42.686600 124.453580
95.700418 350.331995 74.725391 83.834249 344.846788 42.874907 124.571675
96.654015 3.242743 76.161728 85.057732 345.324515 43.061691 124.690374
97.607628 16.541403 77.655381 86.281495 345.796712 43.246931 124.809666
98.561271 30.277720 79.205632 87.505548 346.263204 43.430602 124.929540
99.514956 44.471553 80.811661 88.729894 346.723818 43.612681 125.049986
100.468690 59.098087 82.472503 89.954535 347.178375 43.793142 125.170989
101.422469 74.077741 84.186986 91.179466 347.626693 43.971954 125.292532
102.376279 89.277162 85.953682 92.404673 348.068594 44.149082 125.414591
103.330100 104.525344 87.770847 93.630139 348.503901 44.324487 125.537139
104.283909 119.642270 89.636379 94.855843 348.932447 44.498130 125.660148
105.237685 134.470501 91.547771 96.081771 349.354073 44.669976 125.783590
106.191415 148.898498 93.502087 97.307912 349.768633 44.839997 125.907443
107.145095 162.869578 95.495947 98.534264 350.175984 45.008167 126.031691
108.098728 176.377696 97.525529 99.760830 350.575987 45.174467 126.156318
109.052324 189.455562 99.586601 100.987617 350.968497 45.338879 126.281313
110.005895 202.160726 101.674578 102.214631 351.353363 45.501382 126.406661
110.959453 214.563183 103.784598 103.441881 351.730425 45.661956 126.532349
111.913015 226.735923 105.911631 104.669374 352.099515 45.820578 126.658361
112.866596 238.748489 108.050586 105.897115 352.460457 45.977225 126.784681
113.820212 250.663100 110.196431 107.125112 352.813063 46.131871 126.911291
114.773879 262.532857 112.344303 108.353368 353.157142 46.284488 127.038173
115.727615 274.401599 114.489615 109.581888 353.492492 46.435049 127.165307
116.681436 286.305125 116.628134 110.810678 353.818901 46.583524 127.292676
117.635362 298.273468 118.756017 112.039741 354.136155 46.729884 127.420259
118.589412 310.333855 120.869861 113.269084 354.444029 46.874098 127.548039
119.543607 322.513873 122.966735 114.498712 354.742291 47.016138 127.675997
120.497969 334.844275 125.044150 115.728632 355.030706 47.155975 127.804119
121.452522 347.360799 127.100037 116.958852 355.309031 47.293579 127.932390
122.407290 0.104383 129.132723 118.189382 355.577022 47.428924 128.060796
123.362297 13.119193 131.140885 119.420231 355.834428 47.561984 128.189328
124.317565 26.448013 133.123511 120.651408 356.081000 47.692731 128.317973
125.273115 40.124808 135.079855 121.882919 356.316485 47.821138 128.446721
126.228961 54.164902 137.009391 123.114770 356.540632 47.947175 128.575563
127.185113 68.554318 138.911778 124.346958 356.753195 48.070810 128.704485
128.141568 83.241234 140.786815 125.579476 356.953933 48.192007 128.833472
129.098318 98.133486 142.634413 126.812309 357.142614 48.310726 128.962311
130.055345 113.105362 144.454569 128.045437 357.319026 48.426924 129.091250
131.012630 128.013862 146.247344 129.278841 357.482976 48.540563 129.220233
131.970154 142.720407 148.012841 130.512500 357.634298 48.651606 129.349150
132.927902 157.111296 149.751196 131.746402 357.772849 48.760025 129.477987
133.885869 171.111110 151.462562 132.980538 357.898506 48.865795 129.606733
134.844052 184.686851 153.147091 134.214904 358.011161 48.968896 129.735376
135.802454 197.844263 154.804924 135.449498 358.110716 49.069309 129.863903
136.761080 210.619622 156.436181 136.684317 358.197078 49.167013 129.992300
137.719936 223.070148 158.040950 137.919357 358.270161 49.261986 130.120554
138.679030 235.265123 159.619278 139.154612 358.329886 49.354204 130.248646
139.638371 247.278618 161.171169 140.390079 358.376180 49.443644 130.376560
140.597969 259.184013 162.696572 141.625755 358.408981 49.530278 130.504278
141.557835 271.050090 164.195378 142.861638 358.428239 49.614081 130.631779
142.517980 282.938416 165.667414 144.097726 358.433916 49.695026 130.759045
143.478419 294.901791 167.112437 145.334018 358.425986 49.773084 130.886055
144.439166 306.983629 168.530127 146.570512 358.404443 49.848229 131.012791
145.400239 319.218187 169.920085 147.807208 358.369293 49.920434 131.139234
146.361658 331.631538 171.281819 149.044111 358.320565 49.989674 131.265368
147.323446 344.243115 172.614747 150.281222 358.258305 50.055924 131.391177
148.285627 357.067496 173.918180 151.518550 358.182585 50.119162 131.516647
149.248228 10.115974 175.191317 152.756102 358.093500 50.179365 131.641766
150.211276 23.397382 176.433235 153.993887 357.991176 50.236512 131.766523
151.174794 36.917690 177.642874 155.231913 357.875768 50.290583 131.890905
152.138805 50.678044 178.819026 156.470185 357.747470 50.341554 132.014899
153.103323 64.671317 179.960319 157.708705 357.606510 50.389402 132.138489
154.068357 78.877699 181.065201 158.947469 357.453162 50.434097 132.261656
155.033906 93.260471 182.131928 160.186469 357.287745 50.475612 132.384374
155.999965 107.763489 183.158544 161.425690 357.110632 50.513915 132.506618
156.966519 122.311955 184.142865 162.665114 356.922248 50.548977 132.628361
157.933554 136.817361 185.082469 163.904722 356.723079 50.580772 132.749576
158.901054 151.186284 185.974672 165.144498 356.513668 50.609281 132.870240
159.869006 165.331327 186.816522 166.384427 356.294609 50.634490 132.990334
160.837401 179.181686 187.604777 167.624498 356.066541 50.656391 133.109843
161.806232 192.691014 188.335893 168.864702 355.830139 50.674981 133.228754
162.775494 205.841202 189.006013 170.105029 355.586106 50.690256 133.347051
163.745184 218.642063 189.610965 171.345470 355.335164 50.702213 133.464719
164.715299 231.127868 190.146267 172.586015 355.078050 50.710848 133.581741
165.685838 243.352115 190.607139 173.826656 354.815516 50.716158 133.698099
166.656802 255.381750 190.988542 175.067381 354.548324 50.718136 133.813772
167.628191 267.291645 191.285229 176.308183 354.277244 50.716779 133.928741
168.600009 279.159693 191.491830 177.549053 354.003056 50.712083 134.042984
169.572261 291.062514 191.602965 178.789983 353.726539 50.704046 134.156483
170.544953 303.071630 191.613414 180.030966 353.448476 50.692665 134.269215
171.518095 315.249937 191.518331 181.271999 353.169647 50.677941 134.381162
172.491699 327.648417 191.313516 182.513078 352.890826 50.659876 134.492305
173.465781 340.303211 190.995765 183.754205 352.612778 50.638473 134.602628
174.440361 353.233399 190.563276 184.995384 352.336260 50.613740 134.712114
175.415462 6.439988 190.016114 186.236622 352.062016 50.585686 134.820752
176.391110 19.906642 189.356719 187.477928 351.790778 50.554324 134.928528
177.367332 33.602410 188.590410 188.719314 351.523264 50.519665 135.035431
178.344153 47.486223 187.725851 189.960789 351.260180 50.481723 135.141446
179.321591 61.512322 186.775402 191.202361 351.002221 50.440509 135.246559
180.299661 75.635296 185.755282 192.444032 350.750066 50.396034 135.350748
181.278369 89.813453 184.685489 193.685801 350.504383 50.348308 135.453989
182.257716 104.009744 183.589405 194.927662 350.265827 50.297341 135.556256
183.237695 118.190293 182.493083 196.169605 350.035040 50.243146 135.657522
184.218297 132.321469 181.424244 197.411621 349.812648 50.185740 135.757760
185.199510 146.366910 180.411059 198.653698 349.599259 50.125148 135.856946
186.181323 160.286008 179.480850 199.895827 349.395457 50.061401 135.955060
187.163723 174.034890 178.658830 201.138000 349.201797 49.994537 136.052083
188.146700 187.570112 177.967027 202.380209 349.018799 49.924600 136.148000
189.130243 200.854295 177.423482 203.622447 348.846937 49.851637 136.242798
190.114339 213.862232 177.041756 204.864703 348.686641 49.775698 136.336459
191.098977 226.585892 176.830774 206.106967 348.538289 49.696832 136.428968
192.084145 239.037200 176.794942 207.349228 348.402209 49.615090 136.520306
193.069833 251.248284 176.934491 208.591473 348.278680 49.530524 136.610454
194.056031 263.269602 177.245980 209.833691 348.167937 49.443186 136.699390
195.042730 275.166646 177.722889 211.075870 348.070170 49.353129 136.787095
196.029925 287.015920 178.356252 212.318000 347.985527 49.260409 136.873548
197.017612 298.900571 179.135288 213.560072 347.914122 49.165084 136.958729
198.005788 310.905735 180.047996 214.802078 347.856028 49.067213 137.042619
198.994454 323.113402 181.081691 216.044013 347.811289 48.966860 137.125198
199.983616 335.596504 182.223477 217.285873 347.779915 48.864089 137.206451
200.973282 348.412123 183.460633 218.527659 347.761889 48.758969 137.286363
201.963465 1.594166 184.780917 219.769374 347.757168 48.651572 137.364919
202.954183 15.146670 186.172802 221.011028 347.765686 48.541972 137.442110
203.945459 29.039728 187.625619 222.252630 347.787359 48.430245 137.517924
204.937317 43.210427 189.129652 223.494195 347.822087 48.316469 137.592351
205.929777 57.570338 190.676172 224.735733 347.869761 48.200721 137.665377
206.922857 72.018882 192.257425 225.977256 347.930262 48.083074 137.736985
207.916569 86.459222 193.866603 227.218767 348.003464 47.963603 137.807153
208.910917 100.811912 195.497781 228.460268 348.089242 47.842382 137.875855
209.905901 115.022424 197.145850 229.701758 348.187469 47.719485 137.943067
210.901514 129.061404 198.806446 230.943236 348.298019 47.594994 138.008763
211.897752 142.919111 200.475865 232.184699 348.420768 47.468995 138.072922
212.894605 156.596961 202.150997 233.426145 348.555589 47.341583 138.135524
213.892064 170.099118 203.829244 234.667572 348.702350 47.212857 138.196556
214.890117 183.426307 205.508457 235.908979 348.860915 47.082920 138.256002
215.888752 196.573063 207.186876 237.150363 349.031137 46.951881 138.313852
216.887954 209.528621 208.863070 238.391716 349.212857 46.819847 138.370094
217.887706 222.280772 210.535893 239.633032 349.405906 46.686928 138.424714
218.887989 234.821367 212.204438 240.874298 349.610098 46.553231 138.477699
219.888785 247.151928 213.868004 242.115503 349.825239 46.418865 138.529034
220.890072 259.288034 215.526065 243.356632 350.051120 46.283935 138.578703
221.891833 271.261768 217.178238 244.597670 350.287528 46.148546 138.626690
222.894051 283.122118 218.824268 245.838603 350.534240 46.012805 138.672978
223.896709 294.933664 220.464003 247.079418 350.791030 45.876815 138.717554
224.899794 306.773966 222.097377 248.320100 351.057669 45.740684 138.760403
225.903296 318.729903 223.724401 249.560640 351.333926 45.604517 138.801513
226.907207 330.892871 225.345143 250.801028 351.619568 45.468420 138.840872
227.911521 343.352459 226.959718 252.041255 351.914364 45.332499 138.878470
228.916239 356.188073 228.568243 253.281318 352.218080 45.196863 138.914302
229.921366 9.458275 230.171318 254.521215 352.530488 45.061617 138.948361
230.926910 23.188572 231.768458 255.760948 352.851360 44.926871 138.980645
231.932886 37.360106 233.360370 257.000522 353.180472 44.792730 139.011151
232.939312 51.903562 234.947247 258.239945 353.517605 44.659297 139.039876
233.946203 66.703147 236.529356 259.479224 353.862548 44.526673 139.066813
234.953573 81.612871 238.106972 260.718362 354.215093 44.394950 139.091951
235.961431 96.481825 239.680367 261.957363 354.575045 44.264219 139.115273
236.969779 111.180109 241.249812 263.196226 354.942221 44.134568 139.136763
237.978619 125.616589 242.815570 264.434950 355.316451 44.006085 139.156404
238.987948 139.744200 244.377896 265.673536 355.697577 43.878864 139.174182
239.997763 153.554339 245.937035 266.911985 356.085456 43.753003 139.190088
241.008058 167.065145 247.493219 268.150297 356.479951 43.628602 139.204119
242.018826 180.308554 249.046662 269.388474 356.880929 43.505763 139.216271
243.030055 193.319358 250.597552 270.626512 357.288260 43.384589 139.226544
244.041733 206.127798 252.146053 271.864406 357.701815 43.265179 139.234939
245.053841 218.756023 253.692295 273.102148 358.121459 43.147630 139.241455
246.066359 231.218101 255.236372 274.339724 358.547059 43.032037 139.246091
247.079265 243.522799 256.778333 275.577119 358.978476 42.918488 139.248847
248.092533 255.678104 258.318182 276.814313 359.415568 42.807070 139.249719
249.106139 267.696316 259.855867 278.051286 359.858192 42.697863 139.248708
250.120057 279.598666 261.391275 279.288015 0.306204 42.590947 139.245810
251.134262 291.418712 262.924220 280.524477 0.759459 42.486396 139.241027
252.148732 303.204156 264.454437 281.760650 1.217811 42.384282 139.234359
253.163446 315.017068 265.981569 282.996510 1.681117 42.284677 139.225809
254.178386 326.932549 267.505149 284.232037 2.149236 42.187647 139.215382
255.193537 339.035844 269.024587 285.467210 2.622027 42.093258 139.203085
256.208885 351.417570 270.539150 286.702010 3.099352 42.001575 139.188927
257.224422 4.166497 272.047939 287.936420 3.581077 41.912659 139.172920
258.240144 17.359228 273.549863 289.170425 4.067068 41.826569 139.155078
259.256051 31.046645 275.043608 290.404011 4.557196 41.743363 139.135416
260.272147 45.238483 276.527604 291.637169 5.051332 41.663095 139.113950
261.288440 59.889941 277.999978 292.869887 5.549353 41.585813 139.090696
262.304939 74.896565 279.458510 294.102157 6.051135 41.511559 139.065664
263.321651 90.103407 280.900578 295.333968 6.556559 41.440369 139.038862
264.338582 105.329438 282.323093 296.565307 7.065511 41.372272 139.010291
265.355734 120.400262 283.722436 297.796164 7.577891 41.307296 138.979953
266.373113 135.177206 285.094377 299.026531 8.093608 41.245469 138.947855
267.390721 149.573293 286.433996 300.256404 8.612586 41.186827 138.914005
268.408561 163.554065 287.735585 301.485780 9.134759 41.131406 138.878419
269.426632 177.127642 288.992550 302.714656 9.660067 41.079246 138.841118
270.444930 190.330396 290.197315 303.943026 10.188455 41.030385 138.802123
271.463446 203.213113 291.341221 305.170879 10.719864 40.984858 138.761458
272.482167 215.830134 292.414453 306.398202 11.254237 40.942698 138.719145
273.501075 228.232163 293.405991 307.624976 11.791510 40.903932 138.675206
274.520149 240.462496 294.303602 308.851178 12.331622 40.868585 138.629665
275.539367 252.556139 295.093910 310.076781 12.874505 40.836675 138.582544
276.558701 264.541159 295.762563 311.301754 13.420090 40.808220 138.533865
277.578124 276.441597 296.294547 312.526065 13.968307 40.783230 138.483650
278.597610 288.281236 296.674664 313.749680 14.519084 40.761715 138.431925
279.617130 300.087526 296.888244 314.972562 15.072349 40.743683 138.378714
280.636659 311.895047 296.922086 316.194674 15.628030 40.729138 138.324045
281.656171 323.748025 296.765650 317.415979 16.186053 40.718084 138.267947
282.675645 335.701572 296.412455 318.636441 16.746348 40.710521 138.210452
283.695060 347.821347 295.861567 319.856022 17.308844 40.706450 138.151593
284.714400 0.181354 295.119008 321.074686 17.873471 40.705871 138.091407
285.733650 12.859394 294.198831 322.292398 18.440162 40.708782 138.029931
286.752800 25.929630 293.123582 323.509123 19.008848 40.715179 137.967206
287.771842 39.451845 291.923899 324.724827 19.579462 40.725058 137.903271
288.790772 53.457772 290.637123 325.939475 20.151937 40.738409 137.838169
289.809589 67.936537 289.304998 327.153033 20.726206 40.755221 137.771936
290.828292 82.823621 287.970754 328.365464 21.302200 40.775476 137.704608
291.846882 97.999267 286.676044 329.576734 21.879850 40.799151 137.636214
292.865361 113.300794 285.458213 330.786807 22.459092 40.826219 137.566781
293.883734 128.547836 284.348306 331.995653 23.039868 40.856654 137.496336
294.902007 143.572834 283.369998 333.203249 23.622132 40.890433 137.424910
295.920193 158.246295 282.539417 334.409576 24.205851 40.927542 137.352540
296.938301 172.489679 281.865692 335.614622 24.791001 40.967968 137.279266
297.956340 186.275237 281.351955 336.818372 25.377563 41.011703 137.205135
298.974312 199.616930 280.996563 338.020810 25.965520 41.058737 137.130194
299.992212 212.557719 280.794330 339.221910 26.554852 41.109059 137.054487
301.010032 225.157207 280.737642 340.421646 27.145536 41.162652 136.978061
302.027758 237.481620 280.817392 341.619984 27.737548 41.219499 136.900958
303.045372 249.596668 281.023721 342.816884 28.330859 41.279578 136.823223
304.062852 261.563086 281.346560 344.012304 28.925440 41.342866 136.744900
305.080177 273.434406 281.776020 345.206198 29.521259 41.409337 136.666030
306.097322 285.256506 282.302646 346.398517 30.118280 41.478964 136.586659
307.114262 297.068545 282.917577 347.589209 30.716471 41.551719 136.506829
308.130971 308.904905 283.612624 348.778220 31.315796 41.627573 136.426587
309.147424 320.797768 284.380307 349.965493 31.916218 41.706496 136.345979
310.163598 332.779877 285.213849 351.150972 32.517703 41.788459 136.265053
311.179470 344.887038 286.107151 352.334598 33.120215 41.873433 136.183859
312.195019 357.159848 287.054753 353.516310 33.723717 41.961388 136.102448
313.210229 9.644165 288.051787 354.696049 34.328177 42.052296 136.020872
314.225082 22.389822 289.093927 355.873752 34.933557 42.146128 135.939186
315.239565 35.447127 290.177337 357.049354 35.539823 42.242854 135.857442
316.253668 48.860815 291.298629 358.222791 36.146938 42.342443 135.775693
317.267379 62.661501 292.454809 359.393994 36.754865 42.444862 135.693988
318.280691 76.855409 293.643241 0.562892 37.363562 42.550075 135.612376
319.293598 91.414392 294.861606 1.729413 37.972988 42.658042 135.530899
320.306094 106.269451 296.107867 2.893481 38.583100 42.768719 135.449595
321.318179 121.311439 297.380242 4.055026 39.193856 42.882064 135.368499
322.329857 136.401180 298.677174 5.213981 39.805222 42.998033 135.287647
323.341140 151.387953 299.997312 6.370287 40.417173 43.116591 135.207080
324.352046 166.131575 301.339487 7.523897 41.029694 43.237708 135.126841
325.362593 180.521679 302.702689 8.674766 41.642781 43.361361 135.046979
326.372798 194.489260 304.086051 9.822850 42.256432 43.487526 134.967544
327.382674 208.009056 305.488826 10.968103 42.870647 43.616181 134.888587
328.392224 221.094563 306.910379 12.110470 43.485422 43.747301 134.810153
329.401446 233.788981 308.350174 13.249890 44.100752 43.880857 134.732290
330.410334 246.155163 309.807764 14.386296 44.716629 44.016821 134.655039
331.418876 258.266533 311.282785 15.519615 45.333041 44.155159 134.578443
332.427059 270.199844 312.774945 16.649767 45.949976 44.295838 134.502543
333.434867 282.029852 314.284025 17.776667 46.567420 44.438825 134.427379
334.442281 293.825651 315.809864 18.900229 47.185357 44.584084 134.352992
335.449285 305.648346 317.352360 20.020357 47.803772 44.731582 134.279420
336.455857 317.549803 318.911463 21.136956 48.422647 44.881284 134.206706
337.461980 329.572321 320.487169 22.249923 49.041968 45.033156 134.134888
338.467634 341.749137 322.079519 23.359151 49.661718 45.187166 134.064010
339.472800 354.105673 323.688593 24.464529 50.281879 45.343281 133.994112
340.477462 6.661341 325.314505 25.565943 50.902437 45.501471 133.925238
341.481603 19.431593 326.957402 26.663269 51.523373 45.661705 133.857430
342.485209 32.429742 328.617455 27.756382 52.144671 45.823953 133.790731
343.488265 45.667977 330.294859 28.845146 52.766310 45.988182 133.725180
344.490757 59.156994 331.989824 29.929421 53.388268 46.154361 133.660815
345.492674 72.903820 333.702570 31.009058 54.010522 46.322453 133.597669
346.494002 86.907744 335.433321 32.083901 54.633043 46.492421 133.535772
347.494734 101.154795 337.182301 33.153789 55.255804 46.664223 133.475149
348.494860 115.611894 338.949724 34.218555 55.878774 46.837820 133.415821
349.494381 130.222480 340.735789 35.278034 56.501926 47.013169 133.357808
350.493301 144.905770 342.540670 36.332063 57.125241 47.190235 133.301132
351.491636 159.561396 344.364506 37.380484 57.748704 47.368986 133.245816
352.489406 174.079736 346.207386 38.423147 58.372311 47.549397 133.191890
353.486636 188.356136 348.069329 39.459903 58.996065 47.731446 133.139383
354.483352 202.305406 349.950260 40.490600 59.619972 47.915115 133.088326
355.479571 215.872723 351.849982 41.515083 60.244038 48.100382 133.038748
356.475308 229.038550 353.768154 42.533185 60.868267 48.287224 132.990675
357.470570 241.817472 355.704256 43.544728 61.492660 48.475616 132.944130
358.465358 254.252699 357.657556 44.549525 62.117217 48.665529 132.899133
359.459672 266.408504 359.627083 45.547373 62.741935 48.856934 132.855703
0.453506 278.362497 1.611551 46.538062 63.366810 49.049802 132.813859
1.446853 290.198735 3.609344 47.521367 63.991838 49.244102 132.773618
2.439705 302.001977 5.618487 48.497055 64.617014 49.439806 132.734997
3.432053 313.852903 7.636573 49.464879 65.242332 49.636883 132.698014
4.423887 325.824020 9.660724 50.424580 65.867788 49.835305 132.662685
5.415196 337.976025 11.687564 51.375888 66.493375 50.035045 132.629029
6.405968 350.354649 13.713190 52.318516 67.119091 50.236075 132.597062
7.396193 2.988285 15.733166 53.252164 67.744928 50.438371 132.566804
8.385858 15.886963 17.742538 54.176516 68.370884 50.641907 132.538273
9.374951 29.043254 19.735861 55.091234 68.996950 50.846659 132.511489
10.363461 42.435439 21.707263 55.995965 69.623120 51.052602 132.486467
11.351372 56.032637 23.650525 56.890331 70.249381 51.259709 132.463221
12.338670 69.800826 25.559191 57.773932 70.875720 51.467951 132.441762
13.325340 83.708161 27.426683 58.646347 71.502117 51.677296 132.422094
14.311368 97.727994 29.246436 59.507132 72.128552 51.887709 132.404219
15.296743 111.838607 31.012022 60.355826 72.755002 52.099155 132.388135
16.281457 126.019719 32.717269 61.191952 73.381447 52.311599 132.373840
17.265512 140.246852 34.356359 62.015018 74.007870 52.525011 132.361332
18.248914 154.485504 35.923901 62.824524 74.634260 52.739363 132.350610
19.231682 168.687423 37.414978 63.619961 75.260611 52.954632 132.341679
20.213838 182.791005 38.825165 64.400808 75.886926 53.170802 132.334542
21.195409 196.726651 40.150527 65.166536 76.513210 53.387856 132.329209
22.176422 210.426180 41.387597 65.916597 77.139472 53.605779 132.325685
23.156902 223.833765 42.533348 66.650425 77.765718 53.824556 132.323975
24.136869 236.915236 43.585159 67.367430 78.391957 54.044167 132.324080
25.116337 249.663473 44.540791 68.066995 79.018192 54.264590 132.325999
26.095317 262.099226 45.398364 68.748478 79.644425 54.485803 132.329729
27.073815 274.268209 46.156350 69.411205 80.270659 54.707782 132.335267
28.051838 286.236023 46.813585 70.054477 80.896895 54.930501 132.342608
29.029387 298.082279 47.369282 70.677564 81.523134 55.153937 132.351748
30.006464 309.894779 47.823082 71.279708 82.149377 55.378066 132.362683
30.983071 321.763960 48.175096 71.860119 82.775626 55.602865 132.375410
31.959205 333.777424 48.425985 72.417982 83.401882 55.828312 132.389925
32.934867 346.014188 48.577033 72.952448 84.028147 56.054386 132.406226
33.910054 358.538455 48.630237 73.462639 84.654424 56.281066 132.424313
34.884764 11.393158 48.588395 73.947647 85.280716 56.508333 132.444183
35.858991 24.594184 48.455192 74.406533 85.907025 56.736168 132.465838
36.832728 38.126978 48.235273 74.838324 86.533351 56.964553 132.489277
37.805967 51.947409 47.934295 75.242017 87.159693 57.193467 132.514495
38.778693 65.988130 47.558955 75.616577 87.786044 57.422886 132.541488
39.750891 80.169785 47.116980 75.960945 88.412392 57.652785 132.570245
40.722543 94.414269 46.617080 76.274042 89.038721 57.883132 132.600750
41.693631 108.656087 46.068855 76.554783 89.665013 58.113896 132.632985
42.664143 122.848538 45.482659 76.802090 90.291251 58.345048 132.666931
43.634074 136.963601 44.869418 77.014906 90.917420 58.576558 132.702570
44.603425 150.986634 44.240412 77.192207 91.543509 58.808404 132.739888
45.572208 164.908423 43.607041 77.333023 92.169515 59.040566 132.778872
46.540440 178.717413 42.980567 77.436448 92.795439 59.273030 132.819514
47.508146 192.394499 42.371871 77.501653 93.421286 59.505782 132.861806
48.475351 205.911818 41.791225 77.527904 94.047063 59.738811 132.905741
49.442082 219.235789 41.248099 77.514574 94.672779 59.972104 132.951310
50.408364 232.333387 40.751011 77.461160 95.298441 60.205647 132.998504
51.374220 245.179705 40.307419 77.367299 95.924055 60.439424 133.047309
52.339669 257.764704 39.923670 77.232789 96.549628 60.673414 133.097711
53.304728 270.097592 39.604989 77.057605 97.175162 60.907599 133.149695
54.269410 282.208301 39.355507 76.841921 97.800662 61.141958 133.203245
55.233729 294.146415 39.178326 76.586130 98.426132 61.376468 133.258344
56.197694 305.978341 39.075603 76.290866 99.051577 61.611111 133.314979
57.161318 317.783467 39.048649 75.957021 99.677001 61.845867 133.373134
58.124608 329.649732 39.098040 75.585760 100.302411 62.080717 133.432797
59.087574 341.668599 39.223726 75.178536 100.927813 62.315643 133.493955
60.050225 353.929117 39.425138 74.737099 101.553213 62.550630 133.556597
61.012566 6.510642 39.701291 74.263497 102.178619 62.785662 133.620714
61.974603 19.474072 40.050876 73.760074 102.804040 63.020727 133.686296
62.936339 32.852200 40.472342 73.229463 103.429481 63.255771 133.753333
63.897773 46.641024 40.963971 72.674566 104.054949 63.490682 133.821818
64.858900 60.795089 41.523935 72.098535 104.680444 63.725705 133.891737
65.819707 75.230175 42.150355 71.504746 105.305963 63.960697 133.963075
66.780177 89.834851 42.841345 70.896769 105.931496 64.195605 134.035811
67.740289 104.488792 43.595047 70.278341 106.557027 64.430403 134.109921
68.700023 119.082289 44.409668 69.653332 107.182541 64.665062 134.185377
69.659366 133.530755 45.283505 69.025708 107.808023 64.899555 134.262154
70.618310 147.780578 46.214962 68.399493 108.433462 65.133857 134.340231
71.576860 161.806639 47.202564 67.778715 109.058854 65.367953 134.419590
72.535027 175.604479 48.244961 67.167358 109.684201 65.601826 134.500217
73.492828 189.180789 49.340932 66.569306 110.309505 65.835466 134.582098
74.450286 202.545134 50.489384 65.988290 110.934775 66.068861 134.665222
75.407424 215.704554 51.689347 65.427844 111.560018 66.302001 134.749577
76.364266 228.661610 52.939971 64.891264 112.185240 66.534871 134.835147
77.320834 241.415542 54.240520 64.381572 112.810448 66.767457 134.921916
78.277152 253.965653 55.590359 63.901491 113.435648 66.999742 135.009868
79.233239 266.315700 56.988953 63.453432 114.060844 67.231705 135.098981
80.189115 278.478126 58.435842 63.039482 114.686041 67.463328 135.189238
81.144797 290.477271 59.930636 62.661405 115.311245 67.694591 135.280618
82.100304 302.351132 61.472988 62.320647 115.936461 67.925472 135.373103
83.055652 314.151660 63.062571 62.018346 116.561696 68.155953 135.466675
84.010859 325.943765 64.699052 61.755351 117.186957 68.386016 135.561317
84.965939 337.803228 66.382056 61.532236 117.812253 68.615641 135.657015
85.920911 349.813523 68.111127 61.349327 118.437594 68.844812 135.753755
86.875789 2.061311 69.885686 61.206720 119.062990 69.073512 135.851523
87.830586 14.630184 71.704980 61.104303 119.688451 69.301726 135.950307
88.785316 27.592239 73.568031 61.041782 120.313988 69.529436 136.050097
89.739989 40.997524 75.473585 61.018701 120.939611 69.756627 136.150880
90.694608 54.862470 77.420054 61.034462 121.565327 69.983282 136.252645
91.649173 69.160026 79.405472 61.088348 122.191140 70.209378 136.355376
92.603674 83.815600 81.427452 61.179540 122.817048 70.434891 136.459055
93.558093 98.712658 83.483164 61.307142 123.443042 70.659790 136.563655
94.512410 113.708840 85.569332 61.470204 124.069107 70.884043 136.669150
95.466600 128.658714 87.682252 61.667744 124.695229 71.107617 136.775512
96.420649 143.435900 89.817836 61.898768 125.321397 71.330485 136.882715
97.374549 157.947842 91.971683 62.162283 125.947603 71.552624 136.990738
98.328300 172.140491 94.139161 62.457303 126.573847 71.774016 137.099566
99.281913 185.994443 96.315511 62.782854 127.200133 71.994650 137.209186
100.235403 199.516281 98.495954 63.137972 127.826466 72.214511 137.319586
101.188787 212.728799 100.675815 63.521702 128.452852 72.433588 137.430751
102.142083 225.662552 102.850611 63.933102 129.079298 72.651864 137.542668
103.095312 238.349867 105.016114 64.371240 129.705810 72.869324 137.655320
104.048491 250.821511 107.168491 64.835202 130.332391 73.085947 137.768689
105.001640 263.105717 109.304306 65.324086 130.959047 73.301714 137.882756
105.954778 275.228993 111.420548 65.837010 131.585781 73.516602 137.997500
106.907924 287.218069 113.514641 66.373113 132.212599 73.730590 138.112903
107.861097 299.102358 115.584427 66.931553 132.839506 73.943655 138.228944
108.814317 310.916392 117.628144 67.511514 133.466509 74.155774 138.345605
109.767604 322.701813 119.644389 68.112198 134.093615 74.366928 138.462870
110.720980 334.508645 121.632075 68.732838 134.720835 74.577094 138.580722
111.674464 346.395631 123.590392 69.372685 135.348179 74.786253 138.699148
112.628078 358.429450 125.518762 70.031019 135.975658 74.994385 138.818132
113.581841 10.682540 127.416794 70.707142 136.603284 75.201472 138.937665
114.535774 23.229164 129.284255 71.400381 137.231070 75.407493 139.057732
115.489893 36.139287 131.121024 72.110083 137.859028 75.612431 139.178324
116.444213 49.469998 132.927070 72.835618 138.487169 75.816264 139.299428
117.398742 63.254790 134.702419 73.576374 139.115501 76.018969 139.421029
118.353484 77.492151 136.447128 74.331756 139.744029 76.220519 139.543112
119.308432 92.136458 138.161270 75.101186 140.372750 76.420885 139.665654
120.263571 107.095236 139.844905 75.884105 141.001657 76.620030 139.788630
121.218880 122.236191 141.498080 76.679977 141.630738 76.817917 139.912012
122.174337 137.404319 143.120809 77.488294 142.259980 77.014511 140.035773
123.129925 152.445030 144.713073 78.308584 142.889374 77.209781 140.159888
124.085632 167.226365 146.274811 79.140411 143.518917 77.403703 140.284341
125.041458 181.654047 147.805911 79.983374 144.148610 77.596258 140.409118
125.997406 195.676736 149.306202 80.837099 144.778458 77.787431 140.534207
126.953486 209.282680 150.775444 81.701235 145.408466 77.977204 140.659596
127.909707 222.491202 152.213321 82.575451 146.038638 78.165560 140.785271
128.866081 235.342518 153.619432 83.459429 146.668978 78.352475 140.911215
129.822621 247.888371 154.993285 84.352864 147.299490 78.537929 141.037411
130.779341 260.184700 156.334290 85.255462 147.930177 78.721895 141.163839
131.736254 272.286654 157.641755 86.166943 148.561041 78.904348 141.290480
132.693375 284.245772 158.914872 87.087035 149.192086 79.085261 141.417314
133.650722 296.108927 160.152717 88.015478 149.823316 79.264608 141.544321
134.608312 307.918634 161.354236 88.952021 150.454738 79.442361 141.671483
135.566164 319.714305 162.518238 89.896424 151.086358 79.618495 141.798782
136.524299 331.534079 163.643389 90.848456 151.718186 79.792984 141.926203
137.482740 343.416848 164.728194 91.807894 152.350232 79.965804 142.053730
138.441508 355.404120 165.770995 92.774523 152.982507 80.136929 142.181351
139.400627 7.541320 166.769954 93.748136 153.615025 80.306337 142.309053
140.360119 19.878158 167.723045 94.728533 154.247798 80.474003 142.436825
141.320007 32.467624 168.628041 95.715518 154.880840 80.639903 142.564653
142.280311 45.363186 169.482506 96.708901 155.514164 80.804011 142.692498
143.241045 58.613826 170.283781 97.708494 156.147779 80.966301 142.820317
144.202222 72.256741 171.028983 98.714110 156.781694 81.126741 142.948205
145.163846 86.308100 171.714992 99.725562 157.415912 81.285298 143.076112
146.125913 100.753167 172.338459 100.742665 158.050431 81.441934 143.203989
147.088413 115.538296 172.895807 101.765232 158.685245 81.596608 143.331808
148.051327 130.568259 173.383254 102.793083 159.320344 81.749278 143.459540
149.014636 145.711998 173.796840 103.826045 159.955718 81.899905 143.587161
149.978324 160.817702 174.132475 104.863961 160.591362 82.048456 143.714651
150.942378 175.734375 174.386009 105.906692 161.227275 82.194905 143.841992
151.906791 190.333885 174.553312 106.954113 161.863458 82.339228 143.969173
152.871561 204.527108 174.630396 108.006113 162.499917 82.481407 144.096183
153.836687 218.270518 174.613558 109.062588 163.136654 82.621418 144.223007
154.802171 231.563566 174.499567 110.123441 163.773670 82.759237 144.349630
155.768013 244.440038 174.285894 111.188578 164.410967 82.894837 144.476032
156.734219 256.957153 173.970972 112.257909 165.048545 83.028189 144.602194
157.700795 269.185229 173.554501 113.331348 165.686406 83.159264 144.728096
158.667747 281.199297 173.037783 114.408812 166.324549 83.288030 144.853716
159.635085 293.073005 172.424057 115.490222 166.962979 83.414458 144.979035
160.602822 304.874586 171.718829 116.575499 167.601699 83.538517 145.104032
161.570970 316.664471 170.930158 117.664571 168.240715 83.660178 145.228690
162.539546 328.494225 170.068855 118.757367 168.880034 83.779413 145.352990
163.508568 340.406565 169.148552 119.853821 169.519664 83.896193 145.476917
164.478057 352.436292 168.185616 120.953867 170.159618 84.010491 145.600457
165.448035 4.611987 167.198872 122.057444 170.799908 84.122281 145.723595
166.418524 16.958253 166.209130 123.164489 171.440546 84.231537 145.846318
167.389547 29.498114 165.238538 124.274943 172.081547 84.338232 145.968614
168.361127 42.255082 164.309807 125.388744 172.722925 84.442340 146.090470
169.333282 55.254253 163.445364 126.505828 173.364690 84.543831 146.211871
170.306029 68.521776 162.666522 127.626131 174.006851 84.642674 146.332801
171.279377 82.082127 161.992722 128.749581 174.649416 84.738835 146.453239
172.253332 95.952868 161.440919 129.876106 175.292386 84.832276 146.573163
173.227890 110.137084 161.025144 131.005625 175.935758 84.922958 146.692548
174.203045 124.614544 160.756246 132.138059 176.579527 85.010840 146.811365
175.178782 139.333776 160.641815 133.273325 177.223688 85.095883 146.929589
176.155088 154.208321 160.686245 134.411346 177.868233 85.178050 147.047194
177.131946 169.120517 160.890922 135.552050 178.513160 85.257314 147.164162
178.109346 183.934360 161.254478 136.695374 179.158470 85.333651 147.280476
179.087275 198.515320 161.773102 137.841262 179.804160 85.407041 147.396124
180.065723 212.751412 162.440881 138.989665 180.450227 85.477469 147.511091
181.044679 226.568954 163.250145 140.140534 181.096663 85.544912 147.625363
182.024135 239.939039 164.191831 141.293825 181.743480 85.609351 147.738920
183.004080 252.874950 165.255832 142.449495 182.390696 85.670762 147.851742
183.984509 265.423666 166.431343 143.607503 183.038306 85.729120 147.963805
184.965418 277.655210 167.707186 144.767810 183.686302 85.784401 148.075088
185.946805 289.652519 169.072108 145.930380 184.334677 85.836582 148.185570
186.928674 301.503086 170.515048 147.095177 184.983432 85.885641 148.295229
187.911028 313.292532 172.025356 148.262170 185.632569 85.931557 148.404046
188.893875 325.099760 173.592973 149.431329 186.282094 85.974309 148.512002
189.877224 336.993292 175.208562 150.602624 186.932014 86.013881 148.619080
190.861090 349.028525 176.863588 151.776031 187.582337 86.050255 148.725263
191.845487 1.245948 178.550365 152.951525 188.233074 86.083417 148.830538
192.830434 13.670582 180.262061 154.129084 188.884239 86.113353 148.934890
193.815952 26.312985 181.992677 155.308684 189.535844 86.140051 149.038306
194.802060 39.172023 183.737004 156.490304 190.187903 86.163499 149.140774
195.788779 52.239179 185.490564 157.673917 190.840429 86.183682 149.242278
196.776125 65.503626 187.249549 158.859496 191.493433 86.200586 149.342801
197.764110 78.956796 189.010747 160.047006 192.146920 86.214194 149.442323
198.752745 92.595047 190.771479 161.236410 192.800896 86.224486 149.540822
199.742030 106.419280 192.529528 162.427665 193.455360 86.231443 149.638272
200.731965 120.430994 194.283084 163.620723 194.110309 86.235045 149.734647
201.722543 134.625191 196.030687 164.815536 194.765740 86.235274 149.829919
202.713756 148.981555 197.771178 166.012053 195.421648 86.232116 149.924064
203.705591 163.456471 199.503657 167.210228 196.078033 86.225565 150.017060
204.698039 177.979169 201.227442 168.410016 196.734893 86.215619 150.108890
205.691086 192.454940 202.942036 169.611376 197.392230 86.202285 150.199539
206.684718 206.776328 204.647097 170.814267 198.050046 86.185571 150.288995
207.678919 220.839916 206.342408 172.018653 198.708340 86.165488 150.377241
208.673669 234.563574 208.027860 173.224496 199.367110 86.142048 150.464261
209.668947 247.898893 209.703459 174.431757 200.026350 86.115259 150.550035
210.664736 260.835964 211.369224 175.640403 200.686055 86.085131 150.634542
211.661017 273.401009 213.025219 176.850397 201.346218 86.051675 150.717758
212.657776 285.649426 214.671638 178.061711 202.006836 86.014903 150.799662
213.655003 297.657136 216.308677 179.274314 202.667907 85.974830 150.880233
214.652691 309.512192 217.936559 180.488181 203.329430 85.931474 150.959454
215.650835 321.307485 219.555533 181.703290 203.991407 85.884855 151.037304
216.649434 333.134551 221.165863 182.919619 204.653843 85.834997 151.113769
217.648491 345.078090 222.767828 184.137149 205.316743 85.781924 151.188833
218.648011 357.210820 224.361711 185.355866 205.980116 85.725668 151.262482
219.648003 9.588582 225.947799 186.575754 206.643971 85.666259 151.334705
220.648478 22.246080 227.526380 187.796803 207.308321 85.603733 151.405490
221.649450 35.194175 229.097733 189.019002 207.973178 85.538124 151.474826
222.650936 48.419903 230.662130 190.242339 208.638556 85.469469 151.542702
223.652950 61.890121 232.219827 191.466802 209.304466 85.397805 151.609104
224.655505 75.558732 233.771063 192.692374 209.970916 85.323167 151.674017
225.658610 89.376013 235.316052 193.919034 210.637912 85.245589 151.737419
226.662272 103.297546 236.854983 195.146757 211.305454 85.165103 151.799289
227.666492 117.290089 238.388012 196.375513 211.973543 85.081745 151.859602
228.671267 131.332728 239.915266 197.605270 212.642175 84.995552 151.918335
229.676594 145.413195 241.436834 198.835996 213.311348 84.906569 151.975467
230.682468 159.520677 242.952763 200.067660 213.981062 84.814847 152.030979
231.688881 173.637450 244.463055 201.300230 214.651318 84.720442 152.084857
232.695824 187.732085 245.967659 202.533677 215.322117 84.623420 152.137090
233.703285 201.756727 247.466460 203.767972 215.993460 84.523851 152.187668
234.711248 215.649988 248.959271 205.003086 216.665347 84.421808 152.236581
235.719690 229.345146 250.445822 206.238986 217.337776 84.317364 152.283818
236.728589 242.781421 251.925751 207.475639 218.010739 84.210596 152.329366
237.737916 255.914977 253.398588 208.713012 218.684230 84.101577 152.373208
238.747644 268.726661 254.863744 209.951073 219.358238 83.990384 152.415329
239.757748 281.225090 256.320500 211.189789 220.032757 83.877092 152.455712
240.768203 293.445430 257.767980 212.429133 220.707779 83.761782 152.494344
241.778991 305.445306 259.205140 213.669081 221.383301 83.644536 152.531209
242.790095 317.299352 260.630733 214.909612 222.059320 83.525438 152.566298
243.801503 329.093491 262.043283 216.150706 222.735837 83.404578 152.599601
244.813205 340.919353 263.441051 217.392349 223.412855 83.282044 152.631111
245.825195 352.868734 264.821992 218.634527 224.090378 83.157930 152.660821
246.837470 5.027738 266.183713 219.877231 224.768414 83.032331 152.688728
247.850030 17.470270 267.523418 221.120453 225.446972 82.905343 152.714829
248.862878 30.250920 268.837849 222.364187 226.126060 82.777065 152.739122
249.876021 43.397965 270.123222 223.608430 226.805693 82.647596 152.761605
250.889467 56.908081 271.375148 224.853179 227.485879 82.517033 152.782278
251.903224 70.744889 272.588554 226.098430 228.166631 82.385471 152.801134
252.917300 84.843163 273.757592 227.344175 228.847953 82.253004 152.818167
253.931701 99.118839 274.875549 228.590405 229.529851 82.119721 152.833366
254.946431 113.482653 275.934751 229.837105 230.212324 81.985711 152.846716
255.961492 127.853452 276.926484 231.084260 230.895370 81.851063 152.858204
256.976884 142.167345 277.840917 232.331853 231.578989 81.715871 152.867821
257.992608 156.380730 278.667069 233.579871 232.263182 81.580235 152.875559
259.008662 170.467648 279.392811 234.828297 232.947950 81.444261 152.881416
260.025044 184.413599 280.004953 236.077119 233.633297 81.308059 152.885395
261.041747 198.208451 280.489440 237.326321 234.319225 81.171744 152.887498
262.058758 211.840742 280.831701 238.575887 235.005733 81.035429 152.887729
263.076062 225.294793 281.017203 239.825797 235.692819 80.899228 152.886093
264.093634 238.551114 281.032248 241.076029 236.380476 80.763253 152.882590
265.111450 251.589630 280.865052 242.326557 237.068697 80.627614 152.877223
266.129478 264.394558 280.507099 243.577356 237.757470 80.492417 152.869990
267.147688 276.959498 279.954709 244.828400 238.446785 80.357769 152.860892
268.166050 289.291490 279.210682 246.079664 239.136632 80.223773 152.849930
269.184535 301.413349 278.285773 247.331128 239.827001 80.090534 152.837108
270.203119 313.364153 277.199678 248.582770 240.517888 79.958156 152.822430
271.221778 325.198212 275.981191 249.834577 241.209288 79.826741 152.805905
272.240496 336.982920 274.667262 251.086536 241.901201 79.696393 152.787543
273.259255 348.795842 273.300897 252.338636 242.593628 79.567214 152.767356
274.278043 0.721103 271.928111 253.590870 243.286572 79.439305 152.745359
275.296849 12.844920 270.594414 254.843233 243.980038 79.312766 152.721568
276.315667 25.249941 269.341440 256.095722 244.674033 79.187695 152.696000
277.334492 38.008079 268.204291 257.348336 245.368565 79.064187 152.668674
278.353321 51.171904 267.209929 258.601076 246.063644 78.942336 152.639609
279.372156 64.765399 266.376695 259.853943 246.759278 78.822228 152.608823
280.390996 78.776002 265.714781 261.106937 247.455475 78.703948 152.576331
281.409845 93.150753 265.227340 262.360059 248.152241 78.587570 152.542146
282.428704 107.799288 264.911916 263.613304 248.849578 78.473166 152.506276
283.447576 122.604678 264.761931 264.866669 249.547485 78.360802 152.468729
284.466465 137.440117 264.768036 266.120151 250.245963 78.250545 152.429514
285.485378 152.186881 264.919247 267.373747 250.945013 78.142464 152.388645
286.504322 166.748565 265.203829 268.627458 251.644640 78.036634 152.346142
287.523304 181.058491 265.609939 269.881285 252.344848 77.933133 152.302027
288.542328 195.080043 266.126073 271.135228 253.045642 77.832039 152.256329
289.561391 208.801881 266.741347 272.389284 253.747023 77.733429 152.209075
290.580483 222.230718 267.445665 273.643444 254.448990 77.637376 152.160293
291.599590 235.383998 268.229794 274.897698 255.151535 77.543949 152.110009
292.618689 248.284004 269.085380 276.152030 255.854649 77.453213 152.058247
293.637755 260.954042 270.004930 277.406421 256.558322 77.365227 152.005032
294.656762 273.416772 270.981765 278.660854 257.262542 77.280047 151.950390
295.675680 285.694337 272.009963 279.915308 257.967294 77.197726 151.894346
296.694480 297.809776 273.084293 281.169766 258.672568 77.118314 151.836926
297.713134 309.789097 274.200151 282.424210 259.378354 77.041858 151.778162
298.731616 321.663501 275.353494 283.678626 260.084644 76.968404 151.718083
299.749903 333.471295 276.540785 284.933001 260.791432 76.897997 151.656726
300.767975 345.259197 277.758928 286.187326 261.498717 76.830678 151.594126
301.785812 357.082843 279.005226 287.441593 262.206497 76.766488 151.530321
302.803399 9.006323 280.277331 288.695796 262.914773 76.705464 151.465353
303.820722 21.100579 281.573202 289.949932 263.623548 76.647641 151.399262
304.837769 33.440400 282.891072 291.203997 264.332827 76.593051 151.332090
305.854531 46.099670 284.229414 292.457991 265.042614 76.541724 151.263880
306.871000 59.144525 285.586912 293.711912 265.752916 76.493682 151.194674
307.887169 72.624344 286.962438 294.965760 266.463737 76.448947 151.124513
308.903033 86.561170 288.355030 296.219533 267.175083 76.407533 151.053434
309.918589 100.939291 289.763869 297.473231 267.886956 76.369446 150.981471
310.933833 115.698041 291.188266 298.726849 268.599357 76.334690 150.908656
311.948770 130.731570 292.627650 299.980387 269.312287 76.303265 150.835020
312.963405 145.898325 294.081553 301.233848 270.025747 76.275171 150.760593
313.977753 161.039847 295.549603 302.487236 270.739743 76.250414 150.685415
314.991831 176.004397 297.031514 303.740564 271.454282 76.229006 150.609529
316.005657 190.668474 298.527071 304.993843 272.169373 76.210961 150.532982
317.019241 204.950213 300.036120 306.247080 272.885020 76.196293 150.455823
318.032590 218.812443 301.558563 307.500279 273.601223 76.185014 150.378100
319.045699 232.257188 303.094347 308.753436 274.317977 76.177130 150.299859
320.058558 245.315470 304.643461 310.006543 275.035272 76.172645 150.221144
321.071151 258.036140 306.205935 311.259589 275.753094 76.171557 150.141997
322.083458 270.476175 307.781833 312.512559 276.471430 76.173861 150.062460
323.095457 282.693476 309.371254 313.765437 277.190266 76.179552 149.982575
324.107125 294.742312 310.974328 315.018209 277.909585 76.188621 149.902387
325.118439 306.671079 312.591208 316.270858 278.629376 76.201059 149.821939
326.129376 318.521952 314.222077 317.523372 279.349626 76.216856 149.741278
327.139915 330.331960 315.867132 318.775737 280.070326 76.236001 149.660452
328.150036 342.135052 317.526592 320.027942 280.791468 76.258482 149.579509
329.159719 353.964718 319.200684 321.279977 281.513046 76.284288 149.498500
330.168949 5.856714 320.889645 322.531835 282.235056 76.313405 149.417476
331.177710 17.851444 322.593712 323.783508 282.957497 76.345820 149.336490
332.185987 29.995549 324.313120 325.034991 283.680367 76.381516 149.255593
333.193769 42.342282 326.048091 326.286277 284.403667 76.420477 149.174836
334.201043 54.950205 327.798829 327.537362 285.127398 76.462681 149.094269
335.207798 67.879770 329.565505 328.788241 285.851561 76.508107 149.013940
336.214024 81.187309 331.348256 330.038906 286.576156 76.556727 148.933894
337.219712 94.916178 333.147162 331.289353 287.301184 76.608513 148.854172
338.224854 109.085358 334.962238 332.539573 288.026643 76.663429 148.774814
339.229446 123.677049 336.793415 333.789560 288.752533 76.721438 148.695854
340.233489 138.626533 338.640527 335.039312 289.478853 76.782505 148.617327
341.236994 153.819179 340.503284 336.288831 290.205607 76.846596 148.539268
342.239979 169.099124 342.381255 337.538127 290.932804 76.913683 148.461719
343.242469 184.290602 344.273818 338.787215 291.660453 76.983747 148.384726
344.244492 199.226830 346.180132 340.036112 292.388565 77.056769 148.308337
345.246070 213.776890 348.099105 341.284832 293.117143 77.132734 148.232601
346.247216 227.861898 350.029332 342.533381 293.846185 77.211620 148.157560
347.247935 241.457445 351.969051 343.781761 294.575681 77.293404 148.083257
348.248226 254.585260 353.916092 345.029965 295.305619 77.378058 148.009729
349.248079 267.299708 355.867830 346.277984 296.035980 77.465552 147.937013
350.247484 279.673961 357.821141 347.525809 296.766746 77.555857 147.865143
351.246427 291.788510 359.772355 348.773428 297.497900 77.648940 147.794157
352.244894 303.722800 1.717222 350.020829 298.229423 77.744771 147.724090
353.242870 315.549739 3.650893 351.268002 298.961300 77.843320 147.654980
354.240341 327.332516 5.567912 352.514935 299.693516 77.944557 147.586864
355.237293 339.123274 7.462237 353.761620 300.426057 78.048451 147.519780
356.233712 350.963288 9.327284 355.008048 301.158912 78.154976 147.453768
357.229585 2.884482 11.155997 356.254211 301.892070 78.264100 147.388866
358.224900 14.912074 12.940948 357.500103 302.625524 78.375797 147.325113
359.219644 27.068019 14.674455 358.745717 303.359266 78.490037 147.262548
0.213806 39.374780 16.348725 359.991046 304.093290 78.606790 147.201207
1.207372 51.858715 17.955992 1.236083 304.827590 78.726025 147.141124
2.200332 64.552352 19.488667 2.480817 305.562160 78.847709 147.082333
3.192673 77.494738 20.939466 3.725239 306.296994 78.971805 147.024863
4.184384 90.729162 22.301526 4.969339 307.032086 79.098277 146.968738
5.175452 104.297653 23.568499 6.213104 307.767431 79.227082 146.913981
6.165869 118.232017 24.734621 7.456527 308.503022 79.358180 146.860611
7.155630 132.541879 25.794771 8.699598 309.238855 79.491527 146.808644
8.144737 147.201646 26.744504 9.942315 309.974929 79.627082 146.758098
9.133202 162.140291 27.580090 11.184681 310.711248 79.764811 146.708991
10.121047 177.239384 28.298543 12.426706 311.447819 79.904683 146.661348
11.108300 192.343915 28.897660 13.668408 312.184654 80.046676 146.615195
12.094995 207.285770 29.376061 14.909807 312.921760 80.190767 146.570560
13.081159 221.913141 29.733249 16.150919 313.659140 80.336934 146.527468
14.066815 236.115508 29.969686 17.391756 314.396788 80.485154 146.485940
15.051976 249.836352 30.086880 18.632323 315.134691 80.635397 146.445993
16.036650 263.072360 30.087482 19.872618 315.872830 80.787631 146.407641
17.020838 275.863281 29.975392 21.112641 316.611182 80.941825 146.370897
18.004537 288.278168 29.755841 22.352384 317.349725 81.097946 146.335774
18.987746 300.402214 29.435462 23.591845 318.088436 81.255963 146.302285
19.970459 312.326135 29.022317 24.831016 318.827293 81.415845 146.270444
20.952673 324.138359 28.525870 26.069895 319.566275 81.577564 146.240266
21.934381 335.919556 27.956915 27.308476 320.305361 81.741091 146.211765
22.915578 347.738932 27.327417 28.546757 321.044535 81.906399 146.184956
23.896259 359.651911 26.650308 29.784733 321.783777 82.073461 146.159857
24.876419 11.699159 25.939207 31.022401 322.523071 82.242250 146.136480
25.856049 23.907097 25.208104 32.259757 323.262402 82.412742 146.114843
26.835142 36.290048 24.471014 33.496798 324.001755 82.584909 146.094959
27.813689 48.853971 23.741625 34.733517 324.741115 82.758724 146.076839
28.791680 61.601288 23.032974 35.969907 325.480467 82.934158 146.060494
29.769102 74.535878 22.357154 37.205960 326.219797 83.111179 146.045930
30.745942 87.666995 21.725081 38.441663 326.959089 83.289753 146.033149
31.722187 101.010864 21.146336 39.677004 327.698329 83.469845 146.022152
32.697825 114.588991 20.629063 40.911970 328.437502 83.651417 146.012934
33.672846 128.422700 20.179951 42.146551 329.176597 83.834431 146.005492
34.647246 142.524160 19.804258 43.380737 329.915605 84.018852 145.999820
35.621030 156.885220 19.505897 44.614526 330.654523 84.204647 145.995915
36.594211 171.466747 19.287547 45.847921 331.393351 84.391790 145.993779
37.566811 186.192515 19.150788 47.080933 332.132096 84.580259 145.993413
38.538860 200.951834 19.096245 48.313579 332.870765 84.770035 145.994824
39.510389 215.612804 19.123731 49.545876 333.609360 84.961101 145.998016
40.481430 230.043592 19.232390 50.777841 334.347881 85.153439 146.002992
41.452007 244.134951 19.420824 52.009486 335.086316 85.347027 146.009751
42.422142 257.816618 19.687222 53.240818 335.824648 85.541839 146.018286
43.391848 271.063607 20.029462 54.471842 336.562851 85.737849 146.028590
44.361135 283.893138 20.445217 55.702560 337.300899 85.935028 146.040656
45.330013 296.355822 20.932028 56.932973 338.038763 86.133350 146.054476
46.298487 308.524979 21.487380 58.163082 338.776415 86.332790 146.070044
47.266564 320.486662 22.108749 59.392888 339.513826 86.533323 146.087355
48.234247 332.331403 22.793651 60.622394 340.250969 86.734928 146.106407
49.201541 344.147709 23.539673 61.851601 340.987819 86.937582 146.127195
50.168450 356.016885 24.344500 63.080509 341.724348 87.141265 146.149719
51.134975 8.008780 25.205930 64.309122 342.460531 87.345955 146.173975
52.101119 20.178338 26.121892 65.537439 343.196343 87.551634 146.199962
53.066879 32.563150 27.090451 66.765460 343.931758 87.758281 146.227678
54.032254 45.182527 28.109816 67.993183 344.666752 87.965875 146.257119
54.997237 58.038649 29.178339 69.220603 345.401298 88.174394 146.288280
55.961820 71.120050 30.294519 70.447713 346.135370 88.383812 146.321152
56.925990 84.407035 31.456998 71.674500 346.868941 88.594103 146.355724
57.889732 97.877850 32.664561 72.900951 347.601984 88.805235 146.391981
58.853031 111.513944 33.916134 74.127048 348.334472 89.017177 146.429905
59.815873 125.302652 35.210779 75.352776 349.066383 89.229896 146.469478
60.778250 139.236321 36.547690 76.578118 349.797697 89.443361 146.510682
61.740158 153.307822 37.926192 77.803067 350.528400 89.657545 146.553500
62.701603 167.503509 39.345730 79.027617 351.258486 89.872425 146.597919
63.662600 181.795640 40.805860 80.251769 351.987950 90.087983 146.643930
64.623169 196.136907 42.306242 81.475532 352.716794 90.304204 146.691524
65.583338 210.459679 43.846616 82.698915 353.445016 90.521075 146.740696
66.543136 224.681385 45.426796 83.921928 354.172613 90.738581 146.791437
67.502589 238.715369 47.046642 85.144582 354.899575 90.956707 146.843736
68.461723 252.484244 48.706047 86.366884 355.625885 91.175432 146.897578
69.420561 265.931841 50.404912 87.588838 356.351517 91.394736 146.952945
70.379121 279.030647 52.143121 88.810448 357.076441 91.614596 147.009820
71.337420 291.783744 53.920514 90.031717 357.800625 91.834988 147.068185
72.295474 304.222165 55.736855 91.252647 358.524034 92.055890 147.128023
73.253297 316.399541 57.591794 92.473241 359.246631 92.277284 147.189320
74.210904 328.385774 59.484826 93.693503 359.968382 92.499149 147.252063
75.168308 340.260871 61.415242 94.913438 0.689252 92.721469 147.316240
76.125520 352.109342 63.382081 96.133049 1.409204 92.944228 147.381841
77.082552 4.015134 65.384083 97.352339 2.128204 93.167408 147.448855
78.039413 16.056830 67.419641 98.571311 2.846215 93.390995 147.517274
78.996111 28.302896 69.486756 99.789967 3.563199 93.614972 147.587087
79.952651 40.807011 71.583011 101.008308 4.279121 93.839324 147.658284
80.909036 53.603877 73.705554 102.226330 4.993940 94.064032 147.730855
81.865262 66.706276 75.851094 103.444029 5.707617 94.289077 147.804785
82.821323 80.104361 78.015932 104.661392 6.420109 94.514436 147.880060
83.777207 93.767891 80.196004 105.878405 7.131373 94.740083 147.956658
84.732897 107.651370 82.386957 107.095047 7.841366 94.965990 148.034557
85.688375 121.701080 84.584241 108.311296 8.550048 95.192126 148.113733
86.643626 135.862178 86.783243 109.527128 9.257383 95.418462 148.194160
87.598640 150.084008 88.979314 110.742523 9.963341 95.644972 148.275818
88.553414 164.322493 91.167975 111.957467 10.667901 95.871635 148.358688
89.507954 178.539561 93.344997 113.171950 11.371049 96.098436 148.442755
90.462274 192.700590 95.506453 114.385966 12.072773 96.325360 148.528007
91.416391 206.771383 97.648789 115.599515 12.773064 96.552397 148.614435
92.370329 220.716152 99.768862 116.812595 13.471911 96.779534 148.702025
93.324110 234.497514 101.863954 118.025206 14.169296 97.006759 148.790763
94.277756 248.078692 103.931762 119.237347 14.865198 97.234056 148.880632
95.231289 261.427381 105.970385 120.449014 15.559587 97.461408 148.971612
96.184730 274.520191 107.978286 121.660206 16.252429 97.688801 149.063683
97.138100 287.346551 109.954257 122.870918 16.943685 97.916246 149.156824
98.091418 299.911269 111.897378 124.081151 17.633312 98.144214 149.251014
99.044703 312.235436 113.806968 125.290902 18.321265 98.370658 149.346234
99.997978 324.355832 115.682544 126.500175 19.007498 98.598029 149.442470
100.951260 336.323202 117.523782 127.708972 19.691963 98.825280 149.539705
101.904570 348.199815 119.330477 128.917294 20.374614 99.052439 149.637928
102.857925 0.056569 121.102507 130.125145 21.055400 99.279499 149.737125
103.811343 11.969747 122.839810 131.332527 21.734270 99.506449 149.837286
104.764838 24.017327 124.542350 132.539442 22.411172 99.733274 149.938397
105.718424 36.274660 126.210101 133.745892 23.086052 99.959961 150.040449
106.672110 48.809344 127.843023 134.951874 23.758853 100.186494 150.143427
107.625904 61.675298 129.441045 136.157385 24.429516 100.412855 150.247318
108.579806 74.906418 131.004053 137.362418 25.097979 100.639024 150.352107
109.533811 88.510731 132.531872 138.566959 25.764177 100.864978 150.457774
110.487909 102.466467 134.024256 139.770989 26.428042 101.090690 150.564295
111.442083 116.721638 135.480880 140.974485 27.089507 101.316130 150.671647
112.396313 131.198260 136.901328 142.177418 27.748509 101.541266 150.779802
113.350583 145.801111 138.285096 143.379760 28.404989 101.766072 150.888736
114.304880 160.429450 139.631581 144.581485 29.058901 101.990524 150.998427
115.259200 174.988985 140.940077 145.782573 29.710206 102.214602 151.108861
116.213547 189.401319 142.209771 146.983006 30.358873 102.438295 151.220024
117.167930 203.609097 143.439731 148.182771 31.004873 102.661588 151.331905
118.122362 217.576603 144.628900 149.381854 31.648178 102.884471 151.444492
119.076858 231.286884 145.776089 150.580241 32.288753 103.106928 151.557770
120.031435 244.737062 146.879964 151.777920 32.926559 103.328942 151.671722
120.986107 257.933494 147.939049 152.974877 33.561553 103.550494 151.786327
121.940891 270.887884 148.951711 154.171098 34.193681 103.771563 151.901566
122.895805 283.614916 149.916163 155.366571 34.822889 103.992126 152.017417
123.850868 296.131445 150.830455 156.561285 35.449116 104.212162 152.133858
124.806099 308.456958 151.692472 157.755233 36.072298 104.431651 152.250871
125.761520 320.614860 152.499931 158.948410 36.692367 104.650573 152.368438
126.717154 332.634087 153.250387 160.140813 37.309253 104.868911 152.486543
127.673022 344.550615 153.941230 161.332439 37.922885 105.086647 152.605173
128.629147 356.408541 154.569697 162.523290 38.533185 105.303765 152.724315
129.585551 8.260513 155.132888 163.713364 39.140077 105.520250 152.843956
130.542255 20.167360 155.627783 164.902663 39.743478 105.736086 152.964086
131.499275 32.196793 156.051282 166.091186 40.343304 105.951255 153.084691
132.456630 44.420977 156.400240 167.278931 40.939465 106.165741 153.205759
133.414332 56.912733 156.671531 168.465895 41.531868 106.379523 153.327277
134.372391 69.740057 156.862118 169.652072 42.120416 106.592581 153.449228
135.330810 82.958752 156.969151 170.837454 42.705005 106.804891 153.571596
136.289588 96.603362 156.990076 172.022026 43.285528 107.016425 153.694360
137.248716 110.677383 156.922779 173.205767 43.861873 107.227152 153.817495
138.208178 125.144893 156.765745 174.388654 44.433927 107.437039 153.940976
139.167957 139.926842 156.518251 175.570655 45.001583 107.646054 154.064776
140.128034 154.905329 156.180575 176.751741 45.564738 107.854165 154.188872
141.088396 169.937337 155.754224 177.931880 46.123303 108.061349 154.313246
142.049035 184.875664 155.242156 179.111045 46.677199 108.267587 154.437884
143.009951 199.591158 154.648999 180.289210 47.226353 108.472864 154.562775
143.971144 213.989426 153.981229 181.466348 47.770695 108.677165 154.687908
144.932620 228.017892 153.247295 182.642431 48.310150 108.880472 154.813269
145.894384 241.663357 152.457674 183.817429 48.844638 109.082765 154.938840
146.856442 254.943329 151.624824 184.991311 49.374073 109.284020 155.064601
147.818804 267.895142 150.763035 186.164050 49.898359 109.484212 155.190531
148.781478 280.565865 149.888151 187.335616 50.417398 109.683316 155.316608
149.744479 293.004558 149.017199 188.505986 50.931082 109.881307 155.442812
150.707821 305.257316 148.167921 189.675136 51.439301 110.078161 155.569122
151.671521 317.364905 147.358250 190.843046 51.941938 110.273853 155.695521
152.635599 329.362551 146.605776 192.009701 52.438871 110.468361 155.821992
153.600076 341.281360 145.927223 193.175086 52.929976 110.661665 155.948520
154.564975 353.150807 145.338002 194.339189 53.415119 110.853743 156.075089
155.530318 5.001741 144.851842 195.501999 53.894164 111.044577 156.201675
156.496128 16.869369 144.480524 196.663506 54.366969 111.234146 156.328252
157.462425 28.795720 144.233726 197.823700 54.833384 111.422429 156.454844
158.429228 40.831188 144.118963 198.982570 55.293255 111.609404 156.581453
159.396556 53.034781 144.141605 200.140103 55.746419 111.795049 156.708047
160.364421 65.472712 144.304957 201.296287 56.192708 111.979336 156.834604
161.332834 78.214908 144.610379 202.451104 56.631944 112.162240 156.961106
162.301801 91.328907 145.057427 203.604535 57.063944 112.343729 157.087531
163.271320 104.870703 145.644006 204.756555 57.488519 112.523769 157.213859
164.241387 118.872568 146.366522 205.907136 57.905471 112.702324 157.340064
165.211989 133.329147 147.220040 207.056243 58.314604 112.879356 157.466120
166.183111 148.185229 148.198437 208.203838 58.715722 113.054827 157.592001
167.154736 163.330719 149.294567 209.349880 59.108640 113.228706 157.717686
168.126851 178.608498 150.500430 210.494324 59.493183 113.400964 157.843158
169.099445 193.836895 151.807351 211.637126 59.869188 113.571580 157.968405
170.072508 208.841282 153.206169 212.778236 60.236502 113.740534 158.093415
171.046035 223.483685 154.687430 213.917599 60.594971 113.907804 158.218176
172.020017 237.680332 156.241586 215.055154 60.944436 114.073365 158.342670
172.994449 251.403830 157.859189 216.190837 61.284735 114.237190 158.466876
173.969326 264.673620 159.531067 217.324582 61.615695 114.399248 158.590772
174.944647 277.541162 161.248484 218.456325 61.937138 114.559508 158.714334
175.920416 290.075182 163.003257 219.586004 62.248880 114.717940 158.837540
176.896638 302.349749 164.787853 220.713557 62.550730 114.874513 158.960369
177.873323 314.435928 166.595442 221.838926 62.842492 115.029199 159.082801
178.850484 326.396690 168.419923 222.962056 63.123966 115.181971 159.204818
179.828135 338.284502 170.255921 224.082892 63.394945 115.332803 159.326405
180.806295 350.141077 172.098762 225.201380 63.655219 115.481670 159.447546
181.784982 1.998872 173.944433 226.317470 63.904571 115.628548 159.568228
182.764216 13.883961 175.789533 227.431108 64.142781 115.773410 159.688437
183.744016 25.819838 177.631210 228.542244 64.369622 115.916233 159.808160
184.724402 37.831587 179.467106 229.650822 64.584864 116.056991 159.927383
185.705391 49.949772 181.295298 230.756790 64.788270 116.195655 160.046092
186.686999 62.213374 183.114237 231.860088 64.979600 116.332196 160.164269
187.669237 74.671132 184.922701 232.960656 65.158610 116.466584 160.281897
188.652116 87.380687 186.719745 234.058429 65.325054 116.598782 160.398956
189.635639 100.404909 188.504660 235.153338 65.478683 116.728755 160.515422
190.619807 113.804773 190.276939 236.245309 65.619250 116.856464 160.631271
191.604615 127.628368 192.036238 237.334262 65.746512 116.981868 160.746477
192.590056 141.896400 193.782323 238.420112 65.860234 117.104925 160.861014
193.576117 156.586400 195.515100 239.502770 65.960198 117.225599 160.974857
194.562786 171.620553 197.234574 240.582138 66.046205 117.343854 161.087986
195.550051 186.864150 198.940822 241.658115 66.118084 117.459663 161.200386
196.537898 202.140209 200.633982 242.730588 66.175692 117.573000 161.312043
197.526312 217.259196 202.314236 243.799432 66.218906 117.683844 161.422946
198.515277 232.054176 203.981800 244.864506 66.247625 117.792168 161.533077
199.504772 246.408213 205.636915 245.925659 66.261762 117.897944 161.642417
200.494779 260.265667 207.279838 246.982728 66.261239 118.001141 161.750942
201.485282 273.627838 208.910837 248.035544 66.245994 118.101724 161.858627
202.476268 286.539265 210.530191 249.083937 66.215973 118.199662 161.965446
203.467732 299.071529 212.138182 250.127733 66.171142 118.294924 162.071377
204.459671 311.308935 213.735092 251.166758 66.111481 118.387481 162.176399
205.452089 323.337660 215.321197 252.200836 66.036987 118.477307 162.280494
206.444989 335.238321 216.896762 253.229789 65.947679 118.564375 162.383645
207.438383 347.081317 218.462041 254.253434 65.843596 118.648663 162.485835
208.432279 358.924327 220.017269 255.271586 65.724800 118.730146 162.587050
209.426692 10.811623 221.562659 256.284053 65.591376 118.808803 162.687276
210.421635 22.775025 223.098398 257.290641 65.443437 118.884611 162.786500
211.417123 34.836412 224.624645 258.291146 65.281118 118.957547 162.884707
212.413171 47.011537 226.141523 259.285361 65.104584 119.027589 162.981883
213.409792 59.314663 227.649114 260.273071 64.914028 119.094712 163.078012
214.406999 71.763242 229.147459 261.254050 64.709673 119.158888 163.173075
215.404800 84.381699 230.636544 262.228064 64.491775 119.220090 163.267053
216.403201 97.203380 232.116303 263.194871 64.260626 119.278285 163.359922
217.402205 110.269813 233.586602 264.154215 64.016554 119.333442 163.451658
218.401812 123.626605 235.047241 265.105830 63.759930 119.385529 163.542237
219.402018 137.315582 236.497939 266.049439 63.491170 119.434512 163.631633
220.402818 151.363331 237.938327 266.984751 63.210738 119.480362 163.719822
221.404205 165.767475 239.367940 267.911461 62.919154 119.523052 163.806782
222.406170 180.483931 240.786199 268.829248 62.616994 119.562562 163.892497
223.408703 195.420319 242.192402 269.737771 62.304892 119.598876 163.976952
224.411789 210.440931 243.585698 270.636664 61.983537 119.631982 164.060135
225.415411 225.385273 244.965067 271.525531 61.653661 119.661868 164.142032
226.419543 240.095807 246.329298 272.403942 61.316039 119.688522 164.222628
227.424156 254.445322 247.676961 273.271436 60.971469 119.711929 164.301900
228.429220 268.354723 249.006382 274.127523 60.620773 119.732070 164.379824
229.434707 281.797535 250.315611 274.971691 60.264790 119.748931 164.456375
230.440596 294.793540 251.602387 275.803406 59.904368 119.762496 164.531531
231.446868 307.396801 252.864098 276.622118 59.540368 119.772757 164.605270
232.453515 319.682770 254.097725 277.427259 59.173653 119.779706 164.677577
233.460529 331.737127 255.299790 278.218241 58.805093 119.783339 164.748434
234.467909 343.647155 256.466293 278.994457 58.435555 119.783654 164.817830
235.475654 355.495453 257.592638 279.755278 58.065901 119.780653 164.885750
236.483769 7.355472 258.673563 280.500053 57.696987 119.774338 164.952185
237.492258 19.288477 259.703056 281.228105 57.329656 119.764712 165.017122
238.501128 31.341766 260.674277 281.938737 56.964737 119.751781 165.080552
239.510388 43.548257 261.579481 282.631224 56.603038 119.735550 165.142463
240.520046 55.927594 262.409945 283.304817 56.245347 119.716025 165.202844
241.530109 68.488835 263.155926 283.958745 55.892425 119.693210 165.261680
242.540585 81.234437 263.806649 284.592208 55.545008 119.667109 165.318955
243.551479 94.164831 264.350351 285.204383 55.203803 119.637725 165.374652
244.562795 107.282528 264.774418 285.794421 54.869490 119.605059 165.428751
245.574532 120.594599 265.065643 286.361450 54.542723 119.569114 165.481229
246.586692 134.112551 265.210645 286.904573 54.224130 119.529895 165.532068
247.599273 147.849062 265.196513 287.422868 53.914315 119.487409 165.581247
248.612272 161.811697 265.011695 287.915392 53.613862 119.441670 165.628750
249.625687 175.994559 264.647168 288.381173 53.323331 119.392697 165.674564
250.639513 190.369808 264.097866 288.819216 53.043257 119.340514 165.718681
251.653741 204.881878 263.364275 289.228497 52.774153 119.285153 165.761092
252.668359 219.447423 262.454024 289.607962 52.516497 119.226647 165.801791
253.683346 233.962729 261.383179 289.956526 52.270732 119.165031 165.840769
254.698673 248.317710 260.176899 290.273080 52.037257 119.100339 165.878014
255.714307 262.412692 258.869123 290.556494 51.816424 119.032604 165.913510
256.730211 276.172990 257.501055 290.805638 51.608540 118.961863 165.947239
257.746352 289.557559 256.118518 291.019391 51.413859 118.888150 165.979186
258.762698 302.560720 254.768495 291.196663 51.232595 118.811509 166.009337
259.779226 315.208420 253.495471 291.336411 51.064915 118.731985 166.037682
260.795915 327.551468 252.338209 291.437657 50.910951 118.649628 166.064212
261.812754 339.657925 251.327489 291.499505 50.770793 118.564494 166.088924
262.829731 351.605987 250.485048 291.521161 50.644500 118.476640 166.111816
263.846840 3.477878 249.823651 291.501950 50.532096 118.386126 166.132884
264.864076 15.354721 249.348040 291.441341 50.433577 118.293016 166.152130
265.881436 27.312160 249.056377 291.338967 50.348910 118.197374 166.169552
266.898921 39.416505 248.941875 291.194656 50.278037 118.099266 166.185153
267.916530 51.721364 248.994353 291.008451 50.220876 117.998758 166.198930
268.934266 64.264925 249.201580 290.780638 50.177320 117.895917 166.210884
269.952129 77.068293 249.550339 290.511776 50.147245 117.790811 166.221012
270.970123 90.135322 250.027228 290.202715 50.130507 117.683503 166.229309
271.988249 103.454227 250.619203 289.854620 50.126948 117.574059 166.235768
273.006508 117.000869 251.313940 289.468984 50.136400 117.462543 166.240381
274.024903 130.743090 252.100037 289.047644 50.158689 117.349020 166.243141
275.043434 144.645114 252.967112 288.592777 50.193640 117.233560 166.244041
276.062106 158.670931 253.905823 288.106901 50.241080 117.116238 166.243078
277.080922 172.785908 254.907842 287.592858 50.300841 116.997135 166.240255
278.099886 186.956446 255.965797 287.053792 50.372757 116.876337 166.235575
279.118996 201.148159 257.073195 286.493125 50.456667 116.753937 166.229048
280.138247 215.323543 258.224340 285.914515 50.552407 116.630028 166.220681
281.157628 229.440345 259.414255 285.321820 50.659811 116.504708 166.210483
282.177118 243.451642 260.638597 284.719051 50.778704 116.378070 166.198458
283.196689 257.308105 261.893585 284.110329 50.908904 116.250210 166.184611
284.216309 270.962235 263.175941 283.499835 51.050219 116.121222 166.168942
285.235943 284.373656 264.482821 282.891764 51.202449 115.991200 166.151453
286.255555 297.514284 265.811775 282.290278 51.365386 115.860240 166.132148
287.275112 310.372287 267.160689 281.699460 51.538816 115.728442 166.111034
288.294588 322.954183 268.527756 281.123264 51.722522 115.595908 166.088121
289.313959 335.284990 269.911429 280.565473 51.916286 115.462742 166.063422
290.333206 347.406736 271.310392 280.029653 52.119885 115.329053 166.036955
291.352315 359.375843 272.723532 279.519121 52.333099 115.194948 166.008739
292.371273 11.259862 274.149910 279.036911 52.555705 115.060535 165.978793
293.390071 23.133892 275.588744 278.585753 52.787481 114.925922 165.947138
294.408699 35.076761 277.039382 278.168061 53.028205 114.791216 165.913796
295.427151 47.166907 278.501296 277.785923 53.277658 114.656522 165.878787
296.445422 59.477786 279.974058 277.441103 53.535620 114.521944 165.842134
297.463507 72.072648 281.457335 277.135049 53.801871 114.387584 165.803856
298.481403 84.998779 282.950872 276.868905 54.076194 114.253539 165.763972
299.499107 98.281621 284.454487 276.643522 54.358373 114.119904 165.722500
300.516618 111.919770 285.968061 276.459479 54.648195 113.986769 165.679453
301.533936 125.882244 287.491529 276.317101 54.945452 113.854223 165.634846
302.551066 140.109592 289.024881 276.216481 55.249945 113.722354 165.588695
303.568014 154.519769 290.568153 276.157495 55.561490 113.591251 165.541018
304.584792 169.018381 292.121422 276.139830 55.879916 113.461009 165.491838
305.601413 183.511190 293.684804 276.162997 56.205068 113.331726 165.441183
306.617887 197.915735 295.258444 276.226353 56.536801 113.203503 165.389085
307.634221 212.169113 296.842512 276.329124 56.874980 113.076441 165.335576
308.650414 226.230525 298.437194 276.470424 57.219473 112.950638 165.280688
309.666457 240.079023 300.042692 276.649278 57.570149 112.826190 165.224449
310.682333 253.708235 301.659217 276.864643 57.926875 112.703189 165.166888
311.698019 267.120225 303.286988 277.115426 58.289518 112.581724 165.108031
312.713487 280.320260 304.926233 277.400504 58.657944 112.461878 165.047904
313.728706 293.313558 306.577182 277.718739 59.032019 112.343737 164.986534
314.743649 306.104386 308.240068 278.068993 59.411606 112.227383 164.923951
315.758286 318.697243 309.915121 278.450136 59.796574 112.112899 164.860188
316.772592 331.099488 311.602568 278.861058 60.186791 112.000367 164.795282
317.786545 343.324553 313.302621 279.300668 60.582125 111.889870 164.729272
318.800127 355.394930 315.015474 279.767907 60.982450 111.781488 164.662199
319.813322 7.344319 316.741292 280.261742 61.387639 111.675299 164.594106
320.826114 19.218630 318.480204 280.781171 61.797565 111.571379 164.525037
321.838493 31.075776 320.232286 281.325224 62.212105 111.469799 164.455037
322.850446 42.984308 321.997554 281.892962 62.631136 111.370629 164.384148
323.861963 55.020943 323.775946 282.483480 63.054535 111.273931 164.312414
324.873036 67.266874 325.567295 283.095903 63.482181 111.179767 164.239877
325.883655 79.802570 327.371320 283.729392 63.913954 111.088191 164.166578
326.893814 92.700686 329.187600 284.383139 64.349733 110.999253 164.092555
327.903507 106.016864 331.015544 285.056369 64.789399 110.912998 164.017847
328.912730 119.778824 332.854362 285.748337 65.232833 110.829467 163.942487
329.921483 133.975420 334.703026 286.458330 65.679922 110.748694 163.866510
330.929771 148.548968 336.560229 287.185666 66.130558 110.670716 163.789951
331.937610 163.395241 338.424347 287.929690 66.584646 110.595569 163.712849
332.945017 178.374447 340.293386 288.689769 67.042103 110.523295 163.635250
333.952016 193.332540 342.164922 289.465293 67.502860 110.453936 163.557200
334.958629 208.126958 344.036045 290.255665 67.966854 110.387537 163.478750
335.964871 222.648184 345.903295 291.060299 68.434028 110.324140 163.399950
336.970748 236.830722 347.762606 291.878622 68.904323 110.263781 163.320843
337.976257 250.652359 349.609255 292.710071 69.377681 110.206491 163.241474
338.981386 264.125136 351.437831 293.554099 69.854040 110.152297 163.161881
339.986119 277.282913 353.242209 294.410181 70.333338 110.101223 163.082105
340.990437 290.169452 355.015557 295.277811 70.815511 110.053291 163.002186
341.994320 302.829173 356.750362 296.156507 71.300495 110.008521 162.922166
342.997745 315.301311 358.438491 297.045813 71.788230 109.966933 162.842088
344.000694 327.617382 0.071280 297.945294 72.278653 109.928546 162.761998
345.003149 339.801496 1.639662 298.854541 72.771705 109.893378 162.681946
346.005093 351.872822 3.134310 299.773168 73.267326 109.861447 162.601981
347.006511 3.849412 4.545821 300.700808 73.765457 109.832769 162.522153
348.007390 15.752527 5.864893 301.637117 74.266039 109.807358 162.442513
349.007717 27.610647 7.082525 302.581767 74.769014 109.785224 162.363111
350.007479 39.462560 8.190203 303.534448 75.274321 109.766376 162.283998
351.006666 51.359124 9.180078 304.494867 75.781901 109.750818 162.205219
352.005267 63.363484 10.045142 305.462745 76.291691 109.738550 162.126822
353.003271 75.549602 10.779382 306.437815 76.803631 109.729571 162.048851
354.000668 87.998799 11.377937 307.419825 77.317657 109.723873 161.971346
354.997448 100.793855 11.837248 308.408535 77.833705 109.721446 161.894346
355.993605 114.010009 12.155210 309.403720 78.351712 109.722276 161.817889
356.989134 127.702480 12.331336 310.405163 78.871613 109.726346 161.742009
357.984033 141.891141 12.366911 311.412664 79.393347 109.733638 161.666739
358.978311 156.545220 12.265148 312.426035 79.916857 109.744134 161.592113
359.971985 171.573715 12.031326 313.445101 80.442097 109.757820 161.518171
0.965079 186.828591 11.672876 314.469698 80.969030 109.774687 161.444955
1.957627 202.124834 11.199413 315.499668 81.497629 109.794729 161.372509
2.949657 217.273513 10.622676 316.534852 82.027872 109.817941 161.300878
3.941195 232.116161 9.956376 317.575086 82.559740 109.844315 161.230103
4.932254 246.547856 9.215934 318.620198 83.093208 109.873838 161.160221
5.922839 260.523243 8.418111 319.670013 83.628254 109.906491 161.091263
6.912948 274.048320 7.580563 320.724353 84.164849 109.942255 161.023259
7.902573 287.165065 6.721320 321.783045 84.702966 109.981108 160.956237
8.891704 299.935285 5.858244 322.845922 85.242577 110.023029 160.890230
9.880332 312.427291 5.008502 323.912824 85.783656 110.067999 160.825269
10.868446 324.706521 4.188090 324.983600 86.326178 110.115998 160.761389
11.856036 336.829956 3.411447 326.058107 86.870117 110.167009 160.698624
12.843093 348.843725 2.691176 327.136208 87.415449 110.221012 160.637010
13.829609 0.783301 2.037881 328.217778 87.962149 110.277990 160.576584
14.815573 12.675726 1.460117 329.302695 88.510193 110.337925 160.517382
15.800978 24.543283 0.964439 330.390844 89.059555 110.400794 160.459438
16.785814 36.407953 0.555528 331.482116 89.610208 110.466578 160.402786
17.770071 48.295947 0.236372 332.576409 90.162123 110.535253 160.347458
18.753739 60.241601 0.008478 333.673623 90.715270 110.606791 160.293481
19.736808 72.290049 359.872101 334.773665 91.269617 110.681166 160.240884
20.719267 84.498207 359.826466 335.876443 91.825130 110.758345 160.189689
21.701106 96.933653 359.869985 336.981874 92.381774 110.838296 160.139916
22.682314 109.670914 0.000447 338.089875 92.939512 110.920983 160.091586
23.662884 122.784559 0.215189 339.200372 93.498307 111.006369 160.044713
24.642810 136.338496 0.511240 340.313294 94.058121 111.094417 159.999312
25.622093 150.371459 0.885441 341.428580 94.618921 111.185089 159.955398
26.600742 164.880314 1.334548 342.546177 95.180675 111.278353 159.912987
27.578773 179.805606 1.855307 343.666040 95.743361 111.374178 159.872098
28.556216 195.026391 2.444511 344.788134 96.306965 111.472541 159.832753
29.533104 210.371042 3.099044 345.912425 96.871478 111.573420 159.794978
30.509471 225.644844 3.815905 347.038879 97.436895 111.676795 159.758793
31.485348 240.666082 4.592224 348.167449 98.003211 111.782640 159.724215
32.460756 255.297016 5.425279 349.298083 98.570418 111.890927 159.691257
33.435707 269.459544 6.312504 350.430716 99.138504 112.001623 159.659925
34.410207 283.134167 7.251500 351.565281 99.707459 112.114693 159.630226
35.384260 296.347873 8.240037 352.701709 100.277271 112.230107 159.602166
36.357868 309.158126 9.276063 353.839934 100.847932 112.347833 159.575754
37.331029 321.638005 10.357693 354.979892 101.419433 112.467844 159.551003
38.303745 333.864692 11.483211 356.121525 101.991768 112.590113 159.527924
39.276016 345.911603 12.651063 357.264774 102.564930 112.714615 159.506531
40.247840 357.843643 13.859851 358.409586 103.138913 112.841325 159.486838
41.219216 9.714978 15.108326 359.555911 103.713708 112.970220 159.468859
42.190143 21.568819 16.395379 0.703700 104.289310 113.101275 159.452606
43.160615 33.438864 17.720035 1.852906 104.865707 113.234463 159.438091
44.130628 45.352080 19.081449 3.003484 105.442889 113.369757 159.425323
45.100176 57.332382 20.478893 4.155389 106.020843 113.507130 159.414311
46.069249 69.404664 21.911754 5.308578 106.599554 113.646550 159.405058
47.037838 81.598522 23.379524 6.463010 107.179002 113.787985 159.397569
48.005933 93.950944 24.881795 7.618646 107.759168 113.931401 159.391841
48.973521 106.507324 26.418249 8.775445 108.340030 114.076761 159.387874
49.940592 119.320150 27.988654 9.933374 108.921564 114.224029 159.385661
50.907139 132.444812 29.592852 11.092400 109.503747 114.373166 159.385197
51.873157 145.932082 31.230752 12.252497 110.086556 114.524138 159.386477
52.838647 159.817259 32.902320 13.413645 110.669972 114.676910 159.389497
53.803619 174.106992 34.607565 14.575831 111.253980 114.831452 159.394255
54.768089 188.766564 36.346526 15.739051 111.838570 114.987738 159.400752
55.732084 203.712388 38.119248 16.903306 112.423738 115.145748 159.408990
56.695636 218.814970 39.925760 18.068602 113.009485 115.305461 159.418975
57.658778 233.914940 41.766045 19.234938 113.595811 115.466857 159.430707
58.621540 248.848919 43.640006 20.402312 114.182714 115.629909 159.444180
59.583945 263.476779 45.547429 21.570709 114.770193 115.794589 159.459387
60.546013 277.701199 47.487949 22.740109 115.358242 115.960865 159.476313
61.507758 291.474961 49.461008 23.910488 115.946856 116.128705 159.494948
62.469193 304.797231 51.465818 25.081819 116.536035 116.298081 159.515280
63.430328 317.703364 53.501310 26.254078 117.125778 116.468967 159.537302
64.391175 330.252819 55.566095 27.427240 117.716089 116.641340 159.561011
65.351744 342.518161 57.658417 28.601285 118.306970 116.815177 159.586403
66.312042 354.576356 59.776120 29.776191 118.898426 116.990459 159.613477
67.272077 6.502482 61.916625 30.951937 119.490458 117.167165 159.642229
68.231853 18.365505 64.076922 32.128505 120.083070 117.345276 159.672659
69.191376 30.225727 66.253577 33.305874 120.676262 117.524769 159.704763
70.150645 42.133599 68.442770 34.484024 121.270034 117.705624 159.738536
71.109659 54.129756 70.640353 35.662937 121.864383 117.887816 159.773972
72.068415 66.246134 72.841984 36.842589 122.459303 118.071321 159.811063
73.026905 78.507996 75.042999 38.022960 123.054786 118.256111 159.849799
73.985121 90.936560 77.238854 39.204028 123.650822 118.442158 159.890167
74.943051 103.551696 79.425006 40.385771 124.247397 118.629430 159.932151
75.900682 116.374067 81.597084 41.568167 124.844495 118.817895 159.975734
76.858004 129.425975 83.750980 42.751198 125.442101 119.007520 160.020898
77.815008 142.730312 85.882926 43.934848 126.040199 119.198275 160.067627
78.771689 156.307178 87.989541 45.119109 126.638775 119.390131 160.115905
79.728049 170.168196 90.067866 46.303976 127.237820 119.583061 160.165718
80.684098 184.309197 92.115368 47.489454 127.837327 119.777045 160.217056
81.639851 198.702822 94.129927 48.675552 128.437295 119.972063 160.269912
82.595330 213.293433 96.109809 49.862283 129.037725 120.168099 160.324277
83.550563 227.996955 98.053627 51.049665 129.638619 120.365138 160.380145
84.505576 242.707360 99.960292 52.237708 130.239980 120.563159 160.437503
85.460395 257.309268 101.828968 53.426423 130.841806 120.762141 160.496334
86.415042 271.693645 103.659025 54.615812 131.444095 120.962057 160.556620
87.369539 285.772311 105.449995 55.805875 132.046845 121.162880 160.618339
88.323904 299.487654 107.201530 56.996607 132.650057 121.364583 160.681469
89.278159 312.816131 108.913374 58.188007 133.253732 121.567144 160.745994
90.232322 325.766305 110.585318 59.380071 133.857878 121.770543 160.811900
91.186412 338.373354 112.217179 60.572798 134.462503 121.974762 160.879176
92.140448 350.692112 113.808771 61.766186 135.067616 122.179786 160.947813
93.094444 2.790128 115.359882 62.960233 135.673226 122.385600 161.017803
94.048414 14.741546 116.870255 64.154936 136.279343 122.592188 161.089136
95.002369 26.622032 118.339570 65.350291 136.885973 122.799535 161.161804
95.956318 38.504681 119.767435 66.546293 137.493121 123.007623 161.235795
96.910265 50.456723 121.153370 67.742936 138.100793 123.216434 161.311099
97.864214 62.536854 122.496794 68.940212 138.708989 123.425948 161.387702
98.818162 74.793158 123.797022 70.138110 139.317708 123.636144 161.465589
99.772104 87.261663 125.053250 71.336619 139.926946 123.846998 161.544743
100.726033 99.965662 126.264553 72.535723 140.536697 124.058482 161.625145
101.679935 112.915912 127.429874 73.735407 141.146951 124.270570 161.706771
102.633798 126.111727 128.548023 74.935657 141.757696 124.483233 161.789601
103.587609 139.542792 129.617674 76.136458 142.368920 124.696441 161.873612
104.541358 153.191306 130.637364 77.337802 142.980613 124.910170 161.958783
105.495039 167.033957 131.605490 78.539685 143.592769 125.124397 162.045097
106.448655 181.043183 132.520314 79.742108 144.205382 125.339102 162.132539
107.402212 195.187437 133.379964 80.945081 144.818453 125.554271 162.221098
108.355724 209.430460 134.182438 82.148615 145.431984 125.769888 162.310763
109.309205 223.730047 134.925611 83.352724 146.045978 125.985941 162.401521
110.262676 238.037084 135.607249 84.557421 146.660435 126.202414 162.493361
111.216155 252.295759 136.225024 85.762719 147.275356 126.419288 162.586262
112.169661 266.445635 136.776536 86.968626 147.890741 126.636540 162.680205
113.123213 280.425735 137.259348 88.175147 148.506585 126.854148 162.775166
114.076830 294.180162 137.671026 89.382289 149.122890 127.072086 162.871121
115.030535 307.664190 138.009188 90.590056 149.739657 127.290333 162.968049
115.984350 320.849562 138.271567 91.798455 150.356893 127.508870 163.065932
116.938300 333.727943 138.456083 93.007493 150.974606 127.727682 163.164756
117.892409 346.312034 138.560929 94.217177 151.592809 127.946753 163.264508
118.846700 358.634464 138.584673 95.427516 152.211513 128.166073 163.365178
119.801194 10.745028 138.526377 96.638514 152.830733 128.385629 163.466755
120.755909 22.706973 138.385722 97.850175 153.450478 128.605407 163.569230
121.710860 34.592905 138.163159 99.062503 154.070759 128.825393 163.672589
122.666059 46.480632 137.860052 100.275496 154.691584 129.045572 163.776821
123.621515 58.449005 137.478824 101.489153 155.312959 129.265926 163.881911
124.577232 70.573632 137.023106 102.703469 155.934887 129.486436 163.987843
125.533211 82.922290 136.497846 103.918435 156.557371 129.707082 164.094601
126.489451 95.549973 135.909403 105.134042 157.180407 129.927841 164.202163
127.445942 108.493765 135.265591 106.350275 157.803993 130.148688 164.310507
128.402674 121.768197 134.575661 107.567119 158.428120 130.369597 164.419612
129.359632 135.362146 133.850236 108.784556 159.052779 130.590547 164.529452
130.316803 149.238632 133.101161 110.002572 159.677963 130.811504 164.640005
131.274175 163.338535 132.341295 111.221156 160.303665 131.032248 164.751252
132.231741 177.588271 131.584240 112.440302 160.929883 131.253112 164.863177
133.189499 191.909977 130.844028 113.660007 161.556616 131.473961 164.975767
134.147453 206.231623 130.134770 114.880276 162.183866 131.694731 165.089010
135.105610 220.494324 129.470311 116.101114 162.811637 131.915415 165.202896
136.063976 234.655223 128.863899 117.322525 163.439929 132.136000 165.317408
137.022561 248.685978 128.327892 118.544512 164.068741 132.356468 165.432529
137.981376 262.568287 127.873528 119.767077 164.698072 132.576800 165.548239
138.940432 276.288489 127.510748 120.990222 165.327918 132.796971 165.664513
139.899741 289.833168 127.248099 122.213945 165.958277 133.016959 165.781329
140.859322 303.187046 127.092690 123.438250 166.589150 133.236740 165.898664
141.819194 316.333619 127.050201 124.663140 167.220541 133.456296 166.016497
142.779380 329.258147 127.124937 125.888621 167.852458 133.675607 166.134814
143.739906 341.951991 127.319903 127.114701 168.484913 133.894660 166.253599
144.700797 354.417029 127.636900 128.341386 169.117917 134.113442 166.372841
145.662079 6.669052 128.076615 129.568684 169.751486 134.331938 166.492530
146.623774 18.739517 128.638716 130.796602 170.385633 134.550137 166.612654
147.585902 30.675567 129.321930 132.025142 171.020369 134.768024 166.733202
148.548480 42.538573 130.124104 133.254305 171.655707 134.985583 166.854161
149.511523 54.401577 131.042259 134.484091 172.291654 135.202796 166.975517
150.475039 66.345874 132.072630 135.714494 172.928217 135.419643 167.097255
151.439038 78.456734 133.210696 136.945508 173.565402 135.636104 167.219355
152.403520 90.818001 134.451217 138.177124 174.203209 135.852155 167.341800
153.368485 103.505217 135.788273 139.409328 174.841640 136.067769 167.464568
154.333927 116.577069 137.215327 140.642104 175.480690 136.282920 167.587637
155.299836 130.065600 138.725297 141.875434 176.120355 136.497578 167.710982
156.266199 143.966758 140.310665 143.109299 176.760629 136.711714 167.834579
157.233002 158.234268 141.963597 144.343678 177.401507 136.925302 167.958407
158.200232 172.780486 143.676092 145.578557 178.042985 137.138317 168.082449
159.167881 187.486700 145.440129 146.813924 178.685063 137.350742 168.206690
160.135940 202.221806 147.247823 148.049771 179.327744 137.562560 168.331118
161.104407 216.864065 149.091561 149.286092 179.971031 137.773756 168.455722
162.073279 231.318850 150.964131 150.522880 180.614923 137.984312 168.580489
163.042552 245.527323 152.858813 151.760128 181.259419 138.194208 168.705400
164.012224 259.465312 154.769457 152.997825 181.904513 138.403418 168.830433
164.982296 273.135282 156.690522 154.235962 182.550201 138.611918 168.955565
165.952771 286.555501 158.617101 155.474530 183.196477 138.819679 169.080771
166.923657 299.749838 160.544909 156.713522 183.843342 139.026676 169.206027
167.894965 312.740244 162.470261 157.952935 184.490796 139.232886 169.331310
168.866713 325.542751 164.390039 159.192768 185.138845 139.438287 169.456593
169.838919 338.166957 166.301637 160.433025 185.787498 139.642861 169.581859
170.811608 350.618358 168.202917 161.673708 186.436766 139.846591 169.707115
171.784801 2.902520 170.092151 162.914823 187.086663 140.049460 169.832359
172.758523 15.029914 171.967972 164.156376 187.737202 140.251453 169.957570
173.732795 27.020309 173.829324 165.398368 188.388397 140.452551 170.082729
174.707636 38.905972 175.675401 166.640802 189.040260 140.652737 170.207823
175.683062 50.733303 177.505622 167.883678 189.692801 140.851990 170.332838
176.659087 62.562895 179.319601 169.126992 190.346027 141.050286 170.457756
177.635720 74.468136 181.117108 170.370739 190.999947 141.247603 170.582560
178.612970 86.532392 182.898032 171.614912 191.654563 141.443912 170.707231
179.590838 98.844550 184.662368 172.859500 192.309879 141.639185 170.831748
180.569325 111.492449 186.410189 174.104491 192.965894 141.833392 170.956087
181.548427 124.553590 188.141635 175.349869 193.622606 142.026500 171.080226
182.528136 138.082873 189.856892 176.595618 194.280013 142.218477 171.204140
183.508441 152.098350 191.556186 177.841720 194.938112 142.409291 171.327805
184.489330 166.568090 193.239768 179.088158 195.596899 142.598911 171.451201
185.470792 181.403647 194.907909 180.334918 196.256374 142.787311 171.574310
186.452813 196.466004 196.560893 181.581988 196.916540 142.974471 171.697120
187.435384 211.586184 198.199004 182.829355 197.577400 143.160370 171.819619
188.418490 226.595533 199.822524 184.077009 198.238953 143.344986 171.941794
189.402117 241.354941 201.431720 185.324934 198.901198 143.528297 172.063628
190.386248 255.772924 203.026843 186.573112 199.564126 143.710272 172.185097
191.370870 269.808930 204.608127 187.821525 200.227729 143.890880 172.306176
192.355970 283.465033 206.175782 189.070156 200.891997 144.070087 172.426839
193.341544 296.772111 207.730001 190.318991 201.556926 144.247863 172.547060
194.327592 309.775773 209.270948 191.568021 202.222514 144.424179 172.666818
195.314121 322.525015 210.798761 192.817242 202.888764 144.599008 172.786093
196.301140 335.064650 212.313544 194.066652 203.555681 144.772327 172.904868
197.288665 347.431447 213.815362 195.316255 204.223276 144.944114 173.023129
198.276713 359.653481 215.304235 196.566053 204.891559 145.114347 173.140862
199.265301 11.751985 216.780134 197.816052 205.560542 145.283006 173.258055
200.254447 23.744891 218.242974 199.066256 206.230238 145.450069 173.374695
201.244170 35.651211 219.692604 200.316672 206.900659 145.615512 173.490768
202.234483 47.495393 221.128803 201.567303 207.571815 145.779311 173.606259
203.225400 59.310979 222.551271 202.818152 208.243714 145.941439 173.721151
204.216933 71.143084 223.959616 204.069218 208.916365 146.101867 173.835425
205.209088 83.049430 225.353351 205.320498 209.589772 146.260564 173.949062
206.201870 95.099771 226.731873 206.571985 210.263938 146.417498 174.062040
207.195283 107.373479 228.094459 207.823671 210.938865 146.572632 174.174335
208.189325 119.954866 229.440245 209.075548 211.614554 146.725932 174.285924
209.183994 132.925602 230.768212 210.327609 212.291003 146.877361 174.396782
210.179285 146.353643 232.077165 211.579845 212.968211 147.026881 174.506884
211.175189 160.278779 233.365712 212.832248 213.646178 147.174457 174.616209
212.171698 174.696689 234.632238 214.084812 214.324904 147.320056 174.724736
213.168802 189.546106 235.874877 215.337528 215.004391 147.463650 174.832450
214.166489 204.705894 237.091474 216.590393 215.684645 147.605213 174.939336
215.164744 220.007660 238.279550 217.843397 216.365668 147.744721 175.045384
216.163546 235.263400 239.436253 219.096530 217.047463 147.882145 175.150576
217.162867 250.299477 240.558309 220.349772 217.730029 148.017456 175.254893
218.162680 264.984414 241.641978 221.603103 218.413360 148.150616 175.358307
219.162955 279.242090 242.682996 222.856499 219.097075 148.281589 175.460791
220.163669 293.049883 243.676523 224.109942 219.781735 148.410336 175.562317
221.164808 306.427175 244.617079 225.363415 220.467220 148.536825 175.662859
222.166364 319.420579 245.498484 226.616913 221.153386 148.661026 175.762399
223.168336 332.090372 246.313795 227.870432 221.840250 148.782912 175.860918
224.170728 344.500079 247.055250 229.123972 222.527825 148.902458 175.958401
225.173548 356.709576 247.714233 230.377538 223.216122 149.019640 176.054835
226.176804 8.771303 248.281266 231.631134 223.905152 149.134436 176.150207
227.180507 20.729023 248.746050 232.884767 224.594926 149.246823 176.244505
228.184668 32.618560 249.097572 234.138444 225.285454 149.356775 176.337714
229.189298 44.470016 249.324308 235.392170 225.976747 149.464267 176.429820
230.194406 56.310929 249.414570 236.645949 226.668813 149.569272 176.520807
231.200000 68.169829 249.357013 237.899787 227.361658 149.671761 176.610657
232.206087 80.079639 249.141366 239.153686 228.055287 149.771702 176.699352
233.212671 92.080393 248.759391 240.407647 228.749705 149.869063 176.786869
234.219755 104.220792 248.206085 241.661669 229.444911 149.963808 176.873187
235.227339 116.558198 247.481075 242.915752 230.140908 150.055904 176.958282
236.235422 129.156580 246.590070 244.169895 230.837696 150.145312 177.042131
237.244002 142.081941 245.546178 245.424096 231.535273 150.232000 177.124710
238.253077 155.394721 244.370783 246.678354 232.233640 150.315932 177.206000
239.262641 169.139049 243.093682 247.932670 232.932798 150.397078 177.285979
240.272690 183.329645 241.752198 249.187045 233.632750 150.475408 177.364632
241.283218 197.938895 240.389199 250.441481 234.333499 150.550898 177.441944
242.294213 212.888630 239.050176 251.695978 235.035048 150.623527 177.517906
243.305660 228.051874 237.779824 252.950535 235.737398 150.693272 177.592504
244.317533 243.267502 236.618694 254.205140 236.440544 150.760109 177.665722
245.329798 258.365358 235.600507 255.459776 237.144471 150.824009 177.737540
246.342416 273.193973 234.750494 256.714417 237.849164 150.884941 177.807930
247.355349 287.641807 234.084877 257.969038 238.554604 150.942873 177.876866
248.368562 301.646757 233.611346 259.223617 239.260775 150.997776 177.944324
249.382032 315.194314 233.330232 260.478137 239.967668 151.049627 178.010283
250.395742 328.308385 233.236041 261.732589 240.675281 151.098406 178.074728
251.409684 341.039409 233.319056 262.986968 241.383616 151.144101 178.137647
252.423854 353.453037 233.566822 264.241273 242.092677 151.186697 178.199030
253.438252 5.620960 233.965383 265.495505 242.802471 151.226184 178.258868
254.452878 17.614270 234.500255 266.749667 243.513005 151.262551 178.317153
255.467737 29.499103 235.157123 268.003762 244.224286 151.295787 178.373876
256.482831 41.334175 235.922320 269.257793 244.936323 151.325880 178.429026
257.498163 53.169821 236.783120 270.511762 245.649120 151.352820 178.482593
258.513737 65.048267 237.727887 271.765671 246.362683 151.376592 178.534565
259.529555 77.004869 238.746140 273.019522 247.077017 151.397183 178.584927
260.545619 89.070079 239.828531 274.273313 247.792123 151.414577 178.633664
261.561930 101.271801 240.966804 275.527046 248.508002 151.428760 178.680760
262.578488 113.637720 242.153708 276.780718 249.224656 151.439713 178.726197
263.595294 126.197114 243.382916 278.034329 249.942082 151.447423 178.769958
264.612347 138.981598 244.648928 279.287879 250.660281 151.451874 178.812026
265.629648 152.024267 245.946982 280.541368 251.379254 151.453056 178.852385
266.647196 165.356810 247.272970 281.794800 252.099001 151.450959 178.891023
267.664992 179.004370 248.623355 283.048177 252.819526 151.445579 178.927931
268.683035 192.978396 249.995105 284.301506 253.540832 151.436916 178.963100
269.701323 207.268460 251.385622 285.554792 254.262923 151.424974 178.996526
270.719847 221.834928 252.792687 286.808036 254.985800 151.409758 179.028205
271.738593 236.605184 254.214407 288.061236 255.709461 151.391275 179.058131
272.757535 251.476020 255.649168 289.314379 256.433895 151.369528 179.086294
273.776637 266.323408 257.095602 290.567445 257.159087 151.344521 179.112679
274.795858 281.018297 258.552552 291.820408 257.885015 151.316254 179.137270
275.815156 295.444520 260.019051 293.073237 258.611659 151.284733 179.160050
276.834492 309.513976 261.494302 294.325905 259.339000 151.249966 179.181005
277.853836 323.175519 262.977656 295.578391 260.067027 151.211970 179.200129
278.873164 336.416544 264.468598 296.830679 260.795735 151.170768 179.217419
279.892463 349.258682 265.966724 298.082756 261.525123 151.126387 179.232876
280.911720 1.750138 267.471732 299.334615 262.255194 151.078858 179.246504
281.930930 13.957114 268.983402 300.586248 262.985951 151.028212 179.258307
282.950087 25.955874 270.501585 301.837649 263.717399 150.974482 179.268287
283.969186 37.826191 272.026198 303.088811 264.449540 150.917703 179.276449
284.988224 49.646231 273.557212 304.339729 265.182378 150.857907 179.282794
286.007200 61.488658 275.094647 305.590396 265.915916 150.795129 179.287325
287.026109 73.417681 276.638562 306.840804 266.650154 150.729404 179.290042
288.044950 85.486855 278.189056 308.090945 267.385094 150.660765 179.290944
289.063722 97.737597 279.746256 309.340812 268.120734 150.589247 179.290029
290.082422 110.198514 281.310320 310.590395 268.857074 150.514884 179.287296
291.101052 122.885694 282.881428 311.839689 269.594112 150.437712 179.282741
292.119611 135.804077 284.459781 313.088686 270.331846 150.357769 179.276363
293.138102 148.949810 286.045600 314.337383 271.070276 150.275095 179.268161
294.156532 162.313201 287.639121 315.585780 271.809403 150.189736 179.258139
295.174906 175.881608 289.240592 316.833878 272.549231 150.101742 179.246303
296.193231 189.641413 290.850271 318.081682 273.289762 150.011168 179.232662
297.211513 203.578323 292.468417 319.329195 274.031002 149.918074 179.217227
298.229753 217.675603 294.095289 320.576422 274.772952 149.822521 179.200012
299.247948 231.910457 295.731138 321.823360 275.515611 149.724574 179.181029
300.266083 246.249476 297.376197 323.070002 276.258969 149.624297 179.160287
301.284138 260.644714 299.030684 324.316334 277.003014 149.521754 179.137793
302.302080 275.032292 300.694789 325.562331 277.747725 149.417007 179.113550
303.319874 289.335080 302.368671 326.807965 278.493079 149.310120 179.087563
304.337481 303.469928 304.052460 328.053206 279.239054 149.201161 179.059836
305.354864 317.358240 305.746242 329.298023 279.985630 149.090204 179.030380
306.371994 330.937236 307.450056 330.542390 280.732795 148.977329 178.999209
307.388847 344.168888 309.163885 331.786285 281.480539 148.862623 178.966345
308.405403 357.044469 310.887641 333.029688 282.228859 148.746175 178.931811
309.421650 9.584391 312.621147 334.272583 282.977753 148.628077 178.895633
310.437574 21.834385 314.364112 335.514951 283.727221 148.508422 178.857837
311.453166 33.859705 316.116113 336.756778 284.477261 148.387301 178.818447
312.468418 45.738802 317.876566 337.998045 285.227872 148.264806 178.777490
313.483321 57.557316 319.644698 339.238736 285.979053 148.141028 178.734987
314.497868 69.402620 321.419509 340.478834 286.730801 148.016057 178.690964
315.512054 81.358775 323.199739 341.718320 287.483114 147.889981 178.645442
316.525873 93.501568 324.983818 342.957176 288.235988 147.762890 178.598442
317.539321 105.893458 326.769817 344.195385 288.989419 147.634870 178.549985
318.552396 118.578523 328.555395 345.432928 289.743402 147.506008 178.500092
319.565097 131.578034 330.337738 346.669791 290.497934 147.376389 178.448782
320.577429 144.887765 332.113499 347.905962 291.253012 147.246102 178.396078
321.589400 158.478387 333.878725 349.141431 292.008637 147.115236 178.342005
322.601021 172.299879 335.628802 350.376196 292.764810 146.983884 178.286590
323.612308 186.289767 337.358382 351.610259 293.521536 146.852144 178.229865
324.623277 200.383431 339.061336 352.843622 294.278820 146.720114 178.171865
325.633942 214.523651 340.730709 354.076290 295.036665 146.587897 178.112626
326.644310 228.666651 342.358700 355.308264 295.795070 146.455594 178.052183
327.654382 242.783153 343.936670 356.539539 296.554027 146.323302 177.990568
328.664149 256.854730 345.455189 357.770104 297.313524 146.191118 177.927810
329.673595 270.867164 346.904122 358.999940 298.073541 146.059135 177.863939
330.682696 284.803253 348.272766 0.229024 298.834054 145.927446 177.798981
331.691424 298.637469 349.550025 1.457330 299.595040 145.796143 177.732963
332.699751 312.334317 350.724641 2.684828 300.356476 145.665323 177.665917
333.707650 325.851114 351.785460 3.911491 301.118342 145.535082 177.597879
334.715097 339.144544 352.721728 5.137293 301.880623 145.405521 177.528889
335.722072 352.179064 353.523417 6.362208 302.643306 145.276744 177.458990
336.728557 4.934756 354.181568 7.586213 303.406385 145.148853 177.388230
337.734539 17.412658 354.688645 8.809285 304.169852 145.021949 177.316656
338.740005 29.636741 355.038896 10.031399 304.933700 144.896131 177.244313
339.744943 41.652805 355.228711 11.252531 305.697925 144.771492 177.171248
340.749341 53.525262 355.256970 12.472655 306.462518 144.648125 177.097503
341.753191 65.332785 355.125357 13.691745 307.227473 144.526116 177.023122
342.756482 77.163458 354.838629 14.909772 307.992781 144.405548 176.948146
343.759208 89.109593 354.404797 16.126710 308.758436 144.286502 176.872615
344.761360 101.261972 353.835191 17.342530 309.524428 144.169054 176.796567
345.762934 113.703085 353.144368 18.557204 310.290749 144.053277 176.720042
346.763927 126.499108 352.349847 19.770707 311.057392 143.939240 176.643075
347.764341 139.690917 351.471645 20.983012 311.824351 143.827011 176.565705
348.764181 153.285531 350.531635 22.194099 312.591622 143.716658 176.487970
349.763459 167.250560 349.552765 23.403953 313.359205 143.608246 176.409912
350.762196 181.514876 348.558194 24.612565 314.127103 143.501845 176.331574
351.760415 195.977608 347.570419 25.819934 314.895322 143.397525 176.253006
352.758141 210.524531 346.610482 27.026061 315.663867 143.295356 176.174256
353.755398 225.047339 345.697307 28.230946 316.432741 143.195406 176.095372
354.752201 239.459588 344.847236 29.434586 317.201937 143.097738 176.016400
355.748555 253.704781 344.073760 30.636973 317.971445 143.002411 175.937379
356.744460 267.755657 343.387450 31.838090 318.741243 142.909478 175.858348
357.739904 281.607007 342.796061 33.037915 319.511310 142.818989 175.779342
358.734875 295.265647 342.304757 34.236425 320.281618 142.730993 175.700399
359.729356 308.740872 341.916415 35.433592 321.052144 142.645540 175.621556
0.723329 322.037641 341.631977 36.629389 321.822863 142.562680 175.542857
1.716781 335.153576 341.450807 37.823788 322.593757 142.482463 175.464346
2.709696 348.079851 341.371024 39.016762 323.364808 142.404940 175.386071
3.702062 0.805180 341.389820 40.208282 324.136002 142.330162 175.308083
4.693867 13.321511 341.503717 41.398317 324.907327 142.258178 175.230432
5.685099 25.629818 341.708798 42.586836 325.678769 142.189031 175.153168
6.675748 37.744676 342.000884 43.773805 326.450319 142.122763 175.076338
7.665802 49.696881 342.375686 44.959188 327.221963 142.059410 174.999987
8.655251 61.534034 342.828909 46.142944 327.993688 141.999002 174.924160
9.644085 73.319403 343.356342 47.325033 328.765482 141.941568 174.848897
10.632293 85.129499 343.953914 48.505412 329.537332 141.887129 174.774237
11.619867 97.050585 344.617739 49.684038 330.309224 141.835706 174.700216
12.606799 109.174057 345.344141 50.860865 331.081145 141.787313 174.626871
13.593085 121.590281 346.129671 52.035847 331.853083 141.741964 174.554234
14.578721 134.380400 346.971118 53.208941 332.625028 141.699668 174.482339
15.563709 147.605832 347.865506 54.380101 333.396970 141.660435 174.411219
16.548057 161.296177 348.810093 55.549287 334.168906 141.624272 174.340907
17.531779 175.437864 349.802367 56.716464 334.940833 141.591189 174.271440
18.514899 189.967671 350.840037 57.881605 335.712757 141.561198 174.202855
19.497447 204.775780 351.921016 59.044689 336.484684 141.534310 174.135195
20.479454 219.720576 353.043413 60.205697 337.256620 141.510540 174.068498
21.460950 234.652313 354.205509 61.364613 338.028565 141.489895 174.002803
22.441958 249.437980 355.405750 62.521414 338.800512 141.472380 173.938140
23.422491 263.979123 356.642728 63.676073 339.572444 141.457993 173.874536
24.402554 278.218366 357.915181 64.828558 340.344337 141.446730 173.812014
25.382146 292.135664 359.221981 65.978829 341.116166 141.438583 173.750596
26.361264 305.738512 0.562133 67.126849 341.887902 141.433548 173.690307
27.339903 319.050546 1.934765 68.272575 342.659522 141.431624 173.631176
28.318059 332.101643 3.339127 69.415965 343.431003 141.432808 173.573232
29.295727 344.920997 4.774579 70.556974 344.202325 141.437102 173.516508
30.272902 357.533515 6.240583 71.695555 344.973471 141.444506 173.461039
31.249581 9.959212 7.736702 72.831656 345.744423 141.455019 173.406858
32.225757 22.214903 9.262584 73.965222 346.515165 141.468639 173.353998
33.201424 34.317339 10.817964 75.096194 347.285682 141.485362 173.302489
34.176573 46.286881 12.402648 76.224507 348.055955 141.505178 173.252361
35.151196 58.150932 14.016514 77.350090 348.825968 141.528077 173.203639
36.125284 69.946574 15.659498 78.472869 349.595703 141.554043 173.156346
37.098826 81.722104 17.331592 79.592765 350.365142 141.583059 173.110502
38.071812 93.537339 19.032831 80.709695 351.134266 141.615103 173.066125
39.044235 105.462660 20.763284 81.823571 351.903059 141.650154 173.023231
40.016087 117.576632 22.523042 82.934304 352.671502 141.688187 172.981834
40.987361 129.961905 24.312209 84.041802 353.439582 141.729176 172.941948
41.958057 142.698931 26.130879 85.145969 354.207284 141.773096 172.903586
42.928176 155.857031 27.979123 86.246711 354.974600 141.819920 172.866761
43.897725 169.482866 29.856967 87.343933 355.741523 141.869626 172.831487
44.866720 183.587526 31.764365 88.437543 356.508053 141.922190 172.797779
45.835183 198.135306 33.701173 89.527454 357.274193 141.977594 172.765658
46.803146 213.038889 35.667108 90.613582 358.039950 142.035822 172.735141
47.770642 228.165426 37.661714 91.695846 358.805331 142.096856 172.706248
48.737703 243.354619 39.684310 92.774164 359.570335 142.160675 172.678991
49.704356 258.444405 41.733947 93.848450 0.334952 142.227253 172.653378
50.670618 273.295910 43.809361 94.918613 1.099165 142.296561 172.629410
51.636503 287.810042 45.908934 95.984556 1.862949 142.368565 172.607087
52.602020 301.932681 48.030661 97.046180 2.626277 142.443236 172.586410
53.567175 315.650295 50.172123 98.103384 3.389124 142.520549 172.567383
54.531976 328.980203 52.330470 99.156061 4.151467 142.600480 172.550016
55.496431 341.959534 54.502418 100.204099 4.913285 142.683011 172.534319
56.460543 354.635485 56.684398 101.247381 5.674559 142.768124 172.520306
57.424316 7.058043 58.872123 102.285782 6.435269 142.855800 172.507989
58.387754 19.275364 61.061407 103.319166 7.195398 142.946020 172.497381
59.350855 31.331528 63.247657 104.347390 7.954926 143.038765 172.488492
60.313617 43.266214 65.426194 105.370299 8.713834 143.134011 172.481329
61.276037 55.115762 67.592338 106.387729 9.472100 143.231734 172.475899
62.238106 66.915153 69.741517 107.399505 10.229704 143.331905 172.472205
63.199818 78.700396 71.869370 108.405440 10.986623 143.434497 172.470247
64.161164 90.510892 73.971832 109.405337 11.742836 143.539477 172.470023
65.122133 102.391378 76.045199 110.398990 12.498320 143.646812 172.471531
66.082718 114.393073 78.086172 111.386180 13.253054 143.756469 172.474765
67.042911 126.573697 80.091877 112.366680 14.007019 143.868413 172.479719
68.002705 138.995977 82.059858 113.340252 14.760198 143.982610 172.486387
68.962100 151.724238 83.988059 114.306650 15.512576 144.099028 172.494765
69.921096 164.818666 85.874793 115.265621 16.264142 144.217635 172.504848
70.879700 178.327058 87.718693 116.216902 17.014893 144.338402 172.516632
71.837928 192.274429 89.518671 117.160224 17.764825 144.461303 172.530118
72.795798 206.651992 91.273864 118.095315 18.513943 144.586315 172.545307
73.753339 221.408403 92.983589 119.021895 19.262252 144.713416 172.562200
74.710579 236.447170 94.647288 119.939680 20.009758 144.842583 172.580796
75.667548 251.633505 96.264491 120.848375 20.756457 144.973789 172.601088
76.624271 266.810982 97.834774 121.747678 21.502342 145.107000 172.623065
77.580770 281.824299 99.357723 122.637277 22.247393 145.242183 172.646710
78.537062 296.541518 100.832916 123.516853 22.991588 145.379301 172.672006
79.493166 310.869589 102.259893 124.386077 23.734903 145.518324 172.698939
80.449099 324.760188 103.638139 125.244609 24.477316 145.659226 172.727501
81.404879 338.206770 104.967067 126.092096 25.218807 145.801986 172.757688
82.360522 351.236085 106.246002 126.928166 25.959356 145.946584 172.789498
83.316042 3.897717 107.474164 127.752429 26.698944 146.093004 172.822931
84.271448 16.254220 108.650666 128.564468 27.437551 146.241226 172.857986
85.226750 28.373166 109.774501 129.363845 28.175158 146.391231 172.894659
86.181950 40.321454 110.844539 130.150095 28.911743 146.542997 172.932947
87.137050 52.161684 111.859529 130.922728 29.647282 146.696501 172.972843
88.092049 63.950262 112.818096 131.681226 30.381751 146.851717 173.014337
89.046941 75.736853 113.718746 132.425044 31.115124 147.008619 173.057420
90.001722 87.564890 114.559872 133.153606 31.847377 147.167176 173.102077
90.956382 99.472853 115.339768 133.866308 32.578482 147.327358 173.148294
91.910912 111.496029 116.056641 134.562516 33.308414 147.489135 173.196056
92.865303 123.668438 116.708632 135.241565 34.037148 147.652474 173.245346
93.819547 136.024535 117.293843 135.902761 34.764662 147.817343 173.296147
94.773638 148.600222 117.810372 136.545380 35.490936 147.983713 173.348444
95.727572 161.432697 118.256350 137.168668 36.215955 148.151555 173.402223
96.681352 174.558657 118.629993 137.771845 36.939708 148.320843 173.457471
97.634982 188.010475 118.929661 138.354102 37.662187 148.491554 173.514178
98.588475 201.810256 119.153929 138.914605 38.383391 148.663665 173.572334
99.541845 215.962132 119.301660 139.452498 39.103321 148.837158 173.631933
100.495114 230.443995 119.372103 139.966901 39.821979 149.012014 173.692965
101.448304 245.200806 119.364981 140.456917 40.539365 149.188209 173.755418
102.401435 260.142362 119.280604 140.921630 41.255475 149.365717 173.819276
103.354530 275.148175 119.119973 141.360115 41.970295 149.544509 173.884516
104.307607 290.080366 118.884896 141.771437 42.683810 149.724551 173.951114
105.260689 304.802404 118.578086 142.154661 43.395999 149.905814 174.019046
106.213799 319.198730 118.203256 142.508849 44.106840 150.088273 174.088294
107.166963 333.189667 117.765189 142.833067 44.816313 150.271906 174.158844
108.120206 346.738078 117.269778 143.126378 45.524400 150.456698 174.230688
109.073553 359.847712 116.724030 143.387845 46.231083 150.642637 174.303820
110.027023 12.555801 116.136034 143.616537 46.936339 150.829709 174.378233
110.980633 24.923222 115.514883 143.811530 47.640148 151.017898 174.453919
111.934393 37.024824 114.870546 143.971919 48.342483 151.207188 174.530870
112.888311 48.941297 114.213706 144.096827 49.043319 151.397560 174.609074
113.842391 60.752933 113.555546 144.185419 49.742626 151.588994 174.688516
114.796634 72.535091 112.907519 144.236912 50.440375 151.781467 174.769183
115.751038 84.355015 112.281103 144.250593 51.136533 151.974954 174.851057
116.705596 96.269705 111.687547 144.225832 51.831069 152.169429 174.934118
117.660303 108.324726 111.137648 144.162104 52.523950 152.364865 175.018348
118.615148 120.553950 110.641542 144.059002 53.215143 152.561235 175.103726
119.570123 132.980338 110.208544 143.916263 53.904616 152.758511 175.190231
120.525217 145.617745 109.847024 143.733787 54.592341 152.956666 175.277843
121.480425 158.473582 109.564341 143.511664 55.278294 153.155676 175.366544
122.435740 171.551854 109.366806 143.250195 55.962453 153.355517 175.456319
123.391164 184.855793 109.259697 142.949919 56.644803 153.556170 175.547152
124.346698 198.389213 109.247296 142.611632 57.325333 153.757616 175.639033
125.302351 212.155760 109.332953 142.236414 58.004035 153.959840 175.731949
126.258131 226.155593 109.519167 141.825643 58.680902 154.162824 175.825889
127.214051 240.379654 109.807667 141.381011 59.355928 154.366549 175.920839
128.170122 254.802527 110.199500 140.904535 60.029105 154.570994 176.016781
129.126358 269.375880 110.695109 140.398557 60.700417 154.776135 176.113693
130.082772 284.025252 111.294400 139.865747 61.369848 154.981941 176.211548
131.039381 298.652884 111.996809 139.309082 62.037377 155.188387 176.310322
131.996205 313.147737 112.801332 138.731831 62.702979 155.395446 176.409991
132.953271 327.401067 113.706563 138.137513 63.366633 155.603098 176.510536
133.910608 341.323193 114.710692 137.529862 64.028317 155.811328 176.611946
134.868245 354.856436 115.811506 136.912770 64.688008 156.020127 176.714209
135.826212 7.981025 117.006365 136.290239 65.345681 156.229482 176.817320
136.784532 20.713829 118.292177 135.666322 66.001308 156.439384 176.921269
137.743226 33.102086 119.665371 135.045075 66.654857 156.649820 177.026046
138.702305 45.214939 121.121867 134.430503 67.306293 156.860774 177.131639
139.661782 57.134958 122.657069 133.826514 67.955578 157.072229 177.238034
140.621661 68.950701 124.265862 133.236869 68.602671 157.284166 177.345215
141.581945 80.750561 125.942639 132.665145 69.247530 157.496562 177.453162
142.542633 92.617597 127.681349 132.114695 69.890108 157.709396 177.561858
143.503720 104.625010 129.475577 131.588620 70.530360 157.922642 177.671280
144.465201 116.832073 131.318648 131.089742 71.168239 158.136275 177.781408
145.427068 129.280656 133.203744 130.620592 71.803697 158.350271 177.892220
146.389309 141.992875 135.124042 130.183396 72.436688 158.564603 178.003695
147.351916 154.970659 137.072848 129.780081 73.067169 158.779249 178.115812
148.314879 168.197924 139.043723 129.412275 73.695101 158.994187 178.228554
149.278193 181.645511 141.030594 129.081320 74.320448 159.209397 178.341907
150.241853 195.278089 143.027840 128.788286 74.943180 159.424863 178.455856
151.205858 209.061339 145.030352 128.533989 75.563272 159.640570 178.570390
152.170207 222.967315 147.033566 128.319010 76.180699 159.856502 178.685496
153.134902 236.976281 149.033474 128.143708 76.795437 160.072642 178.801159
154.099944 251.074397 151.026612 128.008247 77.407461 160.288968 178.917361
155.065335 265.247850 153.010037 127.912610 78.016742 160.505458 179.034081
156.031078 279.475214 154.981291 127.856617 78.623248 160.722086 179.151292
156.997180 293.720566 156.938361 127.839949 79.226944 160.938824 179.268969
157.963651 307.930104 158.879618 127.862156 79.827795 161.155648 179.387089
158.930510 322.034302 160.803784 127.922683 80.425763 161.372537 179.505629
159.897780 335.955964 162.709898 128.020875 81.020813 161.589475 179.624574
160.865489 349.622241 164.597257 128.155992 81.612906 161.806445 179.743911
161.833668 2.977068 166.465374 128.327222 82.202002 162.023395 179.863633
162.802345 15.990433 168.313943 128.533691 82.788057 162.240323 179.983729
163.771544 28.662490 170.142803 128.774471 83.371021 162.457319 180.104191
164.741286 41.022616 171.951911 129.048597 83.950840 162.674319 180.225007
165.711586 53.124962 173.741314 129.355076 84.527453 162.891288 180.346162
166.682454 65.042328 175.511137 129.692897 85.100796 163.108208 180.467639
167.653896 76.859760 177.261554 130.061044 85.670799 163.325058 180.589421
168.625917 88.668483 178.992785 130.458499 86.237392 163.541815 180.711488
169.598514 100.560193 180.705076 130.884251 86.800499 163.758457 180.833818
170.571687 112.621369 182.398688 131.337301 87.360045 163.974959 180.956391
171.545429 124.927258 184.073893 131.816667 87.915951 164.191294 181.079183
172.519733 137.535479 185.730962 132.321384 88.468136 164.407438 181.202173
173.494590 150.479784 187.370160 132.850514 89.016521 164.623364 181.325340
174.469990 163.765235 188.991741 133.403142 89.561029 164.839051 181.448665
175.445924 177.366656 190.595940 133.978388 90.101585 165.054477 181.572131
176.422381 191.231984 192.182971 134.575404 90.638119 165.269623 181.695723
177.399355 205.290911 193.753023 135.193378 91.170566 165.484472 181.819430
178.376835 219.467077 195.306250 135.831535 91.698862 165.699009 181.943238
179.354815 233.690389 196.842768 136.489136 92.222947 165.913215 182.067132
180.333282 247.905761 198.362647 137.165475 92.742755 166.127067 182.191092
181.312226 262.076052 199.865912 137.859880 93.258220 166.340540 182.315090
182.291637 276.179257 201.352536 138.571709 93.769273 166.553606 182.439096
183.271508 290.201813 202.822436 139.300353 94.275842 166.766235 182.563091
184.251839 304.130742 204.275475 140.045231 94.777852 166.978400 182.687064
185.232635 317.947266 205.711454 140.805790 95.275231 167.190077 182.810992
186.213909 331.623829 207.130106 141.581505 95.767901 167.401245 182.934849
187.195680 345.125365 208.531093 142.371871 96.255786 167.611889 183.058619
188.177971 358.414360 209.913987 143.176407 96.738804 167.821993 183.182291
189.160808 11.458113 211.278268 143.994645 97.216869 168.031547 183.305853
190.144213 24.236063 212.623307 144.826132 97.689889 168.240537 183.429296
191.128210 36.745313 213.948351 145.670427 98.157763 168.448948 183.552608
192.112814 49.003375 215.252510 146.527098 98.620382 168.656761 183.675775
193.098041 61.048165 216.534740 147.395726 99.077630 168.863957 183.798779
194.083898 72.935903 217.793828 148.275902 99.529387 169.070512 183.921603
195.070392 84.737765 219.028368 149.167227 99.975523 169.276401 184.044226
196.057525 96.535866 220.236746 150.069316 100.415905 169.481598 184.166626
197.045297 108.418821 221.417108 150.981797 100.850397 169.686075 184.288782
198.033706 120.476701 222.567337 151.904307 101.278856 169.889804 184.410669
199.022748 132.795038 223.685021 152.836498 101.701139 170.092756 184.532266
200.012417 145.447529 224.767419 153.778032 102.117097 170.294903 184.653550
201.002705 158.487486 225.811419 154.728584 102.526581 170.496218 184.774500
201.993604 171.938958 226.813502 155.687840 102.929443 170.696675 184.895098
202.985104 185.789522 227.769694 156.655502 103.325536 170.896251 185.015326
203.977194 199.987654 228.675516 157.631283 103.714716 171.094925 185.135171
204.969862 214.447255 229.525939 158.614914 104.096843 171.292677 185.254620
205.963093 229.059796 230.315330 159.606135 104.471777 171.489485 185.373659
206.956867 243.711348 231.037411 160.604701 104.839381 171.685325 185.492269
207.951159 258.299386 231.685228 161.610377 105.199512 171.880168 185.610427
208.945946 272.744455 232.251134 162.622941 105.552026 172.073980 185.728106
209.941206 286.994367 232.726808 163.642185 105.896778 172.266727 185.845277
210.936921 301.021682 233.103309 164.667914 106.233618 172.458375 185.961913
211.933083 314.817133 233.371194 165.699947 106.562400 172.648896 186.077988
212.929692 328.381951 233.520705 166.738117 106.882972 172.838265 186.193485
213.926755 341.721356 233.542072 167.782267 107.195181 173.026460 186.308386
214.924284 354.840443 233.425947 168.832250 107.498870 173.213463 186.422679
215.922294 7.742780 233.164006 169.887922 107.793876 173.399257 186.536353
216.920802 20.431380 232.749735 170.949144 108.080027 173.583824 186.649396
217.919827 32.911261 232.179403 172.015780 108.357144 173.767146 186.761795
218.919381 45.192671 231.453192 173.087691 108.625039 173.949201 186.873537
219.919478 57.294132 230.576392 174.164741 108.883514 174.129966 186.984604
220.920127 69.244726 229.560514 175.246792 109.132364 174.309414 187.094978
221.921333 81.085332 228.424116 176.333705 109.371378 174.487515 187.204638
222.923101 92.868794 227.193093 177.425344 109.600337 174.664240 187.313562
223.925431 104.659100 225.900197 178.521572 109.819021 174.839557 187.421726
224.928323 116.529618 224.583677 179.622255 110.027202 175.013434 187.529108
225.931775 128.560302 223.285070 180.727261 110.224653 175.185837 187.635683
226.935783 140.833626 222.046413 181.836459 110.411146 175.356734 187.741430
227.940343 153.428826 220.907279 182.949723 110.586450 175.526093 187.846326
228.945450 166.414150 219.902129 184.066927 110.750339 175.693883 187.950351
229.951098 179.837180 219.058359 185.187950 110.902589 175.860075 188.053488
230.957279 193.714230 218.395267 186.312673 111.042982 176.024643 188.155719
231.963982 208.021146 217.923955 187.440983 111.171309 176.187561 188.257032
232.971195 222.688954 217.647982 188.572767 111.287371 176.348804 188.357412
233.978896 237.607719 217.564527 189.707912 111.390976 176.508345 188.456844
234.987057 252.639757 217.665803 190.846310 111.481943 176.666152 188.555307
235.995642 267.639648 217.940488 191.987849 111.560099 176.822187 188.652775
237.004614 282.475333 218.375031 193.132427 111.625276 176.976409 188.749215
238.013939 297.044273 218.954747 194.279946 111.677320 177.128780 188.844600
239.023589 311.281143 219.664676 195.430322 111.716085 177.279263 188.938902
240.033550 325.157154 220.490203 196.583482 111.741438 177.427828 189.032101
241.043813 338.673586 221.417481 197.739361 111.753255 177.574449 189.124180
242.054379 351.852819 222.433685 198.897905 111.751420 177.719105 189.215127
243.065254 4.729510 223.527146 200.059058 111.735823 177.861774 189.304932
244.076443 17.343470 224.687393 201.222772 111.706362 178.002436 189.393584
245.087957 29.734831 225.905129 202.388993 111.662944 178.141069 189.481070
246.099802 41.941472 227.172177 203.557672 111.605482 178.277649 189.567378
247.111986 53.998363 228.481395 204.728755 111.533900 178.412150 189.652492
248.124514 65.938354 229.826578 205.902186 111.448133 178.544542 189.736396
249.137391 77.793896 231.202371 207.077909 111.348131 178.674796 189.819070
250.150617 89.599220 232.604163 208.255865 111.233858 178.802878 189.900494
251.164195 101.392535 234.028007 209.435996 111.105300 178.928754 189.980647
252.178124 113.217883 235.470532 210.618240 110.962462 179.052390 190.059505
253.192403 125.126318 236.928872 211.802537 110.805377 179.173751 190.137048
254.207030 137.176138 238.400600 212.988828 110.634103 179.292802 190.213255
255.222002 149.431850 239.883667 214.177054 110.448728 179.409509 190.288106
256.237319 161.961508 241.376353 215.367156 110.249376 179.523840 190.361582
257.252978 174.832025 242.877225 216.559077 110.036203 179.635765 190.433667
258.268976 188.102082 244.385090 217.752761 109.809405 179.745253 190.504345
259.285308 201.812604 245.898969 218.948152 109.569221 179.852278 190.573606
260.301969 215.975555 247.418063 220.145195 109.315932 179.956814 190.641437
261.318944 230.563074 248.941725 221.343832 109.049867 180.058834 190.707827
262.336213 245.500472 250.469439 222.544001 108.771399 180.158309 190.772761
263.353743 260.667237 252.000795 223.745636 108.480947 180.255204 190.836219
264.371493 275.908861 253.535480 224.948665 108.178972 180.349481 190.898175
265.389417 291.058446 255.073261 226.153021 107.865980 180.441099 190.958602
266.407473 305.962481 256.613987 227.358643 107.542514 180.530021 191.017472
267.425626 320.502816 258.157577 228.565478 107.209160 180.616214 191.074768
268.443854 334.608713 259.704016 229.773491 106.866535 180.699655 191.130474
269.462142 348.257524 261.253346 230.982651 106.515288 180.780326 191.184584
270.480485 1.466856 262.805653 232.192936 106.156092 180.858209 191.237091
271.498880 14.282738 264.361064 233.404326 105.789642 180.933290 191.287992
272.517327 26.767659 265.919734 234.616802 105.416650 181.005552 191.337280
273.535826 38.990626 267.481844 235.830344 105.037845 181.074977 191.384949
274.554378 51.019972 269.047597 237.044931 104.653972 181.141546 191.430989
275.572982 62.918782 270.617209 238.260541 104.265789 181.205237 191.475391
276.591639 74.742513 272.190913 239.477152 103.874063 181.266027 191.518141
277.610348 86.538345 273.768949 240.694737 103.479573 181.323892 191.559227
278.629107 98.345903 275.351566 241.913273 103.083101 181.378806 191.598634
279.647916 110.199041 276.939017 243.132732 102.685436 181.430744 191.636348`;
let swissReferenceRows = null;
function getSwissReferenceAt(date) {
  const dayFloat = (date.getTime() - SWISS_REFERENCE_START) / 86400000;
  if (!Number.isFinite(dayFloat) || dayFloat < 0 || dayFloat > SWISS_REFERENCE_COUNT - 1) return null;
  if (!swissReferenceRows) {
    swissReferenceRows = SWISS_REFERENCE_DAILY.trim().split("\n").map(line => line.trim().split(/\s+/).map(Number));
    if (swissReferenceRows.length !== SWISS_REFERENCE_COUNT ||
        swissReferenceRows.some(row => row.length !== 7 || row.some(x => !Number.isFinite(x) || x < 0 || x >= 360))) {
      swissReferenceRows = null;
      throw new Error("Ungültige Swiss-Referenzdaten");
    }
  }
  const i = Math.floor(dayFloat), fraction = dayFloat - i;
  const first = swissReferenceRows[i];
  const second = swissReferenceRows[Math.min(i + 1, SWISS_REFERENCE_COUNT - 1)];
  const result = {};
  BODY_META.forEach((body, j) => {
    // Kürzester Winkelweg berücksichtigt 0/360° und Rückläufigkeit.
    const delta = ((second[j] - first[j] + 540) % 360) - 180;
    result[body.name] = (first[j] + fraction * delta + 360) % 360;
  });
  return { values: result, interpolated: fraction > 0.00000001 };
}
function runEphemerisSelfTest() {
  ephemerisTestVisible = true;
  ephemerisTestOutput.style("display", "block");
  if (!ephemerisReady || typeof Astronomy === "undefined") {
    ephemerisTestOutput.elt.textContent = "Astronomy Engine noch nicht geladen.";
    return;
  }
  try {
    const date = getEffectiveNow();
    const reference = getSwissReferenceAt(date);
    const lines = ["EPHEMERIDEN-SELBSTTEST (OFFLINE)",
      `Gewählt: ${formatDateDE(date)} ${formatTime(date)} (lokal)`,
      `UTC: ${date.toISOString().slice(0, 16).replace("T", " ")}`, ""];
    const calculated = {};
    let maxDiff = 0;
    for (const name of Object.keys(EPHEMERIS_REFERENCE)) {
      const body = ({ Sonne: "Sun", Mond: "Moon", Merkur: "Mercury", Venus: "Venus",
        Mars: "Mars", Jupiter: "Jupiter", Saturn: "Saturn" })[name];
      const value = eclipticLongitudeAt(body, date);
      calculated[name] = value;
      if (reference) {
        const diff = angularDiff(value, reference.values[name]) * 60;
        maxDiff = Math.max(maxDiff, diff);
        lines.push(`${name}: Engine ${value.toFixed(4)}° | Swiss ${reference.values[name].toFixed(4)}° | Δ ${diff.toFixed(2)}′`);
      } else {
        lines.push(`${name}: ${value.toFixed(4)}°`);
      }
    }
    lines.push("");
    const actual = computeAspects(BODY_META.map(m => ({ ...m, lon: calculated[m.name] })));
    lines.push(`ASPEKTE (Astronomy Engine: ${actual.length})`);
    for (const a of actual) lines.push(`${a.nameA}/${a.nameB}: ${a.name} (Orb ${a.orbDiff.toFixed(2)}°)`);
    if (!actual.length) lines.push("Keine innerhalb der festgelegten Orben.");
    if (reference) {
      const expected = computeAspects(BODY_META.map(m => ({ ...m, lon: reference.values[m.name] })));
      const key = a => `${a.nameA}/${a.nameB}/${a.name}`;
      const aKeys = new Set(actual.map(key)), eKeys = new Set(expected.map(key));
      const missing = expected.filter(a => !aKeys.has(key(a)));
      const additional = actual.filter(a => !eKeys.has(key(a)));
      lines.push("", `Max. Positionsdifferenz: ${maxDiff.toFixed(2)}′`);
      lines.push(`Aspekte: ${!missing.length && !additional.length ? "ÜBEREINSTIMMEND" : "UNTERSCHIEDE"} (Engine ${actual.length}, Swiss ${expected.length})`);
      for (const a of missing) lines.push(`Fehlt in Engine: ${a.nameA}/${a.nameB} ${a.name}`);
      for (const a of additional) lines.push(`Nur in Engine: ${a.nameA}/${a.nameB} ${a.name}`);
      lines.push(reference.interpolated
        ? "ACHTUNG: Swiss-Tageswerte linear interpoliert. Abweichungen sind kein exaktes Genauigkeitsmaß."
        : "Exakter Referenzzeitpunkt: 12:00 UTC; Swiss-Werte aus CSV.");
      lines.push("Quelle: Swiss Ephemeris 3, von Karl bereitgestellte Daten 2015–2039.");
    } else {
      lines.push("", "Keine Swiss-Referenz für diesen Zeitpunkt.",
        "Abdeckung: 01.01.2015 12:00 bis 31.12.2039 12:00 UTC.");
    }
    ephemerisTestOutput.elt.textContent = lines.join("\n");
  } catch (err) {
    ephemerisTestOutput.elt.textContent = "Selbsttest fehlgeschlagen: " + (err?.message || String(err));
    console.error(err);
  }
}
function positionEphemerisTestControls(layout) {
  if (!ephemerisTestButton) return;
  const x = layout.pad;
  const headingY = layout.sections.selfTest.y;
  const buttonY = headingY + layout.lineH + 10;
  ephemerisTestButton.position(x, buttonY);
  ephemerisTestButton.size(Math.min(265, width - 2 * x), 32);
  ephemerisTestOutput.position(x, buttonY + 40);
  ephemerisTestOutput.size(width - 2 * x, 435);
}
function positionLocalTarotControls(layout) {
  if (!localTarotButton) return;
  // Buttons unterhalb der Kartenbilder, mit 20 px Luft.
  const tarot = layout.sections.tarotDay;
  const extra = tarotPermissionNeeded ? 36 : 0;
  const y = tarot.y + layout.lineH * 3 + 8 + extra + tarot.stripMetrics.cardH + 20;
  const x = layout.pad;
  const w = Math.max(140, Math.min(220, width * 0.53));
  localTarotButton.position(x, y);
  localTarotButton.size(w, 30);
  localTarotClearButton.position(x + w + 8, y);
  localTarotClearButton.size(Math.max(105, Math.min(140, width - x * 2 - w - 8)), 30);
  localTarotAccessButton.position(x, tarot.y + layout.lineH * 3 + 8);
  localTarotAccessButton.size(Math.min(240, width - x * 2), 30);
}
function parseEventDateBound(rawStr, isEnd = false) {
  if (!rawStr || typeof rawStr !== "string") return null;
  const trimmed = rawStr.trim();
  if (!trimmed) return null;

  const dateOnlyMatch = trimmed.match(/^(\d{4})-(\d{1,2})-(\d{1,2})$/);
  if (dateOnlyMatch) {
    const yr = Number(dateOnlyMatch[1]);
    const mo = Number(dateOnlyMatch[2]) - 1;
    const da = Number(dateOnlyMatch[3]);
    if (isEnd) {
      return new Date(yr, mo, da, 23, 59, 59, 999);
    }
    return new Date(yr, mo, da, 0, 0, 0, 0);
  }

  const dtMatch = trimmed.match(
    /^(\d{4})-(\d{1,2})-(\d{1,2})[T ](\d{1,2}):(\d{1,2})(?::(\d{1,2}))?$/
  );
  if (dtMatch) {
    const yr = Number(dtMatch[1]);
    const mo = Number(dtMatch[2]) - 1;
    const da = Number(dtMatch[3]);
    const hr = Number(dtMatch[4]);
    const mi = Number(dtMatch[5]);
    const se = dtMatch[6] ? Number(dtMatch[6]) : (isEnd ? 59 : 0);
    return new Date(yr, mo, da, hr, mi, se, isEnd ? 999 : 0);
  }

  const fallbackMs = Date.parse(trimmed);
  return Number.isNaN(fallbackMs) ? null : new Date(fallbackMs);
}

function isEventActiveAt(item, now) {
  if (!item || typeof item !== "object") return false;

  const recur = String(item.wiederkehrend || "").trim().toLowerCase();
  if (recur === "jaehrlich" || recur === "jährlich" || recur === "yearly") {
    const rawDatum = String(item.datum || item.von || "").trim();
    const mmddMatch = rawDatum.match(/^(?:(\d{4})-)?(\d{1,2})-(\d{1,2})$/);
    if (mmddMatch) {
      const targetMonth = Number(mmddMatch[2]);
      const targetDay = Number(mmddMatch[3]);
      return (now.getMonth() + 1) === targetMonth && now.getDate() === targetDay;
    }
  }

  const startDate = parseEventDateBound(item.von || item.start || item.datum, false);
  const endDate = parseEventDateBound(item.bis || item.ende || item.von || item.start || item.datum, true);

  if (startDate || endDate) {
    const t = now.getTime();
    const afterStart = !startDate || t >= startDate.getTime();
    const beforeEnd = !endDate || t <= endDate.getTime();
    return afterStart && beforeEnd;
  }

  return Boolean(item.aktiv);
}

function updatePlayButtonAppearance() {
  if (!playBtn) return;
  if (isPlaying) {
    playBtn.html("❚❚ Pause");
    playBtn.style("background", "#4a3314");
    playBtn.style("color", "#ffd478");
    playBtn.style("border", "1px solid #c99438");
  } else {
    playBtn.html("▶ Play");
    playBtn.style("background", "#1a3b2e");
    playBtn.style("color", "#9df0be");
    playBtn.style("border", "1px solid #448f68");
  }
}

function togglePlayState() {
  if (!isPlaying) {
    if (!customDateTime) {
      customDateTime = new Date(Date.now() + simOffsetMinutes * 60000);
      simOffsetMinutes = 0;
    }
    isPlaying = true;
    lastPlayTickMs = millis();
    const spd = PLAY_SPEEDS[playSpeedIndex] || PLAY_SPEEDS[1];
    scanStatusText = `Wiedergabe aktiv (${spd.label}) – Pause stoppt die Zeit`;
  } else {
    isPlaying = false;
    lastPlayTickMs = null;
    scanStatusText = `Wiedergabe pausiert bei ${formatDateDE(getEffectiveNow())} ${formatTime(getEffectiveNow())}`;
  }
  updatePlayButtonAppearance();
}

function advanceSimulationTime() {
  if (!isPlaying) {
    lastPlayTickMs = null;
    return;
  }

  const nowMs = millis();
  if (lastPlayTickMs === null) {
    lastPlayTickMs = nowMs;
    return;
  }

  const dtSec = max(0, (nowMs - lastPlayTickMs) / 1000);
  lastPlayTickMs = nowMs;

  const spd = PLAY_SPEEDS[playSpeedIndex] || PLAY_SPEEDS[1];
  const deltaMinutes = dtSec * spd.simMinutesPerSec;
  if (deltaMinutes <= 0) return;

  if (customDateTime) {
    customDateTime = new Date(customDateTime.getTime() + deltaMinutes * 60000);
  } else {
    simOffsetMinutes += deltaMinutes;
  }

  if (
    dateTimeInput?.elt &&
    document.activeElement !== dateTimeInput.elt &&
    nowMs - lastInputSyncMs >= 250
  ) {
    lastInputSyncMs = nowMs;
    const formatted = toLocalDateTimeInputValue(getEffectiveNow());
    if (dateTimeInput.elt.value !== formatted) {
      syncedInputValue = formatted;
      ignoreNextInputSync = true;
      dateTimeInput.elt.value = formatted;
      setTimeout(() => {
        ignoreNextInputSync = false;
      }, 40);
    }
  }
}

function syncLocationInputs(loc) {
  if (latInput?.elt) latInput.elt.value = Number(loc.lat).toFixed(4);
  if (lonInput?.elt) lonInput.elt.value = Number(loc.lon).toFixed(4);
  if (locNameInput?.elt) locNameInput.elt.value = loc.name || "";
}

function applyManualCoordinates() {
  const rawLat = String(latInput?.elt?.value ?? "").trim().replace(",", ".");
  const rawLon = String(lonInput?.elt?.value ?? "").trim().replace(",", ".");
  const rawName = String(locNameInput?.elt?.value ?? "").trim();

  const lat = Number(rawLat);
  const lon = Number(rawLon);

  if (!Number.isFinite(lat) || lat < -90 || lat > 90) {
    scanStatusText = "Ort ungültig: Breitengrad muss zwischen -90° und +90° liegen";
    return;
  }
  if (!Number.isFinite(lon) || lon < -180 || lon > 180) {
    scanStatusText = "Ort ungültig: Längengrad muss zwischen -180° und +180° liegen";
    return;
  }

  const name = rawName || `${lat.toFixed(2)}°, ${lon.toFixed(2)}°`;
  activeLocation = { name, lat, lon };
  syncLocationInputs(activeLocation);
  scanStatusText = `Ort gesetzt: ${name} (${lat.toFixed(4)}° N/S, ${lon.toFixed(4)}° O/W)`;
}

function requestGpsLocation() {
  if (!navigator.geolocation) {
    scanStatusText = "GPS wird von diesem Browser nicht unterstützt – Koordinaten manuell angeben";
    return;
  }

  scanStatusText = "Ermittle GPS-Standort...";
  navigator.geolocation.getCurrentPosition(
    (pos) => {
      const lat = pos.coords.latitude;
      const lon = pos.coords.longitude;
      const acc = Math.round(pos.coords.accuracy || 0);
      activeLocation = {
        name: "GPS-Standort",
        lat,
        lon
      };
      syncLocationInputs(activeLocation);
      scanStatusText = `GPS aktiv: ${lat.toFixed(4)}°, ${lon.toFixed(4)}° (±${acc} m)`;
    },
    (err) => {
      const reason = err?.message ? ` (${err.message})` : "";
      scanStatusText = `GPS nicht verfügbar${reason} – Breiten-/Längengrad manuell eingeben`;
    },
    {
      enableHighAccuracy: true,
      timeout: 12000,
      maximumAge: 60000
    }
  );
}

function wrapTextLines(str, maxWidth, fontSize) {
  if (!str) return [];
  push();
  textSize(fontSize);

  const paragraphs = String(str).split("\n");
  const lines = [];

  for (const para of paragraphs) {
    const words = para.trim().split(/\s+/).filter(Boolean);
    if (words.length === 0) continue;

    let current = "";
    for (const word of words) {
      if (textWidth(word) > maxWidth) {
        if (current) {
          lines.push(current);
          current = "";
        }
        let chunk = "";
        for (const ch of word) {
          const testChunk = chunk + ch;
          if (textWidth(testChunk) > maxWidth && chunk.length > 0) {
            lines.push(chunk);
            chunk = ch;
          } else {
            chunk = testChunk;
          }
        }
        current = chunk;
        continue;
      }

      const candidate = current ? `${current} ${word}` : word;
      if (textWidth(candidate) <= maxWidth) {
        current = candidate;
      } else {
        if (current) lines.push(current);
        current = word;
      }
    }
    if (current) lines.push(current);
  }

  pop();
  return lines;
}

function normalizeToken(s) {
  return String(s || "").trim().toLowerCase();
}

function aspectMatchesSpecificPair(aspectObj, specString) {
  const parts = String(specString || "")
    .trim()
    .split(/\s+/)
    .filter(Boolean);
  if (parts.length < 3) return false;

  const targetAspectName = normalizeToken(parts[0]);
  const targetPlanets = parts.slice(1).map(normalizeToken);
  if (targetPlanets.length < 2) return false;

  if (normalizeToken(aspectObj.name) !== targetAspectName) return false;

  const pA = normalizeToken(aspectObj.nameA);
  const pB = normalizeToken(aspectObj.nameB);
  return (
    (pA === targetPlanets[0] && pB === targetPlanets[1]) ||
    (pA === targetPlanets[1] && pB === targetPlanets[0])
  );
}

function normalizeRulesData(data) {
  const rawList = Array.isArray(data) ? data : (Array.isArray(data?.operations) ? data.operations : []);
  const cleaned = rawList
    .filter(item => item && typeof item.name === "string" && item.name.trim().length > 0)
    .map(item => ({
      name: item.name.trim(),
      minGoodScore: typeof item.minGoodScore === "number" ? item.minGoodScore : 3,
      factors: Array.isArray(item.factors) ? item.factors : []
    }));
  return cleaned.length > 0 ? cleaned : FALLBACK_OPERATION_RULES.map(r => ({ ...r }));
}

function refreshMagicSelectOptions(preferredName = null) {
  if (!magicSelect || !magicSelect.elt) return;
  const currentSel = preferredName || magicSelect.elt.value;
  const selectEl = magicSelect.elt;
  while (selectEl.options.length > 0) {
    selectEl.remove(0);
  }
  for (const rule of OPERATION_RULES) {
    magicSelect.option(rule.name);
  }
  if (OPERATION_RULES.some(r => r.name === currentSel)) {
    magicSelect.selected(currentSel);
  } else if (OPERATION_RULES.length > 0) {
    magicSelect.selected(OPERATION_RULES[0].name);
  }
}

async function fetchExternalRules() {
  const url = `${RULES_URL}?t=${Date.now()}`;
  try {
    const resp = await fetch(url, { cache: "no-store" });
    if (!resp.ok) throw new Error(`HTTP ${resp.status}`);
    const json = await resp.json();
    OPERATION_RULES = normalizeRulesData(json);
    refreshMagicSelectOptions();
    return true;
  } catch (_err) {
    return false;
  }
}

function applyScrollablePageStyle(canvasEl) {
  document.documentElement.style.margin = "0";
  document.documentElement.style.padding = "0";
  document.documentElement.style.width = "100%";
  document.documentElement.style.minHeight = "100%";
  document.documentElement.style.overflowX = "hidden";
  document.documentElement.style.overflowY = "auto";
  document.documentElement.style.background = "#0b0f17";

  document.body.style.margin = "0";
  document.body.style.padding = "0";
  document.body.style.width = "100%";
  document.body.style.minHeight = "100%";
  document.body.style.overflowX = "hidden";
  document.body.style.overflowY = "auto";
  document.body.style.background = "#0b0f17";

  if (canvasEl && canvasEl.elt) {
    canvasEl.elt.style.display = "block";
    canvasEl.elt.style.position = "static";
    canvasEl.elt.style.zIndex = "1";
    canvasEl.elt.style.margin = "0";
    canvasEl.elt.style.padding = "0";
  }
}

function toLocalDateTimeInputValue(d) {
  const pad2 = (n) => String(n).padStart(2, "0");
  const yearStr = String(d.getFullYear()).padStart(4, "0");
  return `${yearStr}-${pad2(d.getMonth() + 1)}-${pad2(d.getDate())}T${pad2(d.getHours())}:${pad2(d.getMinutes())}`;
}

function setManualDateTime(targetDate) {
  const cleanDate = new Date(
    targetDate.getFullYear(),
    targetDate.getMonth(),
    targetDate.getDate(),
    targetDate.getHours(),
    targetDate.getMinutes(),
    0,
    0
  );
  customDateTime = cleanDate;
  simOffsetMinutes = 0;
  lastPlayTickMs = isPlaying ? millis() : null;

  const formatted = toLocalDateTimeInputValue(cleanDate);
  syncedInputValue = formatted;
  if (dateTimeInput && dateTimeInput.elt && dateTimeInput.elt.value !== formatted) {
    ignoreNextInputSync = true;
    dateTimeInput.elt.value = formatted;
    setTimeout(() => {
      ignoreNextInputSync = false;
    }, 50);
  }
}

function jumpToDateTime(targetDate) {
  setManualDateTime(targetDate);
}

function parseLocalDateTimeString(val) {
  if (!val) return null;
  if (val instanceof Date && !isNaN(val.getTime())) {
    return val;
  }
  if (typeof val !== "string") return null;

  const trimmed = val.trim().replace(" ", "T");
  const match = trimmed.match(
    /^(\d{4,6})-(\d{1,2})-(\d{1,2})T(\d{1,2}):(\d{1,2})(?::(\d{1,2}(?:[.,]\d+)?))?(?:Z|[+-]\d{2}:?\d{2})?$/i
  );
  if (!match) return null;

  const year = Number(match[1]);
  const month = Number(match[2]);
  const day = Number(match[3]);
  const hour = Number(match[4]);
  const minute = Number(match[5]);
  const second = match[6] ? floor(Number(match[6].replace(",", "."))) : 0;

  if (month < 1 || month > 12 || day < 1 || day > 31 || hour > 23 || minute > 59 || second > 59) {
    return null;
  }

  const dt = new Date(year, month - 1, day, hour, minute, second, 0);
  if (
    dt.getFullYear() !== year ||
    dt.getMonth() !== month - 1 ||
    dt.getDate() !== day
  ) {
    return null;
  }
  return dt;
}

function applyDateTimeInputValue() {
  if (ignoreNextInputSync) return;
  if (!dateTimeInput || !dateTimeInput.elt) return;

  const rawVal = dateTimeInput.elt.value;
  if (!rawVal) {
    syncedInputValue = "";
    customDateTime = null;
    simOffsetMinutes = 0;
    return;
  }

  const parsed = parseLocalDateTimeString(rawVal);
  if (parsed) {
    const clean = new Date(
      parsed.getFullYear(),
      parsed.getMonth(),
      parsed.getDate(),
      parsed.getHours(),
      parsed.getMinutes(),
      0,
      0
    );
    const formatted = toLocalDateTimeInputValue(clean);
    if (formatted !== syncedInputValue || !customDateTime) {
      customDateTime = clean;
      simOffsetMinutes = 0;
      syncedInputValue = formatted;
      lastPlayTickMs = isPlaying ? millis() : null;
    }
  }
}

function findOptimalOperationTime(startDate, operationName, horizonDays = 30, stepMinutes = 30) {
  if (!ephemerisReady) return null;
  const stepMs = stepMinutes * 60000;
  const maxSteps = floor((horizonDays * 24 * 60) / stepMinutes);
  const baseMs = startDate.getTime();

  let best = null;

  for (let i = 1; i <= maxSteps; i++) {
    const candidate = new Date(baseMs + i * stepMs);
    const candidateState = computeSkyState(candidate, activeLocation);
    const evaluated = evaluateOperations(candidateState, candidate);
    const hit = evaluated.find(op => op.name === operationName);
    if (!hit) continue;

    if (!best || hit.score > best.op.score) {
      best = { date: candidate, op: hit, steps: i };
    }
  }

  return best;
}

// Suchmodus: "Stunde" sucht nur die nächste Stunde des gewählten Planeten.
// "Beliebig" sucht den nächsten Aspekt mit diesem Planeten, unabhängig
// vom Herrscher der Planetenstunde. Benannte Aspekte filtern zusätzlich den Typ.
function findPlanetAspectTime(startDate, planetName, aspectName, horizonDays = 30, stepMinutes = 30) {
  if (!ephemerisReady) return null;
  const stepMs = stepMinutes * 60000;
  const maxSteps = Math.floor((horizonDays * 24 * 60) / stepMinutes);
  const baseMs = startDate.getTime();
  const hourOnly = aspectName === "Stunde";
  const anyAspect = aspectName === "Beliebig";

  for (let i = 1; i <= maxSteps; i++) {
    const candidate = new Date(baseMs + i * stepMs);
    const st = computeSkyState(candidate, activeLocation);
    if (hourOnly) {
      if (st.hourPlanet === planetName) {
        return { date: candidate, state: st, matchedAspect: null, mode: "Stunde" };
      }
      continue;
    }
    const match = (st.aspects || []).find(a =>
      (a.nameA === planetName || a.nameB === planetName) &&
      (anyAspect || a.name === aspectName)
    );
    if (match) {
      return { date: candidate, state: st, matchedAspect: match, mode: "Aspekt" };
    }
  }
  return null;
}

function getSelectedHorizonDays() {
  const label = horizonSelect?.elt?.value || "";
  const found = SCAN_HORIZONS.find(h => h.label === label);
  return found ? found.days : 30;
}

// Trefferlisten bleiben pro Button erhalten, bis Suchparameter oder manuelle Zeit wechseln.
const sequentialSearch = { magic: null, planet: null };
let sequentialSearchJump = false;

function sequentialSearchBase(kind, signature) {
  const old = sequentialSearch[kind];
  if (old && old.signature === signature) return old;
  const fresh = { signature, origin: new Date(getEffectiveNow()), hits: [], index: -1, exhausted: false };
  sequentialSearch[kind] = fresh;
  return fresh;
}

function nextSequentialHit(session, finder) {
  if (session.index + 1 < session.hits.length) {
    return session.hits[++session.index];
  }
  if (!session.exhausted) {
    const next = finder(session);
    if (next) {
      session.hits.push(next);
      session.index++;
      return next;
    }
    session.exhausted = true;
  }
  if (session.hits.length) {
    session.index = 0;
    return session.hits[0];
  }
  return null;
}

function sequentialJump(date) {
  sequentialSearchJump = true;
  try { jumpToDateTime(date); }
  finally { sequentialSearchJump = false; }
}

async function runMagicScan() {
  if (isPlaying) {
    isPlaying = false;
    lastPlayTickMs = null;
    updatePlayButtonAppearance();
  }
  const chosenOpName = magicSelect?.elt?.value || OPERATION_RULES[0]?.name || "";
  const horizonDays = getSelectedHorizonDays();
  const signature = JSON.stringify([chosenOpName, horizonDays, activeLocation.lat, activeLocation.lon]);
  // Pro Auswahl und Ausgangszeit genau ein globales Optimum im gesamten Zeitraum.
  // Wiederholtes Scannen zeigt denselben Treffer statt weitere Treffer zu suchen.
  if (!sequentialSearch.magic || sequentialSearch.magic.signature !== signature) {
    scanStatusText = "Lade Regeln & scanne...";
    await fetchExternalRules();
  }
  const session = sequentialSearchBase("magic", signature);
  if (!session.exhausted) {
    const hit = findOptimalOperationTime(session.origin, chosenOpName, horizonDays, 30);
    session.hits = hit ? [hit] : [];
    session.index = hit ? 0 : -1;
    session.exhausted = true;
  }
  const hit = session.hits[0] || null;
  if (hit) {
    sequentialJump(hit.date);
    scanStatusText = `Optimum (${horizonDays}d) · ${chosenOpName}: ${formatDateDE(hit.date)} ${formatTime(hit.date)} · Score ${hit.op.score} [${hit.op.rating}]`;
  } else {
    scanStatusText = `Scan (${horizonDays}d) · ${chosenOpName}: kein Kandidat gefunden`;
  }
}

function findNextDistinctPlanetHit(session, planet, aspect, endMs) {
  const stepMs = 30 * 60000;
  let start = session.hits.length ? session.hits[session.hits.length - 1].date : session.origin;
  // Einen durchgehenden Aspekt bzw. eine Planetenstunde nur einmal anzeigen.
  if (session.hits.length) {
    const previous = session.hits[session.hits.length - 1];
    let cursor = start.getTime() + stepMs;
    while (cursor <= endMs) {
      const state = computeSkyState(new Date(cursor), activeLocation);
      const same = aspect === "Stunde"
        ? state.hourPlanet === planet
        : (state.aspects || []).some(a =>
            (a.nameA === planet || a.nameB === planet) &&
            (aspect === "Beliebig" || a.name === aspect) &&
            (a.nameA === previous.matchedAspect?.nameA && a.nameB === previous.matchedAspect?.nameB && a.name === previous.matchedAspect?.name));
      if (!same) break;
      cursor += stepMs;
    }
    start = new Date(cursor - stepMs);
  }
  const remaining = (endMs - start.getTime()) / 86400000;
  return remaining > 0 ? findPlanetAspectTime(start, planet, aspect, remaining, 30) : null;
}

function runPlanetAspectScan() {
  if (isPlaying) {
    isPlaying = false;
    lastPlayTickMs = null;
    updatePlayButtonAppearance();
  }
  const chosenPlanet = hourPlanetSelect?.elt?.value || "Merkur";
  const chosenAspect = aspectSelect?.elt?.value || "Beliebig";
  const horizonDays = getSelectedHorizonDays();
  const signature = JSON.stringify([chosenPlanet, chosenAspect, horizonDays, activeLocation.lat, activeLocation.lon]);
  const session = sequentialSearchBase("planet", signature);
  const endMs = session.origin.getTime() + horizonDays * 86400000;
  const hit = nextSequentialHit(session, state =>
    findNextDistinctPlanetHit(state, chosenPlanet, chosenAspect, endMs));
  if (hit) {
    sequentialJump(hit.date);
    const dateSummary = `${formatDateDE(hit.date)} ${formatTime(hit.date)}`;
    const prefix = `Treffer ${session.index + 1}${session.exhausted ? " (Neustart)" : ""}: `;
    if (hit.mode === "Stunde") {
      scanStatusText = `${prefix}Planetenstunde ${chosenPlanet}: ${hit.state.hourLabel} am ${dateSummary}`;
    } else {
      const a = hit.matchedAspect;
      scanStatusText = `${prefix}Aspekt ${chosenPlanet}: ${a.symA} ${a.nameA} ${a.sym} ${a.symB} ${a.nameB} (${a.name}) am ${dateSummary}`;
    }
  } else {
    scanStatusText = `Kein Treffer (${horizonDays}d) für ${chosenAspect === "Stunde" ? `Planetenstunde ${chosenPlanet}` : `Aspekt ${chosenPlanet} (${chosenAspect})`}`;
  }
}

function resetToLiveTime() {
  isPlaying = false;
  lastPlayTickMs = null;
  updatePlayButtonAppearance();
  customDateTime = null;
  simOffsetMinutes = 0;
  scanStatusText = "";
  const nowLive = new Date();
  const formatted = toLocalDateTimeInputValue(nowLive);
  syncedInputValue = formatted;
  if (dateTimeInput && dateTimeInput.elt) {
    ignoreNextInputSync = true;
    dateTimeInput.elt.value = formatted;
    setTimeout(() => {
      ignoreNextInputSync = false;
    }, 80);
  }
}

function positionDateTimeControls() {
  if (
    !dateTimeInput || !resetLiveBtn || !playBtn || !playSpeedSelect ||
    !magicSelect || !horizonSelect || !scanBtn ||
    !hourPlanetSelect || !aspectSelect || !planetAspectScanBtn ||
    !latInput || !lonInput || !locNameInput || !applyCoordBtn || !gpsBtn
  ) return;

  const vw = document.documentElement.clientWidth || windowWidth;
  const pad = 16;
  const row1Y = 12;
  const row2Y = 50;
  const row3Y = 50;
  const row4Y = 88;
  const row5Y = 126;
  const narrow = vw < 860;

  if (narrow) {
    const liveW = 62;
    const inputW = max(165, vw - pad * 2 - liveW - 8);
    dateTimeInput.style("position", "absolute");
    dateTimeInput.style("top", `${row1Y}px`);
    dateTimeInput.style("left", `${pad}px`);
    dateTimeInput.style("width", `${inputW}px`);

    resetLiveBtn.style("position", "absolute");
    resetLiveBtn.style("top", `${row1Y}px`);
    resetLiveBtn.style("left", `${pad + inputW + 8}px`);
    resetLiveBtn.style("width", `${liveW}px`);

    const playW = 86;
    const spdW = max(120, vw - pad * 2 - playW - 8);
    playBtn.style("position", "absolute");
    playBtn.style("top", `${row2Y}px`);
    playBtn.style("left", `${pad}px`);
    playBtn.style("width", `${playW}px`);

    playSpeedSelect.style("position", "absolute");
    playSpeedSelect.style("top", `${row2Y}px`);
    playSpeedSelect.style("left", `${pad + playW + 8}px`);
    playSpeedSelect.style("width", `${spdW}px`);

    const horW = 116;
    const scanW = 64;
    const selW = max(115, vw - pad * 2 - horW - scanW - 16);

    magicSelect.style("position", "absolute");
    magicSelect.style("top", `${row3Y}px`);
    magicSelect.style("left", `${pad}px`);
    magicSelect.style("width", `${selW}px`);

    horizonSelect.style("position", "absolute");
    horizonSelect.style("top", `${row3Y}px`);
    horizonSelect.style("left", `${pad + selW + 8}px`);
    horizonSelect.style("width", `${horW}px`);

    scanBtn.style("position", "absolute");
    scanBtn.style("top", `${row3Y}px`);
    scanBtn.style("left", `${pad + selW + 8 + horW + 8}px`);
    scanBtn.style("width", `${scanW}px`);

    const findW = 72;
    const gap = 8;
    const eachSelW = max(92, floor((vw - pad * 2 - findW - gap * 2) * 0.5));

    hourPlanetSelect.style("position", "absolute");
    hourPlanetSelect.style("top", `${row4Y}px`);
    hourPlanetSelect.style("left", `${pad}px`);
    hourPlanetSelect.style("width", `${eachSelW}px`);

    aspectSelect.style("position", "absolute");
    aspectSelect.style("top", `${row4Y}px`);
    aspectSelect.style("left", `${pad + eachSelW + gap}px`);
    aspectSelect.style("width", `${eachSelW}px`);

    planetAspectScanBtn.style("position", "absolute");
    planetAspectScanBtn.style("top", `${row4Y}px`);
    planetAspectScanBtn.style("left", `${pad + eachSelW * 2 + gap * 2}px`);
    planetAspectScanBtn.style("width", `${findW}px`);

    const gpsW = 58;
    const setW = 54;
    const coordW = max(72, floor((vw - pad * 2 - gpsW - setW - gap * 3) * 0.34));
    const nameW = max(72, vw - pad * 2 - gpsW - setW - coordW * 2 - gap * 4);

    gpsBtn.style("position", "absolute");
    gpsBtn.style("top", `${row5Y}px`);
    gpsBtn.style("left", `${pad}px`);
    gpsBtn.style("width", `${gpsW}px`);

    latInput.style("position", "absolute");
    latInput.style("top", `${row5Y}px`);
    latInput.style("left", `${pad + gpsW + gap}px`);
    latInput.style("width", `${coordW}px`);

    lonInput.style("position", "absolute");
    lonInput.style("top", `${row5Y}px`);
    lonInput.style("left", `${pad + gpsW + gap + coordW + gap}px`);
    lonInput.style("width", `${coordW}px`);

    locNameInput.style("position", "absolute");
    locNameInput.style("top", `${row5Y}px`);
    locNameInput.style("left", `${pad + gpsW + gap + coordW * 2 + gap * 2}px`);
    locNameInput.style("width", `${nameW}px`);

    applyCoordBtn.style("position", "absolute");
    applyCoordBtn.style("top", `${row5Y}px`);
    applyCoordBtn.style("left", `${pad + gpsW + gap + coordW * 2 + gap * 2 + nameW + gap}px`);
    applyCoordBtn.style("width", `${setW}px`);

    topBarHeight = 168;
  } else {
    const inputW = 205;
    const liveW = 56;
    const playW = 84;
    const spdW = 116;
    const horW = 112;
    const scanW = 60;
    const selW = max(135, min(210, vw - pad * 2 - (inputW + liveW + playW + spdW + horW + scanW + 48)));

    dateTimeInput.style("position", "absolute");
    dateTimeInput.style("top", `${row1Y}px`);
    dateTimeInput.style("left", `${pad}px`);
    dateTimeInput.style("width", `${inputW}px`);

    resetLiveBtn.style("position", "absolute");
    resetLiveBtn.style("top", `${row1Y}px`);
    resetLiveBtn.style("left", `${pad + inputW + 8}px`);
    resetLiveBtn.style("width", `${liveW}px`);

    const playX = pad + inputW + liveW + 16;
    playBtn.style("position", "absolute");
    playBtn.style("top", `${row1Y}px`);
    playBtn.style("left", `${playX}px`);
    playBtn.style("width", `${playW}px`);

    const spdX = playX + playW + 8;
    playSpeedSelect.style("position", "absolute");
    playSpeedSelect.style("top", `${row1Y}px`);
    playSpeedSelect.style("left", `${spdX}px`);
    playSpeedSelect.style("width", `${spdW}px`);

    const group1X = spdX + spdW + 16;
    magicSelect.style("position", "absolute");
    magicSelect.style("top", `${row1Y}px`);
    magicSelect.style("left", `${group1X}px`);
    magicSelect.style("width", `${selW}px`);

    horizonSelect.style("position", "absolute");
    horizonSelect.style("top", `${row1Y}px`);
    horizonSelect.style("left", `${group1X + selW + 8}px`);
    horizonSelect.style("width", `${horW}px`);

    scanBtn.style("position", "absolute");
    scanBtn.style("top", `${row1Y}px`);
    scanBtn.style("left", `${group1X + selW + 8 + horW + 8}px`);
    scanBtn.style("width", `${scanW}px`);

    const planetW = 126;
    const aspectW = 148;
    const findW = 78;

    hourPlanetSelect.style("position", "absolute");
    hourPlanetSelect.style("top", `${row2Y}px`);
    hourPlanetSelect.style("left", `${pad}px`);
    hourPlanetSelect.style("width", `${planetW}px`);

    aspectSelect.style("position", "absolute");
    aspectSelect.style("top", `${row2Y}px`);
    aspectSelect.style("left", `${pad + planetW + 8}px`);
    aspectSelect.style("width", `${aspectW}px`);

    planetAspectScanBtn.style("position", "absolute");
    planetAspectScanBtn.style("top", `${row2Y}px`);
    planetAspectScanBtn.style("left", `${pad + planetW + 8 + aspectW + 8}px`);
    planetAspectScanBtn.style("width", `${findW}px`);

    const gpsW = 64;
    const coordW = 104;
    const nameW = 142;
    const setW = 68;

    gpsBtn.style("position", "absolute");
    gpsBtn.style("top", `${row3Y}px`);
    gpsBtn.style("left", `${pad}px`);
    gpsBtn.style("width", `${gpsW}px`);

    latInput.style("position", "absolute");
    latInput.style("top", `${row3Y}px`);
    latInput.style("left", `${pad + gpsW + 8}px`);
    latInput.style("width", `${coordW}px`);

    lonInput.style("position", "absolute");
    lonInput.style("top", `${row3Y}px`);
    lonInput.style("left", `${pad + gpsW + coordW + 16}px`);
    lonInput.style("width", `${coordW}px`);

    locNameInput.style("position", "absolute");
    locNameInput.style("top", `${row3Y}px`);
    locNameInput.style("left", `${pad + gpsW + coordW * 2 + 24}px`);
    locNameInput.style("width", `${nameW}px`);

    applyCoordBtn.style("position", "absolute");
    applyCoordBtn.style("top", `${row3Y}px`);
    applyCoordBtn.style("left", `${pad + gpsW + coordW * 2 + nameW + 32}px`);
    applyCoordBtn.style("width", `${setW}px`);

    topBarHeight = 130;
  }

  for (const ctrl of [
    dateTimeInput, resetLiveBtn, playBtn, playSpeedSelect,
    magicSelect, horizonSelect, scanBtn,
    hourPlanetSelect, aspectSelect, planetAspectScanBtn,
    latInput, lonInput, locNameInput, applyCoordBtn, gpsBtn
  ]) {
    ctrl.style("z-index", "25");
    ctrl.style("pointer-events", "auto");
    ctrl.style("height", "32px");
    ctrl.style("font-size", "13px");
    ctrl.style("border-radius", "7px");
    ctrl.style("outline", "none");
    ctrl.style("box-sizing", "border-box");
  }

  dateTimeInput.style("background", "#121a28");
  dateTimeInput.style("color", "#eef3fa");
  dateTimeInput.style("border", "1px solid #486288");
  dateTimeInput.style("padding", "0 8px");

  resetLiveBtn.style("background", customDateTime ? "#2a3f5f" : "#162032");
  resetLiveBtn.style("color", customDateTime ? "#ffe28a" : "#b2c5de");
  resetLiveBtn.style("border", "1px solid #486288");
  resetLiveBtn.style("padding", "0 8px");
  resetLiveBtn.style("cursor", "pointer");

  playSpeedSelect.style("background", "#121a28");
  playSpeedSelect.style("color", "#dce9fa");
  playSpeedSelect.style("border", "1px solid #486288");
  playSpeedSelect.style("padding", "0 8px");

  magicSelect.style("background", "#121a28");
  magicSelect.style("color", "#eef3fa");
  magicSelect.style("border", "1px solid #486288");
  magicSelect.style("padding", "0 8px");

  horizonSelect.style("background", "#121a28");
  horizonSelect.style("color", "#dce9fa");
  horizonSelect.style("border", "1px solid #486288");
  horizonSelect.style("padding", "0 8px");

  scanBtn.style("background", "#1e3d2e");
  scanBtn.style("color", "#a2ecc0");
  scanBtn.style("border", "1px solid #49946d");
  scanBtn.style("padding", "0 10px");
  scanBtn.style("cursor", "pointer");

  hourPlanetSelect.style("background", "#121a28");
  hourPlanetSelect.style("color", "#eef3fa");
  hourPlanetSelect.style("border", "1px solid #486288");
  hourPlanetSelect.style("padding", "0 8px");

  aspectSelect.style("background", "#121a28");
  aspectSelect.style("color", "#eef3fa");
  aspectSelect.style("border", "1px solid #486288");
  aspectSelect.style("padding", "0 8px");

  planetAspectScanBtn.style("background", "#223452");
  planetAspectScanBtn.style("color", "#cfe3ff");
  planetAspectScanBtn.style("border", "1px solid #5679ad");
  planetAspectScanBtn.style("padding", "0 10px");
  planetAspectScanBtn.style("cursor", "pointer");

  gpsBtn.style("background", "#1a3347");
  gpsBtn.style("color", "#9fd6ff");
  gpsBtn.style("border", "1px solid #487ca3");
  gpsBtn.style("padding", "0 8px");
  gpsBtn.style("cursor", "pointer");

  latInput.style("background", "#121a28");
  latInput.style("color", "#eef3fa");
  latInput.style("border", "1px solid #486288");
  latInput.style("padding", "0 8px");

  lonInput.style("background", "#121a28");
  lonInput.style("color", "#eef3fa");
  lonInput.style("border", "1px solid #486288");
  lonInput.style("padding", "0 8px");

  locNameInput.style("background", "#121a28");
  locNameInput.style("color", "#eef3fa");
  locNameInput.style("border", "1px solid #486288");
  locNameInput.style("padding", "0 8px");

  applyCoordBtn.style("background", "#29263d");
  applyCoordBtn.style("color", "#dfd8ff");
  applyCoordBtn.style("border", "1px solid #6b619e");
  applyCoordBtn.style("padding", "0 8px");
  applyCoordBtn.style("cursor", "pointer");

  updatePlayButtonAppearance();
}

// Dezente Wisch-Zeitskala oberhalb der Play-Bedienelemente.
function drawTimeStrip(layout) {
  const x1 = layout.pad;
  const x2 = width - layout.pad;
  const cy = layout.playbackControlsY - 18;
  timeStripBounds = { x1, x2, y1: cy - 16, y2: cy + 15 };
  push();
  stroke(77, 96, 117, 160);
  strokeWeight(1);
  line(x1, cy, x2, cy);
  for (let h = -12; h <= 12; h += 3) {
    const x = (x1 + x2) / 2 + (h / 24) * (x2 - x1);
    stroke(h === 0 ? color(170, 196, 220, 190) : color(77, 96, 117, 125));
    line(x, cy - (h === 0 ? 7 : 3), x, cy + (h === 0 ? 7 : 3));
  }
  noStroke();
  fill(125, 145, 164);
  textSize(10);
  textAlign(LEFT, BOTTOM);
  text('−12 h', x1, cy - 5);
  textAlign(CENTER, BOTTOM);
  text('Jetzt', (x1 + x2) / 2, cy - 8);
  textAlign(RIGHT, BOTTOM);
  text('+12 h', x2, cy - 5);
  pop();
}

function installTimeStripGesture(canvas) {
  const el = canvas.elt;
  // Vertikales Scrollen der Seite bleibt möglich.
  el.style.touchAction = 'pan-y';
  el.addEventListener('pointerdown', (ev) => {
    const b = timeStripBounds;
    if (!b || ev.button !== 0) return;
    const rect = el.getBoundingClientRect();
    const x = (ev.clientX - rect.left) * width / rect.width;
    const y = (ev.clientY - rect.top) * height / rect.height;
    if (x < b.x1 || x > b.x2 || y < b.y1 || y > b.y2) return;
    timeStripGesture = { id: ev.pointerId, startX: x, lastX: x, moved: false };
    suppressTimeStripClick = true;
    el.setPointerCapture(ev.pointerId);
  });
  el.addEventListener('pointermove', (ev) => {
    const g = timeStripGesture;
    if (!g || g.id !== ev.pointerId) return;
    const rect = el.getBoundingClientRect();
    const x = (ev.clientX - rect.left) * width / rect.width;
    const dx = x - g.lastX;
    g.lastX = x;
    if (Math.abs(x - g.startX) > 3) g.moved = true;
    if (!g.moved) return;
    // Finger nach rechts: frühere Zeit; nach links: spätere Zeit.
    const span = Math.max(1, timeStripBounds.x2 - timeStripBounds.x1);
    simOffsetMinutes += dx / span * TIME_STRIP_HOURS_PER_WIDTH * 60;
    const formatted = toLocalDateTimeInputValue(getEffectiveNow());
    if (dateTimeInput?.elt) {
      syncedInputValue = formatted;
      ignoreNextInputSync = true;
      dateTimeInput.elt.value = formatted;
      setTimeout(() => { ignoreNextInputSync = false; }, 60);
    }
    ev.preventDefault();
  });
  const finish = (ev) => {
    if (!timeStripGesture || timeStripGesture.id !== ev.pointerId) return;
    timeStripGesture = null;
    if (el.hasPointerCapture(ev.pointerId)) el.releasePointerCapture(ev.pointerId);
    setTimeout(() => { suppressTimeStripClick = false; }, 0);
  };
  el.addEventListener('pointerup', finish);
  el.addEventListener('pointercancel', finish);
}

// Wiedergabe unterhalb der Himmelsscheibe, unabhängig von der Kopfzeile.
function positionPlaybackBelowDisc(layout) {
  if (!playBtn || !playSpeedSelect) return;
  const x = layout.pad;
  const y = layout.playbackControlsY;
  const available = Math.max(180, width - 2 * x);
  const gap = 8;
  const playW = Math.min(100, Math.floor(available * 0.36));
  const speedW = Math.max(80, available - playW - gap);
  playBtn.position(x, y);
  playBtn.size(playW, 32);
  playSpeedSelect.position(x + playW + gap, y);
  playSpeedSelect.size(speedW, 32);
}
function setupDateTimeControls() {
  const initialNow = new Date();
  const formattedInit = toLocalDateTimeInputValue(initialNow);
  syncedInputValue = formattedInit;
  dateTimeInput = createInput(formattedInit, "datetime-local");
  dateTimeInput.input(applyDateTimeInputValue);
  dateTimeInput.changed(applyDateTimeInputValue);

  if (dateTimeInput && dateTimeInput.elt) {
    const el = dateTimeInput.elt;
    el.addEventListener("input", applyDateTimeInputValue);
    el.addEventListener("change", applyDateTimeInputValue);
    el.addEventListener("blur", () => {
      applyDateTimeInputValue();
      setTimeout(applyDateTimeInputValue, 50);
    });
    el.addEventListener("keydown", (ev) => {
      if (ev.key === "Enter") {
        applyDateTimeInputValue();
      }
    });
  }

  resetLiveBtn = createButton("Live");
  if (resetLiveBtn?.elt) {
    resetLiveBtn.elt.addEventListener("click", (ev) => {
      ev.stopPropagation();
      resetToLiveTime();
    });
  }

  playBtn = createButton("▶ Play");
  if (playBtn?.elt) {
    playBtn.elt.addEventListener("click", (ev) => {
      ev.stopPropagation();
      togglePlayState();
    });
  }

  playSpeedSelect = createSelect();
  for (let i = 0; i < PLAY_SPEEDS.length; i++) {
    playSpeedSelect.option(PLAY_SPEEDS[i].label, String(i));
  }
  playSpeedSelect.selected(String(playSpeedIndex));
  playSpeedSelect.changed(() => {
    const idx = Number(playSpeedSelect?.elt?.value ?? playSpeedIndex);
    if (Number.isInteger(idx) && idx >= 0 && idx < PLAY_SPEEDS.length) {
      playSpeedIndex = idx;
      if (isPlaying) {
        scanStatusText = `Wiedergabe aktiv (${PLAY_SPEEDS[playSpeedIndex].label})`;
      }
    }
  });

  magicSelect = createSelect();
  refreshMagicSelectOptions();

  horizonSelect = createSelect();
  for (const h of SCAN_HORIZONS) {
    horizonSelect.option(h.label);
  }
  horizonSelect.selected(SCAN_HORIZONS[1].label);

  // Manuelle Zeitänderungen starten die Trefferfolgen neu.
  if (dateTimeInput?.elt) {
    dateTimeInput.elt.addEventListener("change", () => {
      if (!sequentialSearchJump) {
        sequentialSearch.magic = null;
        sequentialSearch.planet = null;
      }
    });
  }

  scanBtn = createButton("Scan");
  if (scanBtn?.elt) {
    scanBtn.elt.addEventListener("click", (ev) => {
      ev.stopPropagation();
      runMagicScan();
    });
  }

  hourPlanetSelect = createSelect();
  for (const b of BODY_META) {
    hourPlanetSelect.option(`${b.sym} ${b.name}`, b.name);
  }
  hourPlanetSelect.selected("Merkur");

  aspectSelect = createSelect();
  aspectSelect.option("Aspekt: Beliebig", "Beliebig");
  aspectSelect.option("Stunde: nächste Planetenstunde", "Stunde");
  for (const asp of ASPECT_TYPES) {
    aspectSelect.option(`${asp.sym} ${asp.name}`, asp.name);
  }
  aspectSelect.selected("Beliebig");

  planetAspectScanBtn = createButton("Suchen");
  if (planetAspectScanBtn?.elt) {
    planetAspectScanBtn.elt.addEventListener("click", (ev) => {
      ev.stopPropagation();
      runPlanetAspectScan();
    });
  }

  gpsBtn = createButton("GPS");
  if (gpsBtn?.elt) {
    gpsBtn.elt.addEventListener("click", (ev) => {
      ev.stopPropagation();
      requestGpsLocation();
    });
  }

  latInput = createInput(activeLocation.lat.toFixed(4), "text");
  latInput.attribute("placeholder", "Breite (°)");
  if (latInput?.elt) {
    latInput.elt.addEventListener("keydown", (ev) => {
      if (ev.key === "Enter") applyManualCoordinates();
    });
  }

  lonInput = createInput(activeLocation.lon.toFixed(4), "text");
  lonInput.attribute("placeholder", "Länge (°)");
  if (lonInput?.elt) {
    lonInput.elt.addEventListener("keydown", (ev) => {
      if (ev.key === "Enter") applyManualCoordinates();
    });
  }

  locNameInput = createInput(activeLocation.name, "text");
  locNameInput.attribute("placeholder", "Ort (optional)");
  if (locNameInput?.elt) {
    locNameInput.elt.addEventListener("keydown", (ev) => {
      if (ev.key === "Enter") applyManualCoordinates();
    });
  }

  applyCoordBtn = createButton("Setzen");
  if (applyCoordBtn?.elt) {
    applyCoordBtn.elt.addEventListener("click", (ev) => {
      ev.stopPropagation();
      applyManualCoordinates();
    });
  }

  positionDateTimeControls();
}

function getEffectiveNow() {
  if (customDateTime) {
    return new Date(customDateTime.getTime() + simOffsetMinutes * 60000);
  }
  return new Date(Date.now() + simOffsetMinutes * 60000);
}

function getCanvasHeight() {
  const vw = document.documentElement.clientWidth || windowWidth;
  const compact = vw < 760;
  const baseH = compact ? 1120 : 980;
  return max(windowHeight, baseH);
}

function handleCanvasPressAt(px, py) {
  if (py <= topBarHeight + 2) {
    return;
  }

  lastClickPos = { x: px, y: py };

  for (const box of symbolHitboxes) {
    if (dist(px, py, box.x, box.y) <= box.hitR + 10) {
      selectedBodyName = (selectedBodyName === box.name) ? null : box.name;
      selectedMotive = null;
      selectedNodeId = null;
      return;
    }
  }

  for (const box of legendHitboxes) {
    if (
      px >= box.x - 6 &&
      px <= box.x + box.w + 6 &&
      py >= box.y - 6 &&
      py <= box.y + box.h + 6
    ) {
      selectedBodyName = (selectedBodyName === box.name) ? null : box.name;
      selectedMotive = null;
      selectedNodeId = null;
      return;
    }
  }

  for (const box of nodeHitboxes) {
    if (dist(px, py, box.x, box.y) <= box.hitR + 10) {
      selectedNodeId = (selectedNodeId === box.id) ? null : box.id;
      selectedBodyName = null;
      selectedMotive = null;
      return;
    }
  }

  for (const box of motiveHitboxes) {
    if (dist(px, py, box.x, box.y) <= box.hitR + 6) {
      selectedMotive = (selectedMotive === box.id) ? null : box.id;
      selectedBodyName = null;
      selectedNodeId = null;
      return;
    }
  }

  // Tierkreisring erst nach den eigentlichen Symbol-Treffern abfangen.
  // Andernfalls blockiert seine breite Zone überlappende Planeten.
  const ringDistance = dist(px, py, discGeom.cx, discGeom.cy);
  const outerRadius = getOuterZodiacRadius(discGeom.ringR);
  if (abs(ringDistance - outerRadius) < 24) return;

  selectedBodyName = null;
  selectedMotive = null;
  selectedNodeId = null;
  lastClickPos = null;
}

function setup() {
  loadEphemeris();
  const vw = document.documentElement.clientWidth || windowWidth;
  const cnv = createCanvas(vw, getCanvasHeight());
  applyScrollablePageStyle(cnv);
  installEventScroll(cnv);
  setupOuterZodiacLongPress(cnv);
  setupEmptyDiscLongPress(cnv);
  installTimeStripGesture(cnv);
  textFont("sans-serif");
  dailyCardMap = buildDailyCardMap(null);
  setupDateTimeControls();
  setupLocalTarotControls();
  setupEphemerisTestControls();
  fetchExternalRules();
  loadTarotCatalogIfPresent();

  loadImage(
    "nebra.png",
    (img) => { scheibeImg = img; },
    () => { scheibeImg = null; }
  );

  loadJSON(
    "events.json",
    (data) => {
      if (data && Array.isArray(data.items)) {
        cachedEvents = data;
      }
    },
    () => {}
  );

  loadJSON(
    "tageskarte.json",
    (data) => {
      tageskarteData = data;
      dailyCardMap = buildDailyCardMap(data);
      lastTarotLookupKey = "";
    },
    () => {
      dailyCardMap = buildDailyCardMap(null);
    }
  );
}

function windowResized() {
  const vw = document.documentElement.clientWidth || windowWidth;
  resizeCanvas(vw, getCanvasHeight());
  applyScrollablePageStyle();
  positionDateTimeControls();
}

function keyPressed() {
  if (
    document.activeElement === dateTimeInput?.elt ||
    document.activeElement === playSpeedSelect?.elt ||
    document.activeElement === magicSelect?.elt ||
    document.activeElement === horizonSelect?.elt ||
    document.activeElement === hourPlanetSelect?.elt ||
    document.activeElement === aspectSelect?.elt ||
    document.activeElement === latInput?.elt ||
    document.activeElement === lonInput?.elt ||
    document.activeElement === locNameInput?.elt
  ) {
    return;
  }

  if (key === " ") {
    togglePlayState();
    return;
  }

  if (keyCode === LEFT_ARROW) simOffsetMinutes -= 30;
  if (keyCode === RIGHT_ARROW) simOffsetMinutes += 30;
  if (key === "0") {
    simOffsetMinutes = 0;
    if (customDateTime) {
      jumpToDateTime(customDateTime);
    }
  }
  if (keyCode === LEFT_ARROW || keyCode === RIGHT_ARROW) {
    const shifted = getEffectiveNow();
    const formatted = toLocalDateTimeInputValue(shifted);
    syncedInputValue = formatted;
    if (dateTimeInput?.elt) {
      ignoreNextInputSync = true;
      dateTimeInput.elt.value = formatted;
      setTimeout(() => {
        ignoreNextInputSync = false;
      }, 60);
    }
  }
}


let tarotDown = null;
let tarotIgnoreMouseUntil = 0;
function tarotPressStart(x,y) {
  const box = tarotBoxes.find(b=>x>=b.x && x<=b.x+b.w && y>=b.y && y<=b.y+b.h);
  if (!box) return false;
  if (tarotDown) return true; // Keine zweite Erkennung desselben Fingerdrucks.
  tarotDown = {box, x, y, long:false};
  tarotDown.timer = setTimeout(()=>{
    if (tarotDown?.box === box) { tarotDown.long=true; openTarotViewer(box.entry, true); }
  },TAROT_PRESS_MS);
  return true;
}
function mouseReleased() {
  if (!tarotDown) return;
  const press=tarotDown; tarotDown=null; clearTimeout(press.timer);
  if (!press.long && Math.hypot(mouseX-press.x,mouseY-press.y)<30) openTarotViewer(press.box.entry,false);
  return false;
}
function touchMoved() {
  if (tarotDown && Math.hypot(mouseX-tarotDown.x,mouseY-tarotDown.y)>30) {
    clearTimeout(tarotDown.timer); tarotDown=null;
  }
}
// Touch-Ereignisse direkt behandeln: Ein langer Druck auf die noch
// geschlossene Tarotkarte soll die Bedeutung ohne vorheriges Öffnen zeigen.
function touchStarted(event) {
  if (tarotViewer) return false;
  const touch = event?.touches?.[0];
  if (!touch) return;
  const canvas = document.querySelector('canvas');
  if (!canvas) return;
  const rect = canvas.getBoundingClientRect();
  const x = (touch.clientX - rect.left) * width / rect.width;
  const y = (touch.clientY - rect.top) * height / rect.height;
  if (tarotPressStart(x, y)) {
    tarotIgnoreMouseUntil = Date.now() + 1000;
    event.preventDefault();
    return false;
  }
  // p5.js ruft bei vorhandener touchStarted()-Funktion auf Touchscreens
  // mousePressed() NICHT auf. Deshalb interaktive Trefferzonen direkt bedienen.
  // Leere Scheibe, Zeitstreifen und Tierkreisring bleiben bei ihren
  // separaten Pointer-Gesten (inklusive Langdruck).
  if (Date.now() >= tarotIgnoreMouseUntil &&
      !suppressTimeStripClick &&
      !(timeStripBounds && x >= timeStripBounds.x1 && x <= timeStripBounds.x2 &&
        y >= timeStripBounds.y1 && y <= timeStripBounds.y2)) {
    const hit = symbolHitboxes.some(b => dist(x, y, b.x, b.y) <= b.hitR + 10) ||
      legendHitboxes.some(b => x >= b.x - 6 && x <= b.x + b.w + 6 &&
                              y >= b.y - 6 && y <= b.y + b.h + 6) ||
      nodeHitboxes.some(b => dist(x, y, b.x, b.y) <= b.hitR + 10) ||
      motiveHitboxes.some(b => dist(x, y, b.x, b.y) <= b.hitR + 6);
    if (hit) {
      handleCanvasPressAt(x, y);
      tarotIgnoreMouseUntil = Date.now() + 700; // synthetischen Maus-Klick vermeiden
      event.preventDefault();
      return false;
    }
  }
}
function touchEnded(event) {
  if (!tarotDown) return;
  const touch = event?.changedTouches?.[0];
  if (touch) {
    const canvas = document.querySelector('canvas');
    if (canvas) {
      const rect = canvas.getBoundingClientRect();
      const x = (touch.clientX - rect.left) * width / rect.width;
      const y = (touch.clientY - rect.top) * height / rect.height;
      const press = tarotDown;
      tarotDown = null;
      clearTimeout(press.timer);
      if (!press.long && Math.hypot(x - press.x, y - press.y) < 30)
        openTarotViewer(press.box.entry, false);
      event.preventDefault();
      return false;
    }
  }
  return mouseReleased();
}

function tarotMeaningPosition(spec) {
  const {suite,rank}=parseSuiteAndRank(spec);
  if(suite==='g') return Number(rank);
  const base={w:22,c:36,s:50,p:64}[suite];
  const pos=['01','02','03','04','05','06','07','08','09','10','p','kn','q','k'].indexOf(rank);
  return base===undefined || pos<0 ? -1 : base+pos;
}
async function tarotMeaningFor(entry) {
  let raw=null;
  try {
    if(entry.source) {
      const path=tarotPaths.get(entry.source)||entry.source.webkitRelativePath||entry.source.name;
      const file=tarotMeaningSources.get(path.slice(0,path.lastIndexOf('/')));
      if(file) raw=await (typeof file.getFile==='function' ? await file.getFile() : file).text();
    } else {
      // Server: Bedeutung im Unterverzeichnis des jeweiligen Decks.
      const deck=parseFilenameSuiteRank(entry.filename)?.deck;
      if(deck) {
        // rws-Dateien liegen direkt in tarot/, andere Decks in tarot/<Deck>/.
        const urls = deck.toLowerCase() === 'rws'
          ? [`${TAROT_DIR}/bedeutung.txt`, `${TAROT_DIR}/${encodeURIComponent(deck)}/bedeutung.txt`]
          : [`${TAROT_DIR}/${encodeURIComponent(deck)}/bedeutung.txt`];
        for (const url of urls) {
          const response=await fetch(url);
          if(response.ok) { raw=await response.text(); break; }
        }
      }
    }
  } catch(e) { console.warn('Tarot-Bedeutung',e); }
  if(raw===null) return {text:'Keine bedeutung.txt im Deck-Unterverzeichnis gefunden.',size:24};
  const lines=raw.replace(/\r/g,'').split('\n');
  // Schriftgroesse aus der ersten nichtleeren Zeile lesen (z.B. size=6).
  const headerIndex=lines.findIndex(line=>line.trim().length>0);
  const header=headerIndex>=0 ? lines[headerIndex].trim().replace(/^\uFEFF/,'') : '';
  const m=header.match(/^(?:(?:size|fontsize|schrift)\s*=\s*)?(\d+(?:\.\d+)?)$/i);
  const size=m ? Math.max(1,Math.min(150,Number(m[1]))) : 24;
  if(m) lines.splice(headerIndex,1);
  const entries=lines.join('\n').split('###').map(t=>t.trim()).filter(Boolean);
  return {text:entries[tarotMeaningPosition(entry.cardSpec)]||'Keine Bedeutung für diese Karte vorhanden.',size};
}
function closeTarotViewer() { if(tarotViewer?._resizeHandler) window.removeEventListener('resize',tarotViewer._resizeHandler); if(tarotViewer) tarotViewer.remove(); tarotViewer=null; tarotMeaningVisible=false; }
function openTarotViewer(entry,showMeaning) {
  closeTarotViewer();
  const overlay=document.createElement('div'); tarotViewer=overlay;
  Object.assign(overlay.style,{position:'fixed',inset:'0',background:'#000',zIndex:'99999',display:'flex',alignItems:'center',justifyContent:'center',touchAction:'none'});
  const img=document.createElement('canvas');
  img.width=entry.img.width; img.height=entry.img.height;
  img.getContext('2d').drawImage(entry.img.canvas,0,0);
  // Karte und Text liegen im selben, exakt skalierten Container.
  const card=document.createElement('div');
  Object.assign(card.style,{position:'relative',flex:'none',overflow:'hidden'});
  Object.assign(img.style,{display:'block',width:'100%',height:'100%',pointerEvents:'none'});
  card.appendChild(img);
  const meaning=document.createElement('div');
  Object.assign(meaning.style,{
    display:'none',position:'absolute',inset:'0',
    padding:'12px',boxSizing:'border-box',overflowY:'auto',
    whiteSpace:'pre-wrap',color:'#fff',
    background:'rgba(0,0,0,.55)',lineHeight:'1.35',
    overflowWrap:'anywhere',textAlign:'left'
  });
  card.appendChild(meaning);
  overlay.appendChild(card);
  function fitCard() {
    const naturalW=entry.img.width, naturalH=entry.img.height;
    if(!(naturalW>0&&naturalH>0))return;
    const factor=Math.min(1080/naturalW,
      Math.max(1,window.innerWidth-40)/naturalW,
      Math.max(1,window.innerHeight-40)/naturalH);
    card.style.width=`${naturalW*factor}px`;
    card.style.height=`${naturalH*factor}px`;
  }
  overlay._resizeHandler=fitCard;
  window.addEventListener('resize',fitCard);
  fitCard();
  async function toggleMeaning() {
    tarotMeaningVisible=!tarotMeaningVisible;
    meaning.style.display=tarotMeaningVisible?'block':'none';
    if(tarotMeaningVisible) {
      meaning.textContent='Lade Bedeutung ...';
      const result=await tarotMeaningFor(entry);
      if(tarotViewer!==overlay||!tarotMeaningVisible)return;
      meaning.textContent=result.text;
      meaning.style.fontSize=`${result.size}px`;
    }
  }
  let down=null, timer=null, longDone=false;
  overlay.addEventListener('pointerdown',e=>{
    if(e.target.tagName==='BUTTON')return;
    down={x:e.clientX,y:e.clientY};longDone=false;
    timer=setTimeout(()=>{if(down){longDone=true;toggleMeaning();}},TAROT_PRESS_MS);
  });
  overlay.addEventListener('pointermove',e=>{
    if(down&&Math.hypot(e.clientX-down.x,e.clientY-down.y)>25){clearTimeout(timer);down=null;}
  });
  overlay.addEventListener('pointerup',()=>{clearTimeout(timer);down=null;});
  overlay.addEventListener('pointercancel',()=>{clearTimeout(timer);down=null;});
  // Auf Android kann der synthetische click nach einem Touch ausbleiben.
  // Deshalb kurze Pointer-Beruehrungen direkt beim Loslassen auswerten.
  let lastPointerUp=0;
  overlay.addEventListener('pointerup',e=>{
    if(e.target.closest('button') || longDone || !down) return;
    if(Math.hypot(e.clientX-down.x,e.clientY-down.y)>25) return;
    lastPointerUp=Date.now();
    if(tarotMeaningVisible){tarotMeaningVisible=false;meaning.style.display='none';}
    else closeTarotViewer();
  },true);
  overlay.addEventListener('click',e=>{
    if(e.target.closest('button') || longDone || Date.now()-lastPointerUp<500) return;
    if(tarotMeaningVisible){tarotMeaningVisible=false;meaning.style.display='none';}
    else closeTarotViewer();
  });
  const close=document.createElement('button');close.textContent='×';close.setAttribute('aria-label','Schließen');close.type='button';
  Object.assign(close.style,{position:'absolute',right:'12px',top:'12px',zIndex:'3',fontSize:'32px',color:'#fff',background:'#333',border:'1px solid #aaa',borderRadius:'8px',width:'48px',height:'48px',touchAction:'manipulation'});
  close.addEventListener('pointerup',e=>{e.stopPropagation();e.preventDefault();closeTarotViewer();});
  close.addEventListener('click',e=>{e.stopPropagation();closeTarotViewer();});overlay.appendChild(close);
  document.body.appendChild(overlay);
  if(showMeaning)toggleMeaning();
}

function mousePressed() {
  if (Date.now() < tarotIgnoreMouseUntil) return false;
  if (tarotViewer) return false;
  if (tarotPressStart(mouseX, mouseY)) return false;
  if (suppressTimeStripClick || (timeStripBounds && mouseX >= timeStripBounds.x1 && mouseX <= timeStripBounds.x2 && mouseY >= timeStripBounds.y1 && mouseY <= timeStripBounds.y2)) return;
  if (isEmptyDiscArea(mouseX, mouseY)) return; // Freie Scheibe wird per Pointer-up behandelt.
  handleCanvasPressAt(mouseX, mouseY);
}

function computeTarotStripMetrics(contentW) {
  const count = 1 + getVisibleLocalTarotDecks().length;
  if (count <= 0) {
    return { count: 0, cardW: 0, cardH: 0, gap: 0 };
  }

  const gap = 14;
  const maxTotalW = max(90, contentW);
  const maxCardWByRow = floor((maxTotalW - gap * (count - 1)) / count);

  const aspectRatio = 0.60;
  let cardH = min(TAROT_MAX_CARD_HEIGHT, floor(maxCardWByRow / aspectRatio));
  let cardW = floor(cardH * aspectRatio);

  if (cardW > maxCardWByRow) {
    cardW = maxCardWByRow;
    cardH = min(TAROT_MAX_CARD_HEIGHT, floor(cardW / aspectRatio));
  }

  return {
    count,
    cardW: max(40, cardW),
    cardH: max(60, min(TAROT_MAX_CARD_HEIGHT, cardH)),
    gap
  };
}

function hudWrappedRows(state, section) {
  if (section === "planetHour") return [
    `Tag: ${state.dayPlanet} (${state.weekdayShort})`,
    `Stunde: ${state.hourLabel} · Herrscher ${state.hourPlanet} (${state.hourRemainingMin} Min. verbleibend)`
  ];
  if (section === "sunMoon") return [
    `Sonne: Aufgang ${formatTime(state.sunrise)} · Untergang ${formatTime(state.sunset)}`,
    `Mond: Aufgang ${formatTime(state.moonrise)} · Untergang ${formatTime(state.moonset)} · ${state.moonPhaseName} (${state.moonElongation.toFixed(0)}°)`
  ];
  if (section === "nodeAspects") return [
    `Mondknoten: ☊ ${degreeToZodiac(state.northNodeLon)} / ☋ ${degreeToZodiac((state.northNodeLon + 180) % 360)}`
  ];
  if (section === "aspectsList") return state.aspects.length ? state.aspects.map(a =>
    `${a.symA} ${a.nameA} ${a.sym} ${a.symB} ${a.nameB} (${a.name}, Orb ${a.orbDiff.toFixed(1)}°)`
  ) : ["Keine aktiven Aspekte im Fenster"];
  return [];
}
function hudRowLines(state, section, maxW, fs) {
  return hudWrappedRows(state, section).map(row => wrapTextLines(row, maxW, fs));
}
function drawHudWrappedRows(rows, x, y, lineH) {
  let line = 0;
  for (const row of rows) for (const part of row) text(part, x, y + lineH * line++);
}

function getLayoutMetrics(state, nowForLayout) {
  const vw = width;
  const isCompact = vw < 760;
  const pad = isCompact ? 18 : 24;
  const fs = isCompact ? 14 : 15.5;
  const lineH = isCompact ? 22 : 24;
  const secGap = isCompact ? 22 : 26;
  const contentW = max(120, vw - pad * 2);

  const statusLines = scanStatusText ? wrapTextLines(scanStatusText, contentW, fs - 0.5) : [];

  // 1. Kopfzeile
  const headerTop = topBarHeight + 16;
  const locationHeader = `${activeLocation.name} (${activeLocation.lat.toFixed(2)}°, ${activeLocation.lon.toFixed(2)}°) · ${formatDateDE(nowForLayout)} ${formatTime(nowForLayout)} [${customDateTime ? "SIM" : "LIVE"}]`;
  const headerLocationLines = wrapTextLines(locationHeader, contentW, fs - 0.5);
  const headerNoonLines = wrapTextLines(`Wahrer Mittag: ${formatTime(state.trueNoon)}   ·   Wahre Mitternacht: ${formatTime(state.trueMidnight)}`, contentW, fs - 0.5);
  const headerLinesCount = headerLocationLines.length + headerNoonLines.length + statusLines.length;
  const headerBottom = headerTop + headerLinesCount * lineH + 12;

  // 2. Scheibe inkl. Platz für äußere Symbole
  const cx = vw * 0.5;
  const radius = isCompact
    ? max(68, min(vw * 0.24, 138))
    : max(95, min(vw * 0.17, 178));
  const ringR = radius * 1.12;
  const outerSymbolR = max(ringR + 42, getOuterZodiacRadius(ringR) + 24);
  const cy = headerBottom + outerSymbolR + 14;
  const discBottom = cy + outerSymbolR + 18;

  // 3. Sektionen unterhalb der Scheibe
  // Freiraum unter der Scheibe fuer die Planetensymbole und Bedienelemente.
  const playbackControlsY = discBottom + 34;
  let y = discBottom + 114;
  const sections = {};

  const wrappedSections = {};
  for (const key of ["planetHour", "sunMoon", "nodeAspects", "aspectsList"]) {
    wrappedSections[key] = hudRowLines(state, key, contentW, fs);
    const titles = { planetHour: "PLANETENSTUNDE", sunMoon: "SONNE & MOND",
      nodeAspects: "MOND & KONSTELLATION", aspectsList: "AKTUELLE ASPEKTE" };
    sections[key] = { y, title: titles[key] };
    y += lineH * (1 + wrappedSections[key].reduce((n, row) => n + row.length, 0)) + secGap;
  }

  sections.events = { y, title: "EREIGNISSE" };
  const eventCount = EVENT_VISIBLE_ROWS;
  y += lineH * (1 + eventCount) + secGap;

  sections.symbols = { y, title: "SYMBOLE & PLANETEN (TIPPEN FÜR DETAILS)" };
  y += lineH * 2 + secGap + 18;

  // Zuerst die magischen Operationen, anschließend die Tarot-Tageskarte.
  const opsList = evaluateOperations(state, nowForLayout);
  sections.operations = { y, title: "MAGISCHE OPERATIONEN" };
  y += lineH * (1 + opsList.length) + secGap;

  // Tarot folgt direkt nach den Operationen; die Buttons stehen unter den Bildern.
  const stripMetrics = computeTarotStripMetrics(contentW);
  sections.tarotDay = { y, title: "TAROT-TAGESKARTE", stripMetrics };
  const tarotImageBlockH = stripMetrics.cardH + 8 + (tarotPermissionNeeded ? 36 : 0);
  y += lineH * 3 + tarotImageBlockH + 20 + 32 + secGap;
  y += 18; // Zusätzlicher Abstand vor der Selbsttest-Überschrift.
  sections.selfTest = { y, title: "SELBSTTEST" };
  y += lineH + 10 + 32 + (ephemerisTestVisible ? 445 : 0) + secGap;

  sections.footer = { y };
  const totalNeededHeight = max(windowHeight, y + 72);

  return {
    isCompact,
    pad,
    fs,
    lineH,
    secGap,
    headerTop,
    statusLines,
    headerLocationLines,
    headerNoonLines,
    cx,
    cy,
    radius,
    ringR,
    playbackControlsY,
    sections,
    wrappedSections,
    totalNeededHeight
  };
}

function draw() {
  tarotBoxes = [];
  background(11, 15, 23);

  advanceSimulationTime();

  if (
    !ignoreNextInputSync &&
    dateTimeInput?.elt &&
    document.activeElement !== dateTimeInput.elt
  ) {
    const rawVal = dateTimeInput.elt.value;
    if (rawVal && rawVal !== syncedInputValue) {
      const parsed = parseLocalDateTimeString(rawVal);
      if (parsed) {
        setManualDateTime(parsed);
      }
    }
  }

  if (resetLiveBtn) {
    resetLiveBtn.style("background", customDateTime ? "#2a3f5f" : "#162032");
    resetLiveBtn.style("color", customDateTime ? "#ffe28a" : "#b2c5de");
  }

  const now = getEffectiveNow();
  refreshTarotCardsForDate(now);
  if (!ephemerisReady) {
    fill(242, 202, 92); textSize(16);
    text(ephemerisError || "Lade präzise Ephemeriden ...", 20, topBarHeight + 30);
    return;
  }
  const state = computeSkyState(now, activeLocation);
  const layout = getLayoutMetrics(state, now);
  positionLocalTarotControls(layout);
  positionEphemerisTestControls(layout);
  positionPlaybackBelowDisc(layout);

  if (abs(height - layout.totalNeededHeight) > 4) {
    resizeCanvas(width, layout.totalNeededHeight);
  }

  discGeom = { cx: layout.cx, cy: layout.cy, r: layout.radius, ringR: layout.ringR };

  drawDiscLayer(layout.cx, layout.cy, layout.radius, state, now);
  drawOverlays(layout.cx, layout.cy, layout.radius, layout.ringR, state, now);
  const ring = outerZodiacForDate(state.observationDate);
  outerZodiacCurrent = ring.figures;
  outerZodiacBoundsCurrent = ring.bounds;
  drawOuterZodiac(layout.cx, layout.cy, layout.ringR);
  drawTimeStrip(layout);
  drawHUD(state, now, layout);
  drawPopups(state, now);
}

function getSolarLightStyle(now, state) {
  const twilightWindowMs = 45 * 60000;
  const t = now.getTime();
  const rise = state.sunrise.getTime();
  const set = state.sunset.getTime();

  const distRise = abs(t - rise);
  const distSet = abs(t - set);
  const inTwilight = distRise <= twilightWindowMs || distSet <= twilightWindowMs;

  if (inTwilight) {
    const edgeDist = min(distRise, distSet);
    const k = 1 - constrain(edgeDist / twilightWindowMs, 0, 1);
    return {
      label: "Dämmerung",
      fillCol: [
        lerp(245, 238, k * 0.5),
        lerp(185, 118, k),
        lerp(65, 52, k)
      ],
      alpha: lerp(215, 245, k),
      haloCol: [242, 126, 62],
      haloAlpha: 45 + 75 * k
    };
  }

  if (t > rise && t < set) {
    return {
      label: "Tag",
      fillCol: [252, 208, 62],
      alpha: 255,
      haloCol: [250, 204, 72],
      haloAlpha: 55
    };
  }

  return {
    label: "Nacht",
    fillCol: [190, 160, 85],
    alpha: 190,
    haloCol: [110, 130, 185],
    haloAlpha: 28
  };
}

function drawMoonPhaseDisc(x, y, rad, elongationDeg, patinaColor, isDay = false) {
  const norm = ((elongationDeg % 360) + 360) % 360;
  const waxing = norm < 180;
  const lightCol = [234, 240, 248];

  push();
  translate(x, y);

  noStroke();
  fill(patinaColor[0] * 0.65, patinaColor[1] * 0.72, patinaColor[2] * 0.72, 225);
  circle(0, 0, rad * 2);

  drawingContext.save();
  drawingContext.beginPath();
  drawingContext.arc(0, 0, rad, 0, TWO_PI);
  drawingContext.clip();

  fill(lightCol[0], lightCol[1], lightCol[2], 250);
  noStroke();

  if (norm > 4 && norm < 356) {
    const startAng = waxing ? -HALF_PI : HALF_PI;
    const endAng = waxing ? HALF_PI : PI + HALF_PI;
    arc(0, 0, rad * 2, rad * 2, startAng, endAng, PIE);

    const termWidth = abs(cos(radians(norm))) * rad * 2;
    if (norm < 90 || norm > 270) {
      fill(patinaColor[0] * 0.65, patinaColor[1] * 0.72, patinaColor[2] * 0.72, 230);
    } else {
      fill(lightCol[0], lightCol[1], lightCol[2], 250);
    }
    ellipse(0, 0, max(1, termWidth), rad * 2);
  }

  if (isDay) {
    noStroke();
    fill(105, 165, 225, 200);
    circle(0, 0, rad * 2);
  }

  drawingContext.restore();
  pop();
}

function drawSunZodiacConstellation(centerX, centerY, boxW, boxH, signName, signSym, isSelected, glowBoost) {
  const spec = ZODIAC_CONSTELLATIONS[signName] || ZODIAC_CONSTELLATIONS.Steinbock;

  push();
  translate(centerX, centerY);

  if (isSelected) {
    noFill();
    stroke(250, 222, 130, 225);
    strokeWeight(1.8);
    rect(-boxW * 0.5, -boxH * 0.5, boxW, boxH, 8);
  }

  stroke(236, 194, 86, isSelected ? 235 : 130 + 75 * glowBoost);
  strokeWeight(isSelected ? 2.1 : 1.5);
  for (const [i, j] of spec.edges) {
    const a = spec.stars[i];
    const b = spec.stars[j];
    if (a && b) {
      line(a[0] * boxW * 0.88, a[1] * boxH * 0.78, b[0] * boxW * 0.88, b[1] * boxH * 0.78);
    }
  }

  const starDiameter = max(7, min(14, min(boxW, boxH) * 0.18));
  for (const [ux, uy] of spec.stars) {
    const sx = ux * boxW * 0.88;
    const sy = uy * boxH * 0.78;
    noStroke();
    fill(248, 208, 96, isSelected ? 95 : 55);
    circle(sx, sy, starDiameter * 1.55);

    fill(255, 224, 122, isSelected ? 255 : 175 + 80 * glowBoost);
    circle(sx, sy, starDiameter);
  }

  // Traditionelle Glyphe mit Abstand rechts neben der Sternfigur, dezent wie im aeusseren Tierkreis.
  noStroke();
  fill(248, 215, 132, isSelected ? 205 : 145);
  textAlign(CENTER, CENTER);
  textSize(max(20, min(32, boxH * 0.43)));
  text(signSym, boxW * 0.5 + max(14, boxW * 0.12), 0);

  if (isSelected) {
    fill(255, 236, 165);
    textAlign(CENTER, TOP);
    textSize(max(12, min(15, boxH * 0.30)));
    text(signName, 0, boxH * 0.5 + 4);
  }

  pop();
}

function drawSolarShip(r, sunLonDeg, shipCol, isSelected, flickerAlpha = 0) {
  const shipSpan = TWO_PI / 3;
  const shipDiameter = r;
  const shipRadius = shipDiameter * 0.5;
  const trackRadius = r * 0.80;

  const s = sin(radians(sunLonDeg));
  const t = map(s, -1, 1, 1, 0);

  const halfAngleOnTrack = asin(constrain((shipRadius * sin(shipSpan * 0.5)) / trackRadius, -1, 1));
  const centerAng = map(t, 0, 1, halfAngleOnTrack, PI - halfAngleOnTrack);

  const midX = cos(centerAng) * trackRadius;
  const midY = sin(centerAng) * trackRadius;

  const arcCenterX = midX - cos(centerAng) * shipRadius;
  const arcCenterY = midY - sin(centerAng) * shipRadius;

  const startAng = centerAng - shipSpan * 0.5;
  const endAng = centerAng + shipSpan * 0.5;

  const lineW = r * 0.135;

  noFill();
  if (isSelected) {
    stroke(shipCol[0], shipCol[1], shipCol[2], 120);
    strokeWeight(lineW + r * 0.05);
    strokeCap(ROUND);
    arc(arcCenterX, arcCenterY, shipDiameter, shipDiameter, startAng, endAng);
  }

  stroke(shipCol[0], shipCol[1], shipCol[2], 255);
  strokeWeight(lineW);
  strokeCap(ROUND);
  arc(arcCenterX, arcCenterY, shipDiameter, shipDiameter, startAng, endAng);

  if (flickerAlpha > 0) {
    noFill();
    stroke(255, 240, 165, flickerAlpha);
    strokeWeight(lineW + max(2.2, r * 0.04));
    strokeCap(ROUND);
    arc(arcCenterX, arcCenterY, shipDiameter, shipDiameter, startAng, endAng);
  }

  return {
    x: midX,
    y: midY
  };
}

function drawDiscLayer(cx, cy, r, state, now) {
  motiveHitboxes = [];

  const patina = [28, 76, 74];
  const minsToMidnight = abs(minutesDiff(now, state.trueMidnight));

  const isActiveDate = !customDateTime && simOffsetMinutes === 0;
  const edgeFlickerWave = 0.5 + 0.5 * sin(frameCount * 0.09) * cos(frameCount * 0.19);
const edgeFlickerAlpha =
  90 + 50* abs(sin(frameCount * 0.2));




  const mod90 = ((state.sunLon % 90) + 90) % 90;
  const distToCardinal = min(mod90, 90 - mod90);
  const isCardinalSun = distToCardinal <= 3.0;
  const shipFlickerAlpha = isCardinalSun ? 58 + 88 * edgeFlickerWave : 0;

  const solarStyle = getSolarLightStyle(now, state);
  const noonSunCol = [252, 208, 62];
  const isDay = now >= state.sunrise && now < state.sunset;
  const horizonBoost = isDay ? 1.0 : 0.85;
  const hasActiveEvent = (cachedEvents?.items || []).some(item => isEventActiveAt(item, now));
  const zodiacPulse = 0.72 + 0.28 * sin(frameCount * 0.08);
  const zodiacBoost = (state.aspects.length > 0 || hasActiveEvent)
    ? zodiacPulse
    : 0.55;

  push();
  translate(cx, cy);

  noStroke();
  fill(26, 46, 58, 70);
  circle(0, 0, r * 2.34);

  noStroke();
  fill(patina[0], patina[1], patina[2]);
  circle(0, 0, r * 2);

  if (scheibeImg) {
    drawingContext.save();
    drawingContext.beginPath();
    drawingContext.arc(0, 0, r, 0, TWO_PI);
    drawingContext.clip();

    tint(190, 210, 205, 65);
    imageMode(CENTER);
    image(scheibeImg, 0, 0, r * 2, r * 2);
    noTint();

    drawingContext.restore();
  }

  noFill();
  stroke(18, 52, 52, 160);
  strokeWeight(r * 0.07);
  circle(0, 0, r * 1.88);

  noFill();
  stroke(196, 154, 72, 100);
  strokeWeight(2.2);
  circle(0, 0, r * 2);

  const arcRadius = r * 1.92;
  const halfSpanDeg = lerp(18, 52, state.dayLengthNorm);
  const arcAlpha = lerp(125, 240, state.dayLengthNorm) * horizonBoost;
  const arcWeight = selectedMotive === "horizon"
    ? r * 0.05
    : r * lerp(0.02, 0.052, state.dayLengthNorm);

  noFill();
  stroke(214, 172, 82, selectedMotive === "horizon" ? 255 : arcAlpha);
  strokeWeight(arcWeight);
  arc(0, 0, arcRadius, arcRadius, radians(180 - halfSpanDeg), radians(180 + halfSpanDeg));
  arc(0, 0, arcRadius, arcRadius, radians(-halfSpanDeg), radians(halfSpanDeg));

  const leftArcX = cos(PI) * (r * 0.94);
  const leftArcY = sin(PI) * (r * 0.94);
  const rightArcX = cos(0) * (r * 0.94);
  const rightArcY = sin(0) * (r * 0.94);
  motiveHitboxes.push({ id: "horizon", x: cx + leftArcX, y: cy + leftArcY, hitR: r * 0.20 });
  motiveHitboxes.push({ id: "horizon", x: cx + rightArcX, y: cy + rightArcY, hitR: r * 0.20 });

  const shipPos = drawSolarShip(r, state.sunLon, noonSunCol, selectedMotive === "ship", shipFlickerAlpha);
  motiveHitboxes.push({ id: "ship", x: cx + shipPos.x, y: cy + shipPos.y, hitR: r * 0.22 });

  const bodyBaseR = r * 0.21;

  const sunX = -r * 0.28;
  const sunY = r * 0.06;
  const sunR = bodyBaseR;

  noStroke();
  fill(solarStyle.haloCol[0], solarStyle.haloCol[1], solarStyle.haloCol[2], solarStyle.haloAlpha);
  circle(sunX, sunY, sunR * 2.55);

  if (selectedMotive === "sun") {
    noFill();
    stroke(255, 232, 150, 235);
    strokeWeight(2);
    circle(sunX, sunY, sunR * 2.45);
  }

  fill(solarStyle.fillCol[0], solarStyle.fillCol[1], solarStyle.fillCol[2], solarStyle.alpha);
  noStroke();
  circle(sunX, sunY, sunR * 2);

  if (isActiveDate || !isDay) {
  noFill();

  const flicker = isDay
    ? edgeFlickerAlpha
    : 30 + 30 * abs(sin(frameCount * 0.12));

  stroke(255, 240, 165, flicker);
  strokeWeight(max(1.8, r * 0.032));

  circle(sunX, sunY, sunR * 2 + max(1.8, r * 0.032));
}


  motiveHitboxes.push({ id: "sun", x: cx + sunX, y: cy + sunY, hitR: r * 0.24 });

  const moonX = r * 0.34;
  const moonY = r * 0.04;
  const moonR = bodyBaseR;

  if (selectedMotive === "moon") {
    noFill();
    stroke(232, 240, 250, 235);
    strokeWeight(2);
    circle(moonX, moonY, moonR * 2.25);
  }

  drawMoonPhaseDisc(moonX, moonY, moonR, state.moonElongation, patina, isDay);

  motiveHitboxes.push({ id: "moon", x: cx + moonX, y: cy + moonY, hitR: r * 0.24 });

  const signIdx = floor((((state.sunLon % 360) + 360) % 360) / 30);
  // Die Himmelsscheibe verwendet das traditionelle 30-Grad-Sonnenzeichen.
  const signName = ZODIAC[signIdx];
  const signSym = ZODIAC_SYMS[signIdx];
  const constX = r * 0.02;
  const constY = -r * 0.50;
  const constW = r * 0.58;
  const constH = r * 0.45;

  drawSunZodiacConstellation(
    constX,
    constY,
    constW,
    constH,
    signName,
    signSym,
    selectedMotive === "zodiac",
    zodiacBoost
  );

  motiveHitboxes.push({
    id: "zodiac",
    x: cx + constX,
    y: cy + constY,
    hitR: max(constW, constH) * 0.58
  });

  if (minsToMidnight <= 120) {
    const strength = map(minsToMidnight, 120, 0, 0.15, 1.0, true);
    noFill();
    stroke(140, 195, 255, 210 * strength);
    strokeWeight(3);
    arc(0, 0, r * 2.04, r * 2.04, PI * 0.25, PI * 0.75);
  }

  pop();
}

// Astronomischer Tierkreis: 13 IAU-Sternbildregionen statt 12 gleich grosser Zeichen.
// Feste Mittelpunkte aus den IAU-Ekliptikgrenzen fuer 2026 (gerundet auf 0.01 Grad).
// Die Sternfiguren sind bewusst schematische Miniaturen, keine Sternkartenprojektion.
const OUTER_ZODIAC = [
  ["Fische", "♓", 10.54], ["Widder", "♈", 41.425], ["Stier", "♉", 72.15],
  ["Zwillinge", "♊", 104.435], ["Krebs", "♋", 128.385], ["Löwe", "♌", 156.32],
  ["Jungfrau", "♍", 196.21], ["Waage", "♎", 229.815],
  ["Skorpion", "♏", 244.73], ["Schlangenträger", "⛎", 257.32],
  ["Schütze", "♐", 283.32], ["Steinbock", "♑", 313.94],
  ["Wassermann", "♒", 339.94]
];
// Ekliptische Eintrittslaengen der Sonne an den IAU-Sternbildgrenzen, Bezugsjahr 2026.
// Nicht die 12 astrologischen 30-Grad-Grenzen. Keine zeitabhaengige Neuberechnung.
const ZODIAC_IAU_BOUNDS_2026 = [
  ["Widder", 29.06], ["Stier", 53.79], ["Zwillinge", 90.51],
  ["Krebs", 118.36], ["Löwe", 138.41], ["Jungfrau", 174.23],
  ["Waage", 218.19], ["Skorpion", 241.44],
  ["Schlangenträger", 248.02], ["Schütze", 266.62],
  ["Steinbock", 300.02], ["Wassermann", 327.86], ["Fische", 352.02]
];
function zodiacConstellationAtLongitude(lon) {
  const angle = ((lon % 360) + 360) % 360;
  for (let i = ZODIAC_IAU_BOUNDS_2026.length - 1; i >= 0; i--) {
    if (angle >= ZODIAC_IAU_BOUNDS_2026[i][1]) return ZODIAC_IAU_BOUNDS_2026[i][0];
  }
  return "Fische";
}
const OPHIUCHUS_STARS = {
  stars: [[-0.35, -0.32], [0.27, -0.34], [0.44, -0.06], [0.18, 0.31], [-0.22, 0.34], [-0.43, 0.01], [0, -0.03]],
  edges: [[0, 1], [1, 2], [2, 3], [3, 4], [4, 5], [5, 0], [0, 6], [6, 3]]
};
// Dynamischer Ekliptikschnitt der IAU-Sternbilder; Monatscache 1976-2076.
let outerZodiacCurrent = OUTER_ZODIAC;
let outerZodiacBoundsCurrent = ZODIAC_IAU_BOUNDS_2026;
const outerZodiacMonthlyCache = new Map();
const TROPICAL_ZODIAC_RING = [
  ["Widder","♈",15],["Stier","♉",45],["Zwillinge","♊",75],
  ["Krebs","♋",105],["Löwe","♌",135],["Jungfrau","♍",165],
  ["Waage","♎",195],["Skorpion","♏",225],["Schütze","♐",255],
  ["Steinbock","♑",285],["Wassermann","♒",315],["Fische","♓",345]
];
const tropicalZodiacNamesVisible = new Set();
function constellationOnEcliptic(lon, date, rotation) {
  const angle = lon * Math.PI / 180;
  const vector = new Astronomy.Vector(Math.cos(angle), Math.sin(angle), 0, date);
  return iauConstellationFromVector(Astronomy.RotateVector(rotation, vector));
}
function outerZodiacForDate(date) {
  if (!(date instanceof Date) || date.getUTCFullYear() < 1976 || date.getUTCFullYear() > 2076 ||
      typeof Astronomy === "undefined" || typeof Astronomy.Constellation !== "function") {
    return {bounds: ZODIAC_IAU_BOUNDS_2026, figures: OUTER_ZODIAC};
  }
  const key = `${date.getUTCFullYear()}-${date.getUTCMonth()}`;
  if (outerZodiacMonthlyCache.has(key)) return outerZodiacMonthlyCache.get(key);
  try {
    const epoch = new Date(Date.UTC(date.getUTCFullYear(), date.getUTCMonth(), 15, 12));
    const rotation = Astronomy.InverseRotation(Astronomy.Rotation_EQJ_ECT(epoch));
    const bounds = ZODIAC_IAU_BOUNDS_2026.map(([name, estimate]) => {
      let lo = estimate - 3, hi = estimate + 3;
      if (constellationOnEcliptic(lo, epoch, rotation) === name ||
          constellationOnEcliptic(hi, epoch, rotation) !== name) throw new Error("Grenze nicht eingeklammert: " + name);
      for (let j = 0; j < 20; j++) {
        const mid = (lo + hi) / 2;
        if (constellationOnEcliptic(mid, epoch, rotation) === name) hi = mid;
        else lo = mid;
      }
      return [name, (lo + hi) / 2];
    });
    const symbols = new Map(OUTER_ZODIAC.map(([name, symbol]) => [name, symbol]));
    const figures = bounds.map(([name, start], i) => {
      const end = i === bounds.length - 1 ? bounds[0][1] + 360 : bounds[i + 1][1];
      return [name, symbols.get(name), ((start + end) / 2) % 360];
    });
    const result = {bounds, figures};
    if (outerZodiacMonthlyCache.size > 24) outerZodiacMonthlyCache.clear();
    outerZodiacMonthlyCache.set(key, result);
    return result;
  } catch (err) {
    console.warn("Dynamischer Sternbildring nicht verfügbar", err);
    return {bounds: ZODIAC_IAU_BOUNDS_2026, figures: OUTER_ZODIAC};
  }
}

function getOuterZodiacRadius(ringR) {
  // Auf schmalen Bildschirmen bleibt der Ring innerhalb der Zeichenflaeche.
  return min(ringR + 65, width * 0.5 - 19);
}
// Ermittelt das naechste Sternbild anhand der angezeigten Ringposition.
function outerZodiacHit(px, py) {
  const orbit = getOuterZodiacRadius(discGeom.ringR);
  const radius = dist(px, py, discGeom.cx, discGeom.cy);
  if (abs(radius - orbit) > 25) return null;
  let nearest = null, best = Infinity;
  for (const [name, , longitude] of (showOuterZodiacSymbols ? [] : outerZodiacCurrent)) {
    const a = radians(longitude - 90);
    const x = discGeom.cx + cos(a) * orbit;
    const y = discGeom.cy + sin(a) * orbit;
    const d = dist(px, py, x, y);
    if (d < best) { best = d; nearest = {name, type:"constellation"}; }
  }
  // Der klassische Tierkreis liegt fest bei 15,45,...345 Grad.
  // Ein Klick auf dessen Position kann den Namen separat einblenden.
  for (const [name, , longitude] of (showOuterZodiacSymbols ? TROPICAL_ZODIAC_RING : [])) {
    const a = radians(longitude - 90);
    const x = discGeom.cx + cos(a) * orbit;
    const y = discGeom.cy + sin(a) * orbit;
    const d = dist(px, py, x, y);
    if (d < best) { best = d; nearest = {name, type:"tropical"}; }
  }
  return best <= 30 ? nearest : {name:null, type:null};
}
// Nur freie Bereiche innerhalb der Scheibe: keine Planeten, Knoten oder Motive.
function isEmptyDiscArea(px, py) {
  if (dist(px, py, discGeom.cx, discGeom.cy) > discGeom.r) return false;
  if (py <= topBarHeight + 2) return false;
  for (const box of symbolHitboxes) {
    if (dist(px, py, box.x, box.y) <= box.hitR + 10) return false;
  }
  for (const box of nodeHitboxes) {
    if (dist(px, py, box.x, box.y) <= box.hitR + 10) return false;
  }
  for (const box of motiveHitboxes) {
    if (dist(px, py, box.x, box.y) <= box.hitR + 6) return false;
  }
  return true;
}

function setupEmptyDiscLongPress(cnv) {
  const el = cnv.elt;
  const position = ev => {
    const rect = el.getBoundingClientRect();
    return { x: (ev.clientX - rect.left) * width / rect.width,
             y: (ev.clientY - rect.top) * height / rect.height };
  };
  const clear = () => {
    if (emptyDiscPress?.timer) clearTimeout(emptyDiscPress.timer);
    emptyDiscPress = null;
  };
  el.addEventListener("pointerdown", ev => {
    if (ev.button !== 0 || emptyDiscPress) return;
    const p = position(ev);
    if (!isEmptyDiscArea(p.x, p.y)) return;
    const press = { id: ev.pointerId, x: p.x, y: p.y, canceled: false, fired: false, timer: null };
    emptyDiscPress = press;
    press.timer = setTimeout(() => {
      if (emptyDiscPress !== press || press.canceled) return;
      showAspectLines = !showAspectLines;
      press.fired = true;
    }, ASPECT_LONG_PRESS_MS);
  });
  el.addEventListener("pointermove", ev => {
    const press = emptyDiscPress;
    if (!press || ev.pointerId !== press.id) return;
    const p = position(ev);
    if (dist(p.x, p.y, press.x, press.y) > 16 || !isEmptyDiscArea(p.x, p.y)) {
      press.canceled = true;
      if (press.timer) clearTimeout(press.timer);
    }
  });
  el.addEventListener("pointerup", ev => {
    const press = emptyDiscPress;
    if (!press || ev.pointerId !== press.id) return;
    if (!press.fired && !press.canceled) handleCanvasPressAt(press.x, press.y);
    clear();
  });
  el.addEventListener("pointercancel", clear);
  el.addEventListener("contextmenu", ev => {
    const p = position(ev);
    if (isEmptyDiscArea(p.x, p.y)) ev.preventDefault();
  });
}

function setupOuterZodiacLongPress(cnv) {
  const el = cnv.elt;
  const position = ev => {
    const rect = el.getBoundingClientRect();
    return { x: (ev.clientX - rect.left) * width / rect.width,
             y: (ev.clientY - rect.top) * height / rect.height };
  };
  const clearPress = () => {
    if (outerZodiacPress?.timer) clearTimeout(outerZodiacPress.timer);
    outerZodiacPress = null;
  };
  el.addEventListener("pointerdown", ev => {
    if (ev.button !== 0 || outerZodiacPress) return;
    const p = position(ev);
    const hit = outerZodiacHit(p.x, p.y);
    if (!hit) return;
    ev.preventDefault();
    const press = { id: ev.pointerId, x: p.x, y: p.y, name: hit.name, type: hit.type,
                    fired: false, canceled: false, timer: null };
    outerZodiacPress = press;
    if (hit.name) {
      press.timer = setTimeout(() => {
        if (outerZodiacPress !== press || press.canceled) return;
        const names = hit.type === "tropical" ? tropicalZodiacNamesVisible : outerZodiacNamesVisible;
        if (names.has(hit.name)) names.delete(hit.name);
        else names.add(hit.name);
        press.fired = true;
      }, OUTER_ZODIAC_LONG_PRESS_MS);
    }
    try { el.setPointerCapture(ev.pointerId); } catch (_) {}
  });
  el.addEventListener("pointermove", ev => {
    const press = outerZodiacPress;
    if (!press || ev.pointerId !== press.id) return;
    const p = position(ev);
    if (dist(p.x, p.y, press.x, press.y) > 16) {
      press.canceled = true;
      if (press.timer) clearTimeout(press.timer);
    }
  });
  el.addEventListener("pointerup", ev => {
    const press = outerZodiacPress;
    if (!press || ev.pointerId !== press.id) return;
    if (!press.fired && !press.canceled) showOuterZodiacSymbols = !showOuterZodiacSymbols;
    clearPress();
  });
  el.addEventListener("pointercancel", clearPress);
  el.addEventListener("contextmenu", ev => {
    const p = position(ev);
    if (outerZodiacHit(p.x, p.y)) ev.preventDefault();
  });
}

// Hält jede Beschriftung einschließlich Hintergrund vollständig auf der Zeichenfläche.
// Die Position bleibt nahe dem zugehörigen Zeichen, auch bei schmalen Displays.
function drawFittedZodiacName(name, localX, localY, cx, cy, astronomical) {
  const margin = 7;
  const boxH = 22;
  const maxW = max(48, width - 2 * margin);
  push();
  textAlign(CENTER, CENTER);
  let fs = width < 420 ? 12 : 14;
  textSize(fs);
  while (textWidth(name) + 14 > maxW && fs > 9) {
    fs -= 1;
    textSize(fs);
  }
  const boxW = min(maxW, textWidth(name) + 14);
  const x = constrain(localX, margin + boxW / 2 - cx, width - margin - boxW / 2 - cx);
  const y = constrain(localY, margin + boxH / 2 - cy, height - margin - boxH / 2 - cy);
  noStroke();
  rectMode(CENTER);
  fill(astronomical ? color(11, 15, 23, 235) : color(32, 24, 12, 235));
  rect(x, y, boxW, boxH, 5);
  fill(astronomical ? color(255, 228, 165, 250) : color(248, 215, 132, 255));
  text(name, x, y - 1);
  pop();
}

function drawOuterZodiac(cx, cy, ringR) {
  const orbit = getOuterZodiacRadius(ringR);
  const size = width < 420 ? 40 : (width < 60 ? 15 : 80);
  push();
  translate(cx, cy);
  // Ringteilung folgt der gewaehlten Anzeige:
  // Glyphen sichtbar: 12 tropische 30-Grad-Segmente ab 0 Grad Widder.
  // Glyphen ausgeblendet: 13 astronomische IAU-Sternbildregionen.
  const boundaryR = orbit - (width < 420 ? 19 : 24);
  const ringSegments = showOuterZodiacSymbols
    ? Array.from({length: 12}, (_, i) => [i * 30, (i + 1) * 30])
    : outerZodiacBoundsCurrent.map((entry, i) => [
        entry[1],
        i === outerZodiacBoundsCurrent.length - 1
          ? outerZodiacBoundsCurrent[0][1] + 360
          : outerZodiacBoundsCurrent[i + 1][1]
      ]);
  noFill();
  strokeWeight(1);
  for (const [start, end] of ringSegments) {
    stroke(143, 166, 185, 65);
    beginShape();
    for (let a = start; a <= end; a += 2) {
      vertex(cos(radians(a - 90)) * boundaryR, sin(radians(a - 90)) * boundaryR);
    }
    vertex(cos(radians(end - 90)) * boundaryR, sin(radians(end - 90)) * boundaryR);
    endShape();
    stroke(188, 207, 219, 120);
    const t = radians(start - 90);
    line(cos(t) * (boundaryR - 4), sin(t) * (boundaryR - 4),
         cos(t) * (boundaryR + 4), sin(t) * (boundaryR + 4));
  }
  for (const [name, symbol, longitude] of outerZodiacCurrent) {
    const angle = radians(longitude - 90);
    const x = cos(angle) * orbit, y = sin(angle) * orbit;
    const spec = name === "Schlangenträger" ? OPHIUCHUS_STARS : ZODIAC_CONSTELLATIONS[name];
    if (!spec) continue;
    push();
    translate(x, y);
    // Sterne und Verbindungslinien dezent; immer sichtbar.
    stroke(171, 191, 206, 105);
    strokeWeight(0.9);
    for (const [a, b] of spec.edges) {
      const p = spec.stars[a], q = spec.stars[b];
      if (p && q) line(p[0] * size, p[1] * size, q[0] * size, q[1] * size);
    }
    noStroke();
    fill(203, 219, 231, 150);
    for (const [sx, sy] of spec.stars) circle(sx * size, sy * size, 2.5);
    pop();
  }
  // Tropische Tierkreis-Glyphen: unveraenderliche 12 x 30 Grad, getrennt von IAU-Sternbildern.
  // Die Sternfiguren oben bleiben an den astronomischen Positionen.
  if (showOuterZodiacSymbols) {
    for (const [name, symbol, longitude] of TROPICAL_ZODIAC_RING) {
      const angle = radians(longitude - 90);
      const x = cos(angle) * orbit, y = sin(angle) * orbit;
      push();
      noStroke();
      fill(11, 15, 23, 212);
      circle(x, y, width < 420 ? 19 : 24);
      fill(248, 215, 132, 200);
      textAlign(CENTER, CENTER);
      textSize(width < 420 ? 25 : 35);
      text(symbol, x, y - 1);
      pop();
    }
  }
  // Je nach Modus nur die passenden Namen anzeigen und am Bildschirmrand einpassen.
  for (const [name, , longitude] of (showOuterZodiacSymbols ? TROPICAL_ZODIAC_RING : [])) {
    if (!tropicalZodiacNamesVisible.has(name)) continue;
    const angle = radians(longitude - 90);
    const labelR = orbit + (width < 420 ? 22 : 29);
    drawFittedZodiacName(name, cos(angle) * labelR, sin(angle) * labelR, cx, cy, false);
  }
  for (const [name, , longitude] of (showOuterZodiacSymbols ? [] : outerZodiacCurrent)) {
    if (!outerZodiacNamesVisible.has(name)) continue;
    const angle = radians(longitude - 90);
    const labelR = orbit - (width < 420 ? 37 : 47);
    drawFittedZodiacName(name, cos(angle) * labelR, sin(angle) * labelR, cx, cy, true);
  }
  pop();
}

function lonToRingPoint(lonDeg, ringRadius) {
  const rad = radians(lonDeg - 90);
  return {
    x: cos(rad) * ringRadius,
    y: sin(rad) * ringRadius,
    rad
  };
}

function drawOverlays(cx, cy, r, ringR, state, now) {
  symbolHitboxes = [];
  nodeHitboxes = [];

  const partnerNames = new Set();
  if (selectedBodyName) {
    for (const asp of state.aspects) {
      if (asp.nameA === selectedBodyName) partnerNames.add(asp.nameB);
      if (asp.nameB === selectedBodyName) partnerNames.add(asp.nameA);
    }
  }

  push();
  translate(cx, cy);

  noFill();
  stroke(120, 145, 175, 150);
  strokeWeight(0.8);
  circle(0, 0, ringR * 2);

  if (showAspectLines) for (const asp of state.aspects) {
    const p1 = lonToRingPoint(asp.lonA, ringR);
    const p2 = lonToRingPoint(asp.lonB, ringR);
    const [cr, cg, cb] = asp.col;
    const involvesSelected = selectedBodyName &&
      (asp.nameA === selectedBodyName || asp.nameB === selectedBodyName);
    const alpha = selectedBodyName
      ? (involvesSelected ? 245 : 65)
      : 205;

    noFill();
    stroke(cr, cg, cb, alpha);

    if (asp.style === "conj") {
      strokeWeight(0.8);
      circle(0, 0, ringR * 2);
    } else if (asp.style === "hard") {
      strokeWeight(involvesSelected ? 4.8 : 3.0);
      setLineDash([5, 5]);
      line(p1.x, p1.y, p2.x, p2.y);
      setLineDash([]);
    } else {
      strokeWeight(involvesSelected ? 4.8 : 2.8);
      line(p1.x, p1.y, p2.x, p2.y);
    }
  }

  for (const body of state.bodies) {
    const pt = lonToRingPoint(body.lon, ringR);
    const [cr, cg, cb] = body.col;
    const isSelected = body.name === selectedBodyName;
    const isPartner = partnerNames.has(body.name);

    stroke(cr, cg, cb, 95);
    strokeWeight(1);
    line(cos(pt.rad) * r, sin(pt.rad) * r, pt.x, pt.y);

    if (isSelected || isPartner) {
      noFill();
      stroke(cr, cg, cb, isSelected ? 240 : 185);
      strokeWeight(isSelected ? 2.2 : 1.5);
      circle(pt.x, pt.y, isSelected ? 30 : 24);
    }

    fill(cr, cg, cb);
    noStroke();
    circle(pt.x, pt.y, body.name === "Sonne" || body.name === "Mond" ? 8.5 : 7);

    const labelR = ringR + 24;
    const lx = cos(pt.rad) * labelR;
    const ly = sin(pt.rad) * labelR;

    fill(cr, cg, cb);
    textAlign(CENTER, CENTER);
    textSize(24);
    text(body.sym, lx, ly);

    symbolHitboxes.push({
      name: body.name,
      x: cx + lx,
      y: cy + ly,
      hitR: 22
    });
  }
  textAlign(LEFT, BASELINE);

  // 1. Aufsteigender Mondknoten (☊)
  const northLon = state.northNodeLon;
  const nodePt = lonToRingPoint(northLon, r * 1.03);
  if (selectedNodeId === "northNode") {
    noFill();
    stroke(175, 225, 210, 235);
    strokeWeight(2);
    circle(nodePt.x, nodePt.y, 20);
  }
  fill(175, 225, 210);
  noStroke();
  circle(nodePt.x, nodePt.y, 6.5);
  nodeHitboxes.push({
    id: "northNode",
    sym: "☊",
    title: "Aufsteigender Mondknoten",
    lon: northLon,
    x: cx + nodePt.x,
    y: cy + nodePt.y,
    hitR: 16
  });

  // 2. Absteigender Mondknoten (☋)
  const southLon = (state.northNodeLon + 180) % 360;
  const southNodePt = lonToRingPoint(southLon, r * 1.03);
  if (selectedNodeId === "southNode") {
    noFill();
    stroke(175, 225, 210, 235);
    strokeWeight(2);
    circle(southNodePt.x, southNodePt.y, 20);
  }
  fill(14, 24, 34);
  stroke(175, 225, 210, 225);
  strokeWeight(1.8);
  circle(southNodePt.x, southNodePt.y, 6.5);
  noStroke();
  nodeHitboxes.push({
    id: "southNode",
    sym: "☋",
    title: "Absteigender Mondknoten",
    lon: southLon,
    x: cx + southNodePt.x,
    y: cy + southNodePt.y,
    hitR: 16
  });

  const hasActiveEvent = (cachedEvents?.items || []).some(item => isEventActiveAt(item, now));
  if (hasActiveEvent) {
  noFill();

  for (let i = 24; i >= 1; i--) {
    stroke(245, 211, 126, 7);
    strokeWeight(5);
    circle(0, 0, (r + i * 0.8) * 2);
  }
}


  pop();
}

function drawPopups(state, now) {
  const clickAnchor = lastClickPos || { x: discGeom.cx, y: discGeom.cy };

  if (selectedNodeId) {
    const northLon = state.northNodeLon;
    const southLon = (state.northNodeLon + 180) % 360;
    const isNorth = selectedNodeId === "northNode";
    const sym = isNorth ? "☊" : "☋";
    const label = isNorth ? "Aufsteigender Mondknoten" : "Absteigender Mondknoten";
    const lon = isNorth ? northLon : southLon;
    const oppSym = isNorth ? "☋" : "☊";
    const oppLon = isNorth ? southLon : northLon;

    const titleText = `${sym} ${label} · astrolog. ${degreeToZodiac(lon)}`;
    const subText = `Gegenknoten ${oppSym}: ${degreeToZodiac(oppLon)}`;

    textSize(14);
    const w1 = textWidth(titleText);
    textSize(12.5);
    const w2 = textWidth(subText);

    const badgeW = min(width - 32, max(230, max(w1, w2) + 28));
    const badgeH = 52;
    const bx = constrain(clickAnchor.x - badgeW * 0.5, 16, width - badgeW - 16);
    const by = constrain(clickAnchor.y - badgeH - 14, topBarHeight + 10, height - badgeH - 16);

    push();
    fill(11, 15, 23, 255);
    stroke(175, 225, 210, 235);
    strokeWeight(1.6);
    rect(bx, by, badgeW, badgeH, 7);

    noStroke();
    fill(175, 225, 210);
    textSize(14);
    text(titleText, bx + 12, by + 20);

    fill(232, 238, 245);
    textSize(12.5);
    text(subText, bx + 12, by + 39);
    pop();
  }

  if (selectedBodyName) {
    const bodyObj = state.bodies.find(b => b.name === selectedBodyName);

    if (bodyObj) {
      const myConstellations = state.aspects
        .filter(a => a.nameA === selectedBodyName || a.nameB === selectedBodyName)
        .map(a => {
          const other = a.nameA === selectedBodyName
            ? { sym: a.symB, name: a.nameB }
            : { sym: a.symA, name: a.nameA };
          return `${a.sym} ${other.sym} ${other.name}`;
        });

      const constellationLine = myConstellations.length > 0
        ? myConstellations.join(", ")
        : "kein aktiver Aspekt";

      const titleText = `${bodyObj.sym} ${bodyObj.name} · astrolog. ${degreeToZodiac(bodyObj.lon)}`;
      const astroRegion = bodyObj.name === "Sonne"
        ? `Astronomisch: ${astronomicalConstellationForRule(state, bodyObj.name) || "nicht verfügbar"} (IAU)` : null;
      textSize(14);
      const w1 = textWidth(titleText);
      textSize(12.5);
      const w2 = textWidth(constellationLine);

      const badgeW = min(width - 32, max(200, max(w1, w2) + 28));
      const badgeH = astroRegion ? 70 : 52;
      const bx = constrain(clickAnchor.x - badgeW * 0.5, 16, width - badgeW - 16);
      const by = constrain(clickAnchor.y - badgeH - 14, topBarHeight + 10, height - badgeH - 16);

      push();
      fill(11, 15, 23, 255);
      stroke(bodyObj.col[0], bodyObj.col[1], bodyObj.col[2], 235);
      strokeWeight(1.6);
      rect(bx, by, badgeW, badgeH, 7);

      noStroke();
      fill(bodyObj.col[0], bodyObj.col[1], bodyObj.col[2]);
      textSize(14);
      text(titleText, bx + 12, by + 20);

      fill(232, 238, 245);
      textSize(12.5);
      text(constellationLine, bx + 12, by + 39);
      if (astroRegion) text(astroRegion, bx + 12, by + 57);
      pop();
    }
  }

  if (selectedMotive) {
    const rawLines = getMotiveDetails(selectedMotive, state, now);
    const boxW = min(width - 32, 430);
    const innerW = max(120, boxW - 24);
    const wrappedEntries = [];

    for (let i = 0; i < rawLines.length; i++) {
      const fsLine = i === 0 ? 14 : 12.5;
      const parts = wrapTextLines(rawLines[i], innerW, fsLine);
      for (const p of parts) {
        wrappedEntries.push({ text: p, isTitle: i === 0 });
      }
    }

    const boxH = 22 + wrappedEntries.length * 19;
    const bx = constrain(clickAnchor.x - boxW * 0.5, 16, width - boxW - 16);
    const by = constrain(clickAnchor.y - boxH - 14, topBarHeight + 12, height - boxH - 16);

    push();
    fill(11, 15, 23, 255);
    stroke(196, 154, 72, 230);
    strokeWeight(1.5);
    rect(bx, by, boxW, boxH, 7);

    noStroke();
    for (let i = 0; i < wrappedEntries.length; i++) {
      const entry = wrappedEntries[i];
      if (entry.isTitle) {
        fill(238, 196, 92);
        textSize(14);
      } else {
        fill(232, 238, 245);
        textSize(12.5);
      }
      text(entry.text, bx + 12, by + 19 + i * 19);
    }
    pop();
  }
}

function getQuarterDayNotice(now) {
  const curDayStart = new Date(now.getFullYear(), now.getMonth(), now.getDate(), 0, 0, 0, 0);
  const msPerDay = 86400000;
  const milestones = [
    { name: "Frühlingsäquinoktium", month: 2, day: 20 },
    { name: "Sommersonnenwende", month: 5, day: 21 },
    { name: "Herbstäquinoktium", month: 8, day: 22 },
    { name: "Wintersonnenwende", month: 11, day: 21 }
  ];

  let nearest = null;
  for (const yOffset of [-1, 0, 1]) {
    const yr = now.getFullYear() + yOffset;
    for (const m of milestones) {
      const target = new Date(yr, m.month, m.day, 0, 0, 0, 0);
      const daysUntil = round((target.getTime() - curDayStart.getTime()) / msPerDay);
      if (daysUntil >= 0 && daysUntil <= 7) {
        if (!nearest || daysUntil < nearest.daysUntil) {
          nearest = { name: m.name, daysUntil };
        }
      }
    }
  }

  if (!nearest) return null;
  if (nearest.daysUntil === 0) {
    return `Hinweis: Heute ist ${nearest.name}`;
  }
  const tagWort = nearest.daysUntil === 1 ? "Tag" : "Tage";
  return `Hinweis: Noch ${nearest.daysUntil} ${tagWort} bis ${nearest.name}`;
}

function getMotiveDetails(id, state, now) {
  const sunBody = state.bodies.find(b => b.name === "Sonne");
  const moonBody = state.bodies.find(b => b.name === "Mond");
  const hasActiveEvent = (cachedEvents?.items || []).some(item => isEventActiveAt(item, now));
  const solarStyle = getSolarLightStyle(now, state);

  if (id === "ship") {
    const posPct = round(map(sin(radians(state.sunLon)), -1, 1, 0, 100));
    const lines = [
      `SONNENSCHIFF · astrolog. ${degreeToZodiac(state.sunLon)}`,
      `Position: ${posPct}% (0% = Winter links, 100% = Sommer rechts)`
    ];
    const quarterNotice = getQuarterDayNotice(now);
    if (quarterNotice) {
      lines.push(quarterNotice);
    }
    return lines;
  }
  if (id === "sun") {
    return [
      `SONNE (${solarStyle.label}) · astrolog. ${degreeToZodiac(sunBody ? sunBody.lon : state.sunLon)}`,
      `Auf-/Untergang: ${formatTime(state.sunrise)} / ${formatTime(state.sunset)}`,
      `Wahrer Mittag: ${formatTime(state.trueNoon)} · Wahre Mitternacht: ${formatTime(state.trueMidnight)}`
    ];
  }
  if (id === "moon") {
    return [
      `MOND · ${state.moonPhaseName} (${state.moonElongation.toFixed(0)}°)`,
      `Position: astrolog. ${degreeToZodiac(moonBody ? moonBody.lon : 118)} · Auf-/Untergang: ${formatTime(state.moonrise)} / ${formatTime(state.moonset)}`,
      `Knoten: ☊ astrolog. ${degreeToZodiac(state.northNodeLon)} / ☋ astrolog. ${degreeToZodiac((state.northNodeLon + 180) % 360)}`
    ];
  }
  if (id === "horizon") {
    const h = floor(state.dayLengthHours);
    const m = round((state.dayLengthHours - h) * 60);
    return [
      `HORIZONT & TAGESLÄNGE`,
      `Tageslänge: ${h} Std. ${String(m).padStart(2, "0")} Min. (${round(state.dayLengthNorm * 100)}% Sommer)`,
      `Planetentag: ${state.dayPlanet} · ${state.hourLabel} · ${state.hourPlanet}`
    ];
  }
  const signIdx = floor((((state.sunLon % 360) + 360) % 360) / 30);
  const signName = ZODIAC[signIdx];
  const signSym = ZODIAC_SYMS[signIdx];
  return [
    `SONNENZEICHEN: ${signName.toUpperCase()} (${signSym})`,
    `Sonnenstand: astrolog. ${degreeToZodiac(state.sunLon)}`,
    `Aspekte: ${state.aspects.length > 0 ? state.aspects.length : "keine"} · Cache-Ereignis: ${hasActiveEvent ? "aktiv" : "kein Signal"}`
  ];
}

function getMoonCategory(elongationDeg) {
  const norm = ((elongationDeg % 360) + 360) % 360;
  if (norm < 22.5 || norm >= 337.5) return "new";
  if (norm < 157.5) return "waxing";
  if (norm < 202.5) return "full";
  return "waning";
}

function getTimeCategory(now, state) {
  const twilightWindowMs = 45 * 60000;
  const t = now.getTime();
  if (abs(t - state.sunrise.getTime()) <= twilightWindowMs) return "dawn";
  if (abs(t - state.sunset.getTime()) <= twilightWindowMs) return "dusk";
  if (t >= state.sunrise.getTime() && t < state.sunset.getTime()) return "day";
  return "night";
}

// Astronomische Sternbilder nach IAU, 1976 bis 2076.
const IAU_BODY_NAMES = {Sonne:"Sun", Mond:"Moon", Merkur:"Mercury", Venus:"Venus", Mars:"Mars", Jupiter:"Jupiter", Saturn:"Saturn"};
const IAU_GERMAN_NAMES = {Ari:"Widder",Tau:"Stier",Gem:"Zwillinge",Cnc:"Krebs",Leo:"Löwe",Vir:"Jungfrau",Lib:"Waage",Sco:"Skorpion",Oph:"Schlangenträger",Sgr:"Schütze",Cap:"Steinbock",Aqr:"Wassermann",Psc:"Fische"};
function ruleBodyLongitude(state, bodyName) {
  const name = String(bodyName || "").trim();
  if (["Aufsteigender Mondknoten","Nordknoten","Mondknoten","☊"].includes(name)) return state.northNodeLon;
  if (["Absteigender Mondknoten","Suedknoten","Südknoten","☋"].includes(name)) return normalizeLongitude(state.northNodeLon + 180);
  const body = state.bodies.find(b => b.name === name);
  return body ? body.lon : null;
}
function iauConstellationFromVector(vector) {
  const sphere = Astronomy.SphereFromVector(vector);
  const result = Astronomy.Constellation(sphere.lon / 15, sphere.lat);
  return IAU_GERMAN_NAMES[result.symbol] || result.name || result.symbol;
}
function preciseBodyConstellation(state, bodyName) {
  const date = state.observationDate;
  if (!(date instanceof Date) || date.getUTCFullYear() < 1976 || date.getUTCFullYear() > 2076 ||
      typeof Astronomy === "undefined" || typeof Astronomy.Constellation !== "function") return null;
  const cache = state.iauConstellations || (state.iauConstellations = {});
  if (Object.prototype.hasOwnProperty.call(cache, bodyName)) return cache[bodyName];
  let vector;
  if (IAU_BODY_NAMES[bodyName]) {
    vector = Astronomy.GeoVector(IAU_BODY_NAMES[bodyName], date, true);
  } else {
    const lon = ruleBodyLongitude(state, bodyName);
    if (!Number.isFinite(lon)) return null;
    const rad = lon * Math.PI / 180;
    const ecl = new Astronomy.Vector(Math.cos(rad), Math.sin(rad), 0, date);
    vector = Astronomy.RotateVector(Astronomy.InverseRotation(Astronomy.Rotation_EQJ_ECT(date)), ecl);
  }
  return cache[bodyName] = iauConstellationFromVector(vector);
}
function astronomicalConstellationForRule(state, name) {
  try { return preciseBodyConstellation(state, name); }
  catch (err) { console.warn("IAU-Zuordnung fehlgeschlagen", name, err); return null; }
}
function ruleBodyPositionMatches(factor, state, astronomical) {
  const lon = ruleBodyLongitude(state, factor.body);
  if (!Number.isFinite(lon)) return false;
  const wanted = Array.isArray(factor.match) ? factor.match : [factor.match];
  const actual = astronomical ? astronomicalConstellationForRule(state, factor.body) : ZODIAC[Math.floor(normalizeLongitude(lon) / 30)];
  return wanted.includes(actual);
}

function factorMatches(factor, state, now) {
  const list = Array.isArray(factor.match) ? factor.match : [factor.match];
  const signIdx = floor((((state.sunLon % 360) + 360) % 360) / 30);
  const sunElement = ZODIAC_ELEMENTS[ZODIAC[signIdx]] || "Erde";
  const moonCat = getMoonCategory(state.moonElongation);
  const timeCat = getTimeCategory(now, state);

  switch (factor.kind) {
    case "hourPlanet":
      return list.includes(state.hourPlanet);
    case "dayPlanet":
      return list.includes(state.dayPlanet);
    case "planetAspect":
      return list.some(specStr =>
        state.aspects.some(a => aspectMatchesSpecificPair(a, specStr))
      );
    case "aspect":
      return state.aspects.some(a => list.includes(a.name));
    case "bodySign":
    case "planetSign":
      return ruleBodyPositionMatches(factor, state, false);
    case "bodyConstellation":
    case "planetConstellation":
      return ruleBodyPositionMatches(factor, state, true);
    case "sunSign":
      // Traditionelles tropisches Sonnenzeichen (12 gleich grosse Abschnitte).
      return list.includes(ZODIAC[signIdx]);
    case "sunConstellation":
      // Astronomische IAU-Sternbildregion, einschliesslich Schlangentraeger.
      return list.includes(astronomicalConstellationForRule(state, "Sonne"));
    case "astronomicalElement": {
      const constellation = astronomicalConstellationForRule(state, "Sonne");
      const element = ZODIAC_ELEMENTS[constellation];
      return element !== undefined && list.includes(element);
    }
    case "element":
      return list.includes(sunElement);
    case "moon":
      return list.includes(moonCat);
    case "time":
      // "twilight" bleibt als Sammelbegriff fuer dawn und dusk kompatibel.
      return list.includes(timeCat) ||
        ((timeCat === "dawn" || timeCat === "dusk") && list.includes("twilight"));
    case "event": {
      // Ereignisse nur während ihrer Gültigkeit berücksichtigen.
      // Ohne Präfix wird nach typ gesucht; mit typ:/titel:/vermerk: gezielt.
      const norm = value => String(value ?? "").trim().toLocaleLowerCase("de-DE");
      return (cachedEvents?.items || []).some(item =>
        isEventActiveAt(item, now) && list.some(spec => {
          const query = norm(spec);
          const colon = query.indexOf(":");
          const field = colon < 0 ? "typ" : query.slice(0, colon).trim();
          const expected = colon < 0 ? query : query.slice(colon + 1).trim();
          return expected.length > 0 && ["typ", "titel", "vermerk"].includes(field) &&
            norm(item[field]) === expected;
        })
      );
    }
    default:
      return false;
  }
}

function evaluateOperations(state, now) {
  return OPERATION_RULES.map(rule => {
    let score = 0;
    const activeNotes = [];

    for (const f of (rule.factors || [])) {
      if (factorMatches(f, state, now)) {
        const w = typeof f.weight === "number" ? f.weight : 0;
        score += w;
        const sign = w > 0 ? `+${w}` : `${w}`;
        const txt = f.label || f.kind || "Faktor";
        activeNotes.push(`${txt}(${sign})`);
      }
    }

    const threshold = typeof rule.minGoodScore === "number" ? rule.minGoodScore : 3;
    const rating = score >= threshold ? "gut" : score >= 1 ? "mäßig" : "verhalten";

    return {
      name: rule.name,
      score,
      rating,
      detail: activeNotes.length > 0 ? activeNotes.slice(0, 3).join(" · ") : "neutral"
    };
  });
}

function drawSectionHeading(title, x, y, fs, maxW) {
  fill(145, 190, 225);
  noStroke();
  textSize(fs);
  text(title, x, y);
  stroke(78, 110, 148, 135);
  strokeWeight(1);
  line(x, y + 6, x + min(260, maxW), y + 6);
  noStroke();
}

function drawTarotDayBlock(x, y, maxW, fs, lineH, now, sectionSpec) {
  drawSectionHeading(sectionSpec.title, x, y, fs, maxW);

  const mdKey = formatMonthDayKey(now);
  const rawSpec = dailyCardMap[mdKey] || getTraditionalDecanCard(mdKey);
  const parsed = parseSuiteAndRank(rawSpec);
  const cardSpec = `${parsed.suite} ${parsed.rank}`;
  fill(236, 241, 248);
  textSize(fs);
  text(`Tageskarte (${mdKey}): ${cardSpec}`, x, y + lineH + 4);

  const cardsToShow = matchedTarotCards;
  tarotBoxes = [];
  const { count, cardW, cardH, gap } = sectionSpec.stripMetrics || computeTarotStripMetrics(maxW);
  if (localTarotDecks.length) {
    const visible = getVisibleLocalTarotDecks();
    tarotSelectionStatus = visible.length
      ? `${visible.length} lokale Deck(s): ${visible.map(d => d.name).join(", ")}`
      : "Lokales Deck entspricht dem Server-Deck (nicht doppelt)";
  }
  const imgTopY = y + lineH * 3 + 8 + (tarotPermissionNeeded ? 36 : 0);
  fill(145, 190, 225); textSize(fs - 1);
  text(tarotSelectionStatus, x, y + lineH * 2 + 4);

  if (count === 0) {
    fill(145, 165, 190);
    textSize(fs - 0.5);
    text(`Keine passenden JPG/PNG-Karten in ${TAROT_DIR}/ (Format: Deck <g|w|c|s|p> <00..10|p|kn|q|k>)`, x, imgTopY + fs);
    return imgTopY + lineH;
  }

  for (let i = 0; i < count; i++) {
    const entry = cardsToShow[i];
    const cxCard = x + i * (cardW + gap);
    const imgObj = entry?.img;
    let drawW = cardW;
    let drawH = cardH;

    if (imgObj && imgObj.width > 0 && imgObj.height > 0) {
      const scale = min(cardW / imgObj.width, cardH / imgObj.height, TAROT_MAX_CARD_HEIGHT / imgObj.height);
      drawW = max(1, floor(imgObj.width * scale));
      drawH = min(TAROT_MAX_CARD_HEIGHT, max(1, floor(imgObj.height * scale)));
      push(); imageMode(CORNER); image(imgObj, cxCard, imgTopY, drawW, drawH); pop();
      tarotBoxes.push({x:cxCard,y:imgTopY,w:drawW,h:drawH,entry});
    } else {
      fill(20, 28, 42);
      stroke(90, 115, 150);
      strokeWeight(1);
      rect(cxCard, imgTopY, drawW, drawH, 6);
      noStroke();
      fill(200, 215, 235);
      textSize(fs - 1);
      text(entry?.filename || (i === 0 ? "Serverkarte wird geladen ..." : "Lokale Karte fehlt"), cxCard + 8, imgTopY + 22);
    }

    noFill();
    stroke(120, 145, 175, 120);
    strokeWeight(1);
    rect(cxCard, imgTopY, drawW, drawH, 6);
    noStroke();
  }

  return imgTopY + cardH + 6;
}

function drawOperationsBlock(x, y, maxW, fs, lineH, state, now) {
  const results = evaluateOperations(state, now);
  const activeOpName = magicSelect?.elt?.value || "";

  drawSectionHeading("MAGISCHE OPERATIONEN", x, y, fs, maxW);

  let curY = y + lineH + 4;
  textSize(fs);

  for (const op of results) {
    const isChosen = op.name === activeOpName;
    if (op.rating === "gut") fill(115, 224, 155);
    else if (op.rating === "mäßig") fill(242, 202, 92);
    else fill(195, 207, 222);

    const prefix = isChosen ? "▶ " : "";
    const scoreStr = op.score >= 0 ? `+${op.score}` : `${op.score}`;
    const lineStr = `${prefix}${op.name} — ${op.rating} (${scoreStr})`;
    text(lineStr, x, curY);
    curY += lineH;
  }

  return curY;
}

function setLineDash(list) {
  drawingContext.setLineDash(list);
}

function drawLegendRow(items, x, y, fs, lineH) {
  textSize(fs);
  textAlign(LEFT, BASELINE);
  let curX = x;
  const sep = "    ·    ";
  const sepW = textWidth(sep);

  for (let i = 0; i < items.length; i++) {
    const b = items[i];
    const [cr, cg, cb] = b.col;
    const isSelected = b.name === selectedBodyName;
    const label = `${b.sym} ${b.name}`;
    const itemW = textWidth(label);

    if (isSelected) {
      noFill();
      stroke(cr, cg, cb, 210);
      strokeWeight(1.2);
      rect(curX - 4, y - fs - 1, itemW + 8, fs + 6, 4);
      noStroke();
    }

    fill(cr, cg, cb);
    text(label, curX, y);

    legendHitboxes.push({
      name: b.name,
      x: curX - 4,
      y: y - fs - 1,
      w: itemW + 8,
      h: fs + 6
    });

    curX += itemW;
    if (i < items.length - 1) {
      fill(145, 165, 190);
      text(sep, curX, y);
      curX += sepW;
    }
  }
}

function drawSymbolLegend(x, y, maxW, fs, lineH) {
  legendHitboxes = [];
  drawSectionHeading("SYMBOLE & PLANETEN (TIPPEN FÜR DETAILS)", x, y, fs, maxW);

  drawLegendRow(BODY_META.slice(0, 4), x, y + lineH + 4, fs, lineH);
  drawLegendRow(BODY_META.slice(4), x, y + lineH * 2 + 4, fs, lineH);
  return y + lineH * 2 + 8;
}

function drawHUD(state, now, layout) {
  const { pad, fs, lineH, headerTop, statusLines, sections } = layout;
  const contentW = width - pad * 2;
  const modeTag = isPlaying
    ? `PLAY (${PLAY_SPEEDS[playSpeedIndex]?.label || "aktiv"})`
    : (customDateTime ? "MANUELL" : "LIVE");

  noStroke();

  // Kopfzeile
  fill(242, 246, 252);
  textSize(fs - 0.5);
  layout.headerLocationLines.forEach((line, i) => text(line, pad, headerTop + i * lineH));
  const noonY = headerTop + layout.headerLocationLines.length * lineH;
  fill(185, 202, 222);
  textSize(fs - 0.5);
  layout.headerNoonLines.forEach((line, i) => text(line, pad, noonY + i * lineH));
  if (statusLines.length > 0) {
    fill(130, 225, 165);
    textSize(fs - 0.5);
    const statusY = noonY + layout.headerNoonLines.length * lineH;
    statusLines.forEach((line, i) => text(line, pad, statusY + i * lineH));
  }

  // Alle HUD-Textzeilen umbrechen und ihre tatsächliche Höhe berücksichtigen.
  for (const key of ["planetHour", "sunMoon", "nodeAspects", "aspectsList"]) {
    const section = sections[key];
    drawSectionHeading(section.title, pad, section.y, fs, contentW);
    fill(236, 241, 248);
    textSize(fs);
    if (key === "aspectsList" && state.aspects.length) {
      let lineIndex = 0;
      layout.wrappedSections[key].forEach((row, i) => {
        const col = state.aspects[i].col;
        fill(col[0], col[1], col[2]);
        for (const part of row) {
          text(part, pad, section.y + lineH * (1 + lineIndex) + 4);
          lineIndex++;
        }
      });
    } else {
      drawHudWrappedRows(layout.wrappedSections[key], pad, section.y + lineH + 4, lineH);
    }
  }

  // Sektion 5: Ereignisse
  {
    const y0 = sections.events.y;
    const statusTag = cachedEvents?.status ? ` [${cachedEvents.status}]` : "";
    drawSectionHeading(`${sections.events.title}${statusTag}`, pad, y0, fs, contentW);
    textSize(fs);
    const items = eventOrderedItems(now);
    eventSyncFocus(now, items);
    const rowY = y0 + lineH + 4;
    eventScrollBounds = { x: pad, y: rowY - lineH + 4, w: contentW, h: lineH * EVENT_VISIBLE_ROWS, lineH };
    for (let row = 0; row < EVENT_VISIBLE_ROWS; row++) {
      const item = items[eventScrollOffset + row];
      if (!item) continue;
      const activeNow = isEventActiveAt(item, now);
      fill(activeNow ? 236 : 92, activeNow ? 241 : 102, activeNow ? 248 : 116);
      const mark = activeNow ? "● " : "○ ";
      const note = item.vermerk ? ` (${item.vermerk})` : "";
      const label = `${mark}${item.typ}: ${item.titel}${note}`;
      // Auf die sichtbare Breite kuerzen, damit die Scrollleiste frei bleibt.
      const maxW = contentW - 16;
      let shown = label;
      while (shown.length > 1 && textWidth(shown) > maxW) shown = shown.slice(0, -2) + "…";
      text(shown, pad, rowY + row * lineH);
    }
    if (items.length > EVENT_VISIBLE_ROWS) {
      const barX = width - pad - 5;
      const barY = eventScrollBounds.y;
      const barH = eventScrollBounds.h;
      const thumbH = Math.max(12, barH * EVENT_VISIBLE_ROWS / items.length);
      const maxOffset = items.length - EVENT_VISIBLE_ROWS;
      fill(55, 65, 80);
      rect(barX, barY, 4, barH, 2);
      fill(150, 175, 205);
      rect(barX, barY + (barH - thumbH) * eventScrollOffset / maxOffset, 4, thumbH, 2);
    }
  }

  // Sektion 6: Symbole
  drawSymbolLegend(pad, sections.symbols.y, contentW, fs, lineH);

  // Sektion 7: Magische Operationen
  drawOperationsBlock(pad, sections.operations.y, contentW, fs, lineH, state, now);

  // Sektion 8: Tarot-Tageskarte
  drawTarotDayBlock(pad, sections.tarotDay.y, contentW, fs, lineH, now, sections.tarotDay);

  // Sektion 9: Selbsttest, mit identischem Überschriftenstil und Sektionsabstand.
  drawSectionHeading(sections.selfTest.title, pad, sections.selfTest.y, fs, contentW);

  // Fußzeile
  fill(145, 165, 190);
  noStroke();
  textSize(fs - 1);
  drawHudWrappedRows([wrapTextLines(
    `Leertaste: Play/Pause · Taste ←/→: ${round(simOffsetMinutes)} Min. (0 = Reset)`,
    contentW, fs - 1)], pad, sections.footer.y, lineH);
}

// Ephemeriden: Astronomy Engine v2.1.19 (VSOP87 / Mondmodell).
// Die Bibliothek wird vor dem ersten Aufruf von computeSkyState geladen.
let ephemerisReady = false;
let ephemerisError = "";
function loadEphemeris() {
  const urls = [
    "astronomy.browser.min.js", // bevorzugt: lokale Kopie, auch offline
    "https://cdn.jsdelivr.net/npm/astronomy-engine@2.1.19/astronomy.browser.min.js"
  ];
  function tryNext(i) {
    if (typeof Astronomy !== "undefined") { ephemerisReady = true; return; }
    if (i >= urls.length) {
      ephemerisError = "Ephemeridenbibliothek fehlt. astronomy.browser.min.js bereitstellen.";
      return;
    }
    const script = document.createElement("script");
    script.src = urls[i];
    script.onload = () => {
      if (typeof Astronomy !== "undefined") ephemerisReady = true;
      else tryNext(i + 1);
    };
    script.onerror = () => tryNext(i + 1);
    document.head.appendChild(script);
  }
  tryNext(0);
}
function normalizeLongitude(deg) {
  return ((deg % 360) + 360) % 360;
}
function eclipticLongitudeAt(body, date) {
  // GeoVector: geozentrisch, Lichtlaufzeitkorrektur aktiv.
  // Ecliptic: Umrechnung auf die wahre Ekliptik des Datums.
  const v = Astronomy.GeoVector(body, date, true);
  const lon = Astronomy.Ecliptic(v).elon;
  if (!Number.isFinite(lon)) throw new Error("Ungültige Ephemeride: " + body);
  return normalizeLongitude(lon);
}
function localDayKey(date) {
  return `${date.getFullYear()}-${date.getMonth()}-${date.getDate()}`;
}
const riseSetCache = new Map();
function riseSetOnLocalDay(body, observer, direction, dayStart) {
  const key = `${body}|${observer.latitude}|${observer.longitude}|${direction}|${localDayKey(dayStart)}`;
  if (riseSetCache.has(key)) return riseSetCache.get(key);
  if (riseSetCache.size > 500) riseSetCache.clear();
  // Suche ab Vortag, damit auch Ereignisse kurz nach lokaler Mitternacht
  // bei allen Zeitzonen korrekt erfasst werden.
  const from = new Date(dayStart.getTime() - 86400000);
  const target = localDayKey(dayStart);
  let cursor = from;
  for (let k = 0; k < 5; k++) {
    const event = Astronomy.SearchRiseSet(body, observer, direction, cursor, 3);
    if (!event) { riseSetCache.set(key, null); return null; }
    const when = event.date;
    if (localDayKey(when) === target) { riseSetCache.set(key, when); return when; }
    if (when.getTime() >= new Date(dayStart.getFullYear(), dayStart.getMonth(), dayStart.getDate() + 1).getTime()) { riseSetCache.set(key, null); return null; }
    cursor = new Date(when.getTime() + 1000);
  }
  riseSetCache.set(key, null);
  return null;
}
// Momentaner (oskulierender) aufsteigender Mondknoten aus dem
// geozentrischen Orts- und Geschwindigkeitsvektor des Mondes.
// Anders als ein mittlerer Knoten erfasst er die Schwankungen der Mondbahn.
function computeTrueMoonNode(date) {
  function moonEclipticCartesian(t) {
    const geo = Astronomy.GeoVector("Moon", t, true);
    const ecl = Astronomy.Ecliptic(geo);
    const lon = ecl.elon * Math.PI / 180;
    const lat = ecl.elat * Math.PI / 180;
    const r = Math.hypot(geo.x, geo.y, geo.z);
    return [r * Math.cos(lat) * Math.cos(lon),
            r * Math.cos(lat) * Math.sin(lon),
            r * Math.sin(lat)];
  }
  const deltaMs = 30 * 60000;
  const r = moonEclipticCartesian(date);
  const before = moonEclipticCartesian(new Date(date.getTime() - deltaMs));
  const after = moonEclipticCartesian(new Date(date.getTime() + deltaMs));
  const v = after.map((x, i) => (x - before[i]) / (2 * deltaMs / 1000));
  // Drehimpuls h = r x v. Knotenrichtung n = z x h = (-hy, hx, 0).
  const hx = r[1] * v[2] - r[2] * v[1];
  const hy = r[2] * v[0] - r[0] * v[2];
  const nX = -hy, nY = hx;
  if (Math.hypot(nX, nY) < 1e-20) throw new Error("Mondknoten nicht bestimmbar");
  return normalizeLongitude(Math.atan2(nY, nX) * 180 / Math.PI);
}
function computeSkyState(date, loc) {
  if (!ephemerisReady) throw new Error("Ephemeriden noch nicht geladen");
  const dayStart = new Date(date.getFullYear(), date.getMonth(), date.getDate());
  const observer = new Astronomy.Observer(loc.lat, loc.lon, 0);
  const rawLons = {
    Sonne: eclipticLongitudeAt("Sun", date),
    Mond: eclipticLongitudeAt("Moon", date),
    Merkur: eclipticLongitudeAt("Mercury", date),
    Venus: eclipticLongitudeAt("Venus", date),
    Mars: eclipticLongitudeAt("Mars", date),
    Jupiter: eclipticLongitudeAt("Jupiter", date),
    Saturn: eclipticLongitudeAt("Saturn", date)
  };
  const sunrise = riseSetOnLocalDay("Sun", observer, +1, dayStart);
  const sunset = riseSetOnLocalDay("Sun", observer, -1, dayStart);
  const moonrise = riseSetOnLocalDay("Moon", observer, +1, dayStart);
  const moonset = riseSetOnLocalDay("Moon", observer, -1, dayStart);
  if (!sunrise || !sunset) throw new Error("Sonnenauf-/untergang an diesem Ort/Tag nicht verfügbar");
  const dayLengthHours = (sunset.getTime() - sunrise.getTime()) / 3600000;
  // Normierung für die grafische Darstellung, nicht für astronomische Aspekte.
  const latRad = radians(loc.lat);
  const obliquityRad = radians(23.4393);
  function seasonalHours(decl) {
    const cosHa = constrain(-tan(latRad) * tan(decl), -1, 1);
    return 2 * degrees(acos(cosHa)) / 15;
  }
  const minDayHours = seasonalHours(-obliquityRad);
  const maxDayHours = seasonalHours(obliquityRad);
  const dayLengthNorm = constrain((dayLengthHours - minDayHours) / max(0.01, maxDayHours - minDayHours), 0, 1);
  const trueNoon = new Date((sunrise.getTime() + sunset.getTime()) / 2);
  const trueMidnight = new Date(trueNoon.getTime() + 12 * 3600000);
  const dayPlanet = PLANETS[date.getDay()];
  const weekdayShort = ["So", "Mo", "Di", "Mi", "Do", "Fr", "Sa"][date.getDay()];
  const prevDayStart = new Date(date.getFullYear(), date.getMonth(), date.getDate() - 1);
  const nextDayStart = new Date(date.getFullYear(), date.getMonth(), date.getDate() + 1);
  const prevSunset = riseSetOnLocalDay("Sun", observer, -1, prevDayStart);
  const nextSunrise = riseSetOnLocalDay("Sun", observer, +1, nextDayStart);
  const hourInfo = computePlanetaryHour(date, dayPlanet, sunrise, sunset, prevSunset, nextSunrise);
  const bodies = BODY_META.map(meta => ({ ...meta, lon: rawLons[meta.name] }));
  const northNodeLon = computeTrueMoonNode(date);
  const moonElongation = normalizeLongitude(rawLons.Mond - rawLons.Sonne);
  return {
    sunrise, sunset, trueNoon, trueMidnight, dayLengthHours, dayLengthNorm,
    moonrise, moonset, dayPlanet, weekdayShort, ...hourInfo,
    sunLon: rawLons.Sonne, northNodeLon, moonElongation, observationDate: new Date(date.getTime()),
    moonPhaseName: getMoonPhaseName(moonElongation), bodies,
    aspects: computeAspects(bodies)
  };
}
function computeAspects(bodies) {
  const found = [];

  for (let i = 0; i < bodies.length; i++) {
    for (let j = i + 1; j < bodies.length; j++) {
      const a = bodies[i];
      const b = bodies[j];
      const sep = angularDiff(a.lon, b.lon);

      for (const spec of ASPECT_TYPES) {
        const orbDiff = abs(sep - spec.angle);
        if (orbDiff <= spec.orb) {
          found.push({
            nameA: a.name,
            nameB: b.name,
            symA: a.sym,
            symB: b.sym,
            lonA: a.lon,
            lonB: b.lon,
            name: spec.name,
            sym: spec.sym,
            style: spec.style,
            col: spec.col,
            orbDiff
          });
          break;
        }
      }
    }
  }

  found.sort((x, y) => x.orbDiff - y.orbDiff);
  return found;
}

function computePlanetaryHour(now, dayPlanet, sunrise, sunset, prevSunset, nextSunrise) {
  const daytime = now >= sunrise && now < sunset;
  let start, end, firstPlanet, offset;
  if (daytime) {
    start = sunrise; end = sunset; firstPlanet = dayPlanet; offset = 0;
  } else if (now < sunrise) {
    start = prevSunset; end = sunrise;
    firstPlanet = PLANETS[(now.getDay() + 6) % 7]; offset = 12;
  } else {
    start = sunset; end = nextSunrise;
    firstPlanet = dayPlanet; offset = 12;
  }
  if (!start || !end || end <= start) {
    return {hourPlanet: dayPlanet, hourRemainingMin: 0, hourLabel: "nicht verfügbar"};
  }
  const slotMs = (end.getTime() - start.getTime()) / 12;
  const elapsed = max(0, now.getTime() - start.getTime());
  const slot = constrain(floor(elapsed / slotMs), 0, 11);
  const hourPlanet = CHALDEAN[(CHALDEAN.indexOf(firstPlanet) + offset + slot) % 7];
  const hourRemainingMin = max(0, ceil(((slot + 1) * slotMs - elapsed) / 60000));
  const hourLabel = `${slot + 1}. ${daytime ? "Tag" : "Nacht"}-Std.`;
  return {hourPlanet, hourRemainingMin, hourLabel};
}
function degreeToZodiac(lon) {
  const norm = ((lon % 360) + 360) % 360;
  const idx = floor(norm / 30);
  const deg = (norm % 30).toFixed(0);
  return `${ZODIAC[idx]} ${deg}°`;
}

function getMoonPhaseName(elong) {
  if (elong < 22.5 || elong >= 337.5) return "Neumond";
  if (elong < 67.5) return "Zunehmende Sichel";
  if (elong < 112.5) return "Erstes Viertel";
  if (elong < 157.5) return "Zunehmender Mond";
  if (elong < 202.5) return "Vollmond";
  if (elong < 247.5) return "Abnehmender Mond";
  if (elong < 292.5) return "Letztes Viertel";
  return "Abnehmende Sichel";
}

function angularDiff(a, b) {
  const d = abs(((a - b) % 360 + 360) % 360);
  return d > 180 ? 360 - d : d;
}

function minutesDiff(a, b) {
  return (b.getTime() - a.getTime()) / 60000;
}

function formatTime(d) {
  return d instanceof Date && !isNaN(d.getTime()) ? d.toLocaleTimeString("de-DE", { hour: "2-digit", minute: "2-digit" }) : "–";
}

function formatDateDE(d) {
  return d.toLocaleDateString("de-DE", { weekday: "short", day: "2-digit", month: "2-digit", year: "numeric" });
}
