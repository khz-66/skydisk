let scheibeImg = null;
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
let matchedTarotCards = []; // { key, cardSpec, filename, img }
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

function refreshTarotCardsForDate(dateObj) {
  const key = formatMonthDayKey(dateObj);
  if (key === lastTarotLookupKey) return;
  lastTarotLookupKey = key;

  const rawCardSpec = dailyCardMap[key] || getTraditionalDecanCard(key);
  const { suite, rank } = parseSuiteAndRank(rawCardSpec);
  const cardSpec = `${suite} ${rank}`;

  matchedTarotCards = [];
  const activeKeyAtStart = key;
  const seenCandidates = new Set();
  const candidateFilenames = [];

  // 1. Alle passenden Dateien aus manifest.json / files.json (exakt <suit> <rank zweistellig>)
  for (const catFile of tarotFileCatalog) {
    const extLower = (catFile.split(".").pop() || "").toLowerCase();
    if (!TAROT_IMAGE_EXTS.includes(extLower)) continue;
    if (filenameMatchesExactSuiteRank(catFile, suite, rank)) {
      candidateFilenames.push(catFile);
    }
  }

  // 2. Bekannte Deck-Präfixe + direkten Namen "<suit> <rank zweistellig>" prüfen
  const deckList = [
    ...TAROT_PREFERRED_PREFIXES,
    ""
  ];

  for (const prefix of deckList) {
    const prefixVariants = prefix
      ? [prefix.toLowerCase(), capitalizeWords(prefix)]
      : [""];
    for (const pVar of prefixVariants) {
      const baseName = pVar ? `${pVar} ${suite} ${rank}` : `${suite} ${rank}`;
      for (const ext of TAROT_IMAGE_EXTS) {
        candidateFilenames.push(`${baseName}.${ext}`);
      }
    }
  }

  for (const filename of candidateFilenames) {
    const dedupKey = filename.toLowerCase();
    if (seenCandidates.has(dedupKey)) continue;
    seenCandidates.add(dedupKey);

    const fullPath = `${TAROT_DIR}/${filename}`;
    loadImage(
      fullPath,
      (img) => {
        if (formatMonthDayKey(getEffectiveNow()) !== activeKeyAtStart) return;
        if (matchedTarotCards.length >= 3) return;
        const already = matchedTarotCards.some(c => c.filename.toLowerCase() === dedupKey);
        if (!already) {
          matchedTarotCards.push({
            key: activeKeyAtStart,
            cardSpec,
            filename,
            img
          });
        }
      },
      () => {}
    );
  }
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

function findPlanetAspectTime(startDate, planetName, aspectName, horizonDays = 30, stepMinutes = 30) {
  if (!ephemerisReady) return null;
  const stepMs = stepMinutes * 60000;
  const maxSteps = floor((horizonDays * 24 * 60) / stepMinutes);
  const baseMs = startDate.getTime();
  const wantAspect = aspectName && aspectName !== "Beliebig";

  let bestExact = null;
  let bestAspectFallback = null; // nicht zurückgeben: fremde Planetenaspekte sind keine Treffer

  for (let i = 1; i <= maxSteps; i++) {
    const candidate = new Date(baseMs + i * stepMs);
    const st = computeSkyState(candidate, activeLocation);
    if (st.hourPlanet !== planetName) continue;

    if (!wantAspect) {
      return {
        date: candidate,
        state: st,
        matchedAspect: null,
        fallbackUsed: false
      };
    }

    const matchingAspects = st.aspects.filter(a => a.name === aspectName);
    if (matchingAspects.length === 0) continue;

    const withPlanet = matchingAspects.find(
      a => a.nameA === planetName || a.nameB === planetName
    );

    if (withPlanet) {
      if (!bestExact || withPlanet.orbDiff < bestExact.matchedAspect.orbDiff) {
        bestExact = {
          date: candidate,
          state: st,
          matchedAspect: withPlanet,
          fallbackUsed: false
        };
      }
    } else {
      const tightest = matchingAspects[0];
      if (!bestAspectFallback || tightest.orbDiff < bestAspectFallback.matchedAspect.orbDiff) {
        bestAspectFallback = {
          date: candidate,
          state: st,
          matchedAspect: tightest,
          fallbackUsed: true
        };
      }
    }
  }

  return bestExact;
}

function getSelectedHorizonDays() {
  const label = horizonSelect?.elt?.value || "";
  const found = SCAN_HORIZONS.find(h => h.label === label);
  return found ? found.days : 30;
}

async function runMagicScan() {
  if (isPlaying) {
    isPlaying = false;
    lastPlayTickMs = null;
    updatePlayButtonAppearance();
  }
  scanStatusText = "Lade Regeln & scanne...";
  await fetchExternalRules();

  const chosenOpName =
    (magicSelect && magicSelect.elt && magicSelect.elt.value) ||
    (OPERATION_RULES[0] && OPERATION_RULES[0].name) ||
    "";
  const horizonDays = getSelectedHorizonDays();

  const searchStart = getEffectiveNow();
  const bestResult = findOptimalOperationTime(searchStart, chosenOpName, horizonDays, 30);

  if (bestResult) {
    jumpToDateTime(bestResult.date);
    scanStatusText = `Optimum (${horizonDays}d) · ${chosenOpName}: ${formatDateDE(bestResult.date)} ${formatTime(bestResult.date)} · Score ${bestResult.op.score} [${bestResult.op.rating}]`;
  } else {
    scanStatusText = `Scan (${horizonDays}d) · ${chosenOpName}: kein Kandidat gefunden`;
  }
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
  const searchStart = getEffectiveNow();

  const hit = findPlanetAspectTime(searchStart, chosenPlanet, chosenAspect, horizonDays, 30);

  if (hit) {
    jumpToDateTime(hit.date);
    const hourSummary = `${hit.state.hourLabel} (${hit.state.hourPlanet})`;
    const dateSummary = `${formatDateDE(hit.date)} ${formatTime(hit.date)}`;
    if (hit.matchedAspect) {
      const a = hit.matchedAspect;
      const pairNote = hit.fallbackUsed
        ? ` · Aspekt ${a.name} (${a.nameA}/${a.nameB})`
        : ` · ${a.symA} ${a.nameA} ${a.sym} ${a.symB} ${a.nameB}`;
      scanStatusText = `Treffer: ${hourSummary} am ${dateSummary}${pairNote}`;
    } else {
      scanStatusText = `Treffer: ${hourSummary} am ${dateSummary}`;
    }
  } else {
    const aspectNote = chosenAspect !== "Beliebig" ? ` + ${chosenAspect}` : "";
    scanStatusText = `Kein Treffer (${horizonDays}d) für Stunde ${chosenPlanet}${aspectNote}`;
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
  const row3Y = 88;
  const row4Y = 126;
  const row5Y = 164;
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

    topBarHeight = 206;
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
  textFont("sans-serif");
  dailyCardMap = buildDailyCardMap(null);
  setupDateTimeControls();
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

function mousePressed() {
  handleCanvasPressAt(mouseX, mouseY);
}

function computeTarotStripMetrics(contentW) {
  const count = min(3, matchedTarotCards.length);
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
  const headerLinesCount = 2 + statusLines.length;
  const headerBottom = headerTop + headerLinesCount * lineH + 12;

  // 2. Scheibe inkl. Platz für äußere Symbole
  const cx = vw * 0.5;
  const radius = isCompact
    ? max(68, min(vw * 0.24, 138))
    : max(95, min(vw * 0.17, 178));
  const ringR = radius * 1.12;
  const outerSymbolR = ringR + 42;
  const cy = headerBottom + outerSymbolR + 14;
  const discBottom = cy + outerSymbolR + 18;

  // 3. Sektionen unterhalb der Scheibe
  let y = discBottom;
  const sections = {};

  sections.planetHour = { y, title: "PLANETENSTUNDE" };
  y += lineH * 3 + secGap;

  sections.sunMoon = { y, title: "SONNE & MOND" };
  y += lineH * 3 + secGap;

  sections.nodeAspects = { y, title: "MOND & KONSTELLATION" };
  y += lineH * 2 + secGap;

  const activeAspectRows = max(1, state.aspects.length);
  sections.aspectsList = { y, title: "AKTUELLE ASPEKTE" };
  y += lineH * (1 + activeAspectRows) + secGap;

  sections.events = { y, title: "EREIGNISSE" };
  const eventCount = max(1, (cachedEvents?.items || []).length);
  y += lineH * (1 + eventCount) + secGap;

  sections.symbols = { y, title: "SYMBOLE & PLANETEN (TIPPEN FÜR DETAILS)" };
  y += lineH * 2 + secGap + 18;

  // Neue Sektion direkt vor MAGISCHE OPERATIONEN
  const stripMetrics = computeTarotStripMetrics(contentW);
  const tarotImageBlockH = stripMetrics.count > 0 ? (stripMetrics.cardH + 14) : 0;
  sections.tarotDay = { y, title: "TAROT-TAGESKARTE", stripMetrics };
  y += lineH * 2 + tarotImageBlockH + secGap;

  const opsList = evaluateOperations(state, nowForLayout);
  sections.operations = { y, title: "MAGISCHE OPERATIONEN" };
  y += lineH * (1 + opsList.length) + secGap;

  sections.footer = { y };
  const totalNeededHeight = max(windowHeight, y + 36);

  return {
    isCompact,
    pad,
    fs,
    lineH,
    secGap,
    headerTop,
    statusLines,
    cx,
    cy,
    radius,
    ringR,
    sections,
    totalNeededHeight
  };
}

function draw() {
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

  if (abs(height - layout.totalNeededHeight) > 4) {
    resizeCanvas(width, layout.totalNeededHeight);
  }

  discGeom = { cx: layout.cx, cy: layout.cy, r: layout.radius, ringR: layout.ringR };

  drawDiscLayer(layout.cx, layout.cy, layout.radius, state, now);
  drawOverlays(layout.cx, layout.cy, layout.radius, layout.ringR, state, now);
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
    fillCol: [148, 128, 72],
    alpha: 135,
    haloCol: [110, 130, 185],
    haloAlpha: 28
  };
}

function drawMoonPhaseDisc(x, y, rad, elongationDeg, patinaColor) {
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

  fill(248, 214, 118, isSelected ? 255 : 200);
  textAlign(LEFT, TOP);
  textSize(max(13, min(19, boxH * 0.36)));
  text(signSym, -boxW * 0.47, -boxH * 0.47);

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
  const edgeFlickerAlpha = isActiveDate ? 42 + 68 * edgeFlickerWave : 0;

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
  stroke(196, 154, 72, 210);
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

  if (isActiveDate) {
    noFill();
    stroke(255, 240, 165, edgeFlickerAlpha);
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

  drawMoonPhaseDisc(moonX, moonY, moonR, state.moonElongation, patina);

  motiveHitboxes.push({ id: "moon", x: cx + moonX, y: cy + moonY, hitR: r * 0.24 });

  const signIdx = floor((((state.sunLon % 360) + 360) % 360) / 30);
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
  stroke(120, 145, 175, 95);
  strokeWeight(1.2);
  circle(0, 0, ringR * 2);

  for (const asp of state.aspects.slice(0, 5)) {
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
      strokeWeight(involvesSelected ? 3.4 : 2.5);
      circle(0, 0, ringR * 2 + 6);
    } else if (asp.style === "hard") {
      strokeWeight(involvesSelected ? 2.4 : 1.5);
      setLineDash([5, 5]);
      line(p1.x, p1.y, p2.x, p2.y);
      setLineDash([]);
    } else {
      strokeWeight(involvesSelected ? 2.4 : 1.4);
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
    stroke(215, 120, 95, 140);
    strokeWeight(1.4);
    setLineDash([6, 6]);
    circle(0, 0, ringR * 2 + 36);
    setLineDash([]);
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

    const titleText = `${sym} ${label} · ${degreeToZodiac(lon)}`;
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

      const titleText = `${bodyObj.sym} ${bodyObj.name} · ${degreeToZodiac(bodyObj.lon)}`;
      textSize(14);
      const w1 = textWidth(titleText);
      textSize(12.5);
      const w2 = textWidth(constellationLine);

      const badgeW = min(width - 32, max(200, max(w1, w2) + 28));
      const badgeH = 52;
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
      `SONNENSCHIFF · ${degreeToZodiac(state.sunLon)}`,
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
      `SONNE (${solarStyle.label}) · ${degreeToZodiac(sunBody ? sunBody.lon : state.sunLon)}`,
      `Auf-/Untergang: ${formatTime(state.sunrise)} / ${formatTime(state.sunset)}`,
      `Wahrer Mittag: ${formatTime(state.trueNoon)} · Wahre Mitternacht: ${formatTime(state.trueMidnight)}`
    ];
  }
  if (id === "moon") {
    return [
      `MOND · ${state.moonPhaseName} (${state.moonElongation.toFixed(0)}°)`,
      `Position: ${degreeToZodiac(moonBody ? moonBody.lon : 118)} · Auf-/Untergang: ${formatTime(state.moonrise)} / ${formatTime(state.moonset)}`,
      `Knoten: ☊ ${degreeToZodiac(state.northNodeLon)} / ☋ ${degreeToZodiac((state.northNodeLon + 180) % 360)}`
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
    `Sonnenstand: ${degreeToZodiac(state.sunLon)}`,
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
  const inTwilight = abs(t - state.sunrise.getTime()) <= twilightWindowMs ||
    abs(t - state.sunset.getTime()) <= twilightWindowMs;
  if (inTwilight) return "twilight";
  if (t >= state.sunrise.getTime() && t < state.sunset.getTime()) return "day";
  return "night";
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
    case "element":
      return list.includes(sunElement);
    case "moon":
      return list.includes(moonCat);
    case "time":
      return list.includes(timeCat);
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

  const cardsToShow = matchedTarotCards.slice(0, 3);
  const { count, cardW, cardH, gap } = sectionSpec.stripMetrics || computeTarotStripMetrics(maxW);
  const imgTopY = y + lineH * 2 + 8;

  if (count === 0) {
    fill(145, 165, 190);
    textSize(fs - 0.5);
    text(`Keine passenden JPG/PNG-Karten in ${TAROT_DIR}/ (Format: Deck <g|w|c|s|p> <00..10|p|kn|q|k>)`, x, imgTopY + fs);
    return imgTopY + lineH;
  }

  for (let i = 0; i < count; i++) {
    const entry = cardsToShow[i];
    const cxCard = x + i * (cardW + gap);
    const imgObj = entry.img;
    let drawW = cardW;
    let drawH = cardH;

    if (imgObj && imgObj.width > 0 && imgObj.height > 0) {
      const scale = min(cardW / imgObj.width, cardH / imgObj.height, TAROT_MAX_CARD_HEIGHT / imgObj.height);
      drawW = max(1, floor(imgObj.width * scale));
      drawH = min(TAROT_MAX_CARD_HEIGHT, max(1, floor(imgObj.height * scale)));
      image(imgObj, cxCard, imgTopY, drawW, drawH);
    } else {
      fill(20, 28, 42);
      stroke(90, 115, 150);
      strokeWeight(1);
      rect(cxCard, imgTopY, drawW, drawH, 6);
      noStroke();
      fill(200, 215, 235);
      textSize(fs - 1);
      text(entry.filename, cxCard + 8, imgTopY + 22);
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
  textSize(fs + 0.5);
  text(
    `${activeLocation.name} (${activeLocation.lat.toFixed(2)}°, ${activeLocation.lon.toFixed(2)}°) · ${formatDateDE(now)} ${formatTime(now)} [${modeTag}]`,
    pad,
    headerTop
  );

  fill(185, 202, 222);
  textSize(fs - 0.5);
  text(
    `Wahrer Mittag: ${formatTime(state.trueNoon)}   ·   Wahre Mitternacht: ${formatTime(state.trueMidnight)}`,
    pad,
    headerTop + lineH
  );

  if (statusLines.length > 0) {
    fill(130, 225, 165);
    textSize(fs - 0.5);
    for (let i = 0; i < statusLines.length; i++) {
      text(statusLines[i], pad, headerTop + lineH * (2 + i));
    }
  }

  // Sektion 1: Planetenstunde
  {
    const y0 = sections.planetHour.y;
    drawSectionHeading(sections.planetHour.title, pad, y0, fs, contentW);
    fill(236, 241, 248);
    textSize(fs);
    text(`Tag: ${state.dayPlanet} (${state.weekdayShort})`, pad, y0 + lineH + 4);
    text(`Stunde: ${state.hourLabel} · Herrscher ${state.hourPlanet} (${state.hourRemainingMin} Min. verbleibend)`, pad, y0 + lineH * 2 + 4);
  }

  // Sektion 2: Sonne & Mond
  {
    const y0 = sections.sunMoon.y;
    drawSectionHeading(sections.sunMoon.title, pad, y0, fs, contentW);
    fill(236, 241, 248);
    textSize(fs);
    text(`Sonne: Aufgang ${formatTime(state.sunrise)} · Untergang ${formatTime(state.sunset)}`, pad, y0 + lineH + 4);
    text(`Mond: Aufgang ${formatTime(state.moonrise)} · Untergang ${formatTime(state.moonset)} · ${state.moonPhaseName} (${state.moonElongation.toFixed(0)}°)`, pad, y0 + lineH * 2 + 4);
  }

  // Sektion 3: Mond & Konstellation
  {
    const y0 = sections.nodeAspects.y;
    drawSectionHeading(sections.nodeAspects.title, pad, y0, fs, contentW);
    fill(236, 241, 248);
    textSize(fs);
    text(
      `Mondknoten: ☊ ${degreeToZodiac(state.northNodeLon)} / ☋ ${degreeToZodiac((state.northNodeLon + 180) % 360)}`,
      pad,
      y0 + lineH + 4
    );
  }

  // Sektion 4: Aktuelle Aspekte
  {
    const y0 = sections.aspectsList.y;
    drawSectionHeading(sections.aspectsList.title, pad, y0, fs, contentW);
    textSize(fs);
    if (state.aspects.length > 0) {
      for (let i = 0; i < state.aspects.length; i++) {
        const a = state.aspects[i];
        fill(a.col[0], a.col[1], a.col[2]);
        text(
          `${a.symA} ${a.nameA} ${a.sym} ${a.symB} ${a.nameB} (${a.name}, Orb ${a.orbDiff.toFixed(1)}°)`,
          pad,
          y0 + lineH * (1 + i) + 4
        );
      }
    } else {
      fill(195, 207, 222);
      text("Keine aktiven Aspekte im Fenster", pad, y0 + lineH + 4);
    }
  }

  // Sektion 5: Ereignisse
  {
    const y0 = sections.events.y;
    const statusTag = cachedEvents?.status ? ` [${cachedEvents.status}]` : "";
    drawSectionHeading(`${sections.events.title}${statusTag}`, pad, y0, fs, contentW);
    textSize(fs);
    const items = cachedEvents?.items || [];
    for (let i = 0; i < items.length; i++) {
      const item = items[i];
      const activeNow = isEventActiveAt(item, now);
      if (activeNow) {
        fill(236, 241, 248);
      } else {
        fill(92, 102, 116);
      }
      const mark = activeNow ? "● " : "○ ";
      const note = item.vermerk ? ` (${item.vermerk})` : "";
      text(`${mark}${item.typ}: ${item.titel}${note}`, pad, y0 + lineH * (1 + i) + 4);
    }
  }

  // Sektion 6: Symbole
  drawSymbolLegend(pad, sections.symbols.y, contentW, fs, lineH);

  // Sektion 7: Tarot-Tageskarte (vor Magische Operationen)
  drawTarotDayBlock(pad, sections.tarotDay.y, contentW, fs, lineH, now, sections.tarotDay);

  // Sektion 8: Magische Operationen
  drawOperationsBlock(pad, sections.operations.y, contentW, fs, lineH, state, now);

  // Fußzeile
  fill(145, 165, 190);
  noStroke();
  textSize(fs - 1);
  text(
    `Leertaste: Play/Pause · Taste ←/→: ${round(simOffsetMinutes)} Min. (0 = Reset)`,
    pad,
    sections.footer.y
  );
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
    sunLon: rawLons.Sonne, northNodeLon, moonElongation,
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
