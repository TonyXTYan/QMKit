// What the benchmark page is asked to run, as the address of the page says it, and its runs as files. No DOM here, so it also runs in Node.

export const SIZES = [64, 128, 256, 512, 1024, 2048];
/** How long a timing lasts at least, in ms, and how many there are of each: the middle one counts. */
export const CARE = { quick: { go: 40, goes: 3 }, usual: { go: 150, goes: 3 }, careful: { go: 300, goes: 9 } };
export const MOST_STEPS = 50;

const LISTS = { backends: ["js", "wasm", "kept", "simd", "webgl", "webgpu"], demos: ["slit", "ab", "fluid"], sizes: SIZES };
/** Where the page starts: everything but the smallest and the largest grid. */
export const usual = () => ({ backends: [...LISTS.backends], demos: [...LISTS.demos], sizes: [128, 256, 512, 1024], others: true, steps: 2, care: "usual" });

/** The choice in an address such as `?backends=js,webgpu&sizes=256&steps=4`. What it leaves out, or gets wrong, is as usual; `none` is an empty list. */
export function fromAddress(search) {
  const asked = new URLSearchParams(search);
  const choice = usual();
  for (const [key, all] of Object.entries(LISTS)) {
    if (!asked.has(key)) continue;
    const words = asked.get(key).split(",");
    const known = all.filter((v) => words.includes(String(v)));
    if (known.length || words[0] === "none") choice[key] = known;
  }
  if (!choice.backends.includes("js")) choice.backends.unshift("js"); // the others are held against it
  if (asked.get("others") === "no") choice.others = false;
  const steps = Number(asked.get("steps"));
  if (Number.isInteger(steps) && steps >= 1 && steps <= MOST_STEPS) choice.steps = steps;
  if (Object.hasOwn(CARE, asked.get("care") ?? "")) choice.care = asked.get("care");
  return choice;
}

/** The other way: only what is not as usual, so "" for the page as it opens. */
export function toAddress(choice) {
  const words = [];
  const start = usual();
  for (const key of Object.keys(LISTS)) if (choice[key].join() !== start[key].join()) words.push(`${key}=${choice[key].join() || "none"}`);
  if (!choice.others) words.push("others=no");
  if (choice.steps !== start.steps) words.push(`steps=${choice.steps}`);
  if (choice.care !== start.care) words.push(`care=${choice.care}`);
  return words.length ? `?${words.join("&")}` : "";
}

// --- files -------------------------------------------------------------------------------------------------------------------------
export const SCHEMA = 3; // as tools/bench.py writes and reads them
/** What a time is called in a file. */
export const named = {
  demo: (id, steps) => `demo ${id} steps=${steps}`,
  step: (n) => `step n=${n}`,
  picture: (n, steps) => `picture n=${n} steps=${steps}`,
  onCard: (n, steps) => `picture-on-card n=${n} steps=${steps}`,
  other: (id) => `kernel ${id}`,
};

/** A run as a file: `times` is { backend's id: { name of the case: samples in ms } }. */
export function toFile({ times, list, choice, machine, device, date = new Date() }) {
  const { go, goes } = CARE[choice.care];
  return {
    schema: SCHEMA, date: date.toISOString(), made_by: "demos/gpu", ...(device ? { device } : {}), machine,
    policy: { rounds: 1, repeats: goes, warmups: 1, min_ms: go },
    tracks: list.filter((b) => times[b.id]).map((b) => ({
      track: b.id, runtime: `${b.name}, ${b.on}, ${b.digits} precision`,
      rows: Object.entries(times[b.id]).map(([name, samples]) => ({ case: name, samples_ms: [samples], check: {} })),
    })),
  };
}

export const middle = (a) => a.toSorted((p, q) => p - q)[a.length >> 1];

/** What a file says, as `{ from, of(backend, case) }`, whose times are in ms, or undefined. Throws what is wrong with one that is not such a file. */
export function fromFile(text) {
  let file;
  try {
    file = JSON.parse(text);
  } catch {
    throw new Error("this is not a JSON file");
  }
  if (file?.schema !== SCHEMA || !Array.isArray(file.tracks)) throw new Error("this file is not a run that was saved here");
  const times = new Map();
  for (const { track, rows } of file.tracks) {
    if (!Array.isArray(rows)) throw new Error("this file has a track without times");
    for (const row of rows) {
      const samples = Array.isArray(row?.samples_ms) ? row.samples_ms.flat() : [];
      if (!samples.length || !samples.every((v) => Number.isFinite(v) && v >= 0)) throw new Error("this file has times that are not numbers");
      times.set(`${track} ${row.case}`, middle(samples));
    }
  }
  const words = [file.device, String(file.date ?? "").slice(0, 10), file.machine?.cpu].filter((v) => typeof v === "string" && v);
  return { from: words.join(", ").slice(0, 200) || "a saved run", of: (backend, name) => times.get(`${backend} ${name}`) };
}
