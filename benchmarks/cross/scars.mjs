// Quantum scars live only in the JavaScript demo: 500 stadium states by the scaling method.
import { join, dirname } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { performance } from "node:perf_hooks";

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..", "..");
const repeats = Number(process.argv[2] ?? 5);
const warmups = Number(process.argv[3] ?? 2);
const { gauss, levels } = await import(pathToFileURL(join(ROOT, "demos/parts/billiard.js")));

const PI = Math.PI;
const RADIUS = 3;
const HALF = 3;
const STATES = 500;
const cap = (x0) => (n) => gauss(n).map(([s, w]) => {
  const [a, b] = [Math.cos((s * PI) / 2), Math.sin((s * PI) / 2)];
  return [x0 + RADIUS * a, RADIUS * b, a, b, (w * RADIUS * PI) / 2];
});
const BOXES = {
  stadium: {
    reach: HALF + RADIUS,
    area: 4 * HALF * RADIUS + PI * RADIUS ** 2,
    wall: (n) => [...gauss(n).map(([s, w]) => [HALF * s, RADIUS, 0, 1, HALF * w]), ...cap(HALF)(n)],
  },
  circle: { reach: RADIUS, area: PI * RADIUS ** 2, wall: cap(0) },
};

const median = (values) => {
  const ordered = [...values].sort((a, b) => a - b);
  const mid = ordered.length >> 1;
  return ordered.length % 2 ? ordered[mid] : 0.5 * (ordered[mid - 1] + ordered[mid]);
};

function measure(caseName, params, run, check) {
  for (let i = 0; i < warmups; i++) run();
  const samples = [];
  let out;
  for (let i = 0; i < repeats; i++) {
    const start = performance.now();
    out = run();
    samples.push(performance.now() - start);
  }
  return {
    case: caseName,
    params,
    samples_ms: samples,
    median_ms: median(samples),
    min_ms: Math.min(...samples),
    max_ms: Math.max(...samples),
    spread_ms: Math.max(...samples) - Math.min(...samples),
    check: check(out),
  };
}

const rows = [
  measure("scars_stadium", { count: STATES, box: "stadium" }, () => levels(BOXES.stadium, STATES), (out) => ({
    count: out.length,
    k0: out[0].k,
    kLast: out[out.length - 1].k,
  })),
  measure("scars_circle", { count: STATES, box: "circle" }, () => levels(BOXES.circle, STATES), (out) => ({
    count: out.length,
    k0: out[0].k,
    kLast: out[out.length - 1].k,
  })),
];

console.log(JSON.stringify({ schema: 2, track: "scars.js", warmups, repeats, rows }, null, 2));
