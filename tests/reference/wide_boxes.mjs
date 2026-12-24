// What feeds the motion at each scale in the runs of wide_boxes.c, for the tables in docs/quantum-fluid.md. Give it the same options as the run, and the
// files of several seeds in order, the first with `seed` = 1 if nothing else is given. `after` leaves out looks before that time, and json=1 prints one line
// for each run, as in wide_boxes.json. Rates are in 10⁻⁷ of μ·n·c/ξ for each area, with the standard error over the seeds.
// Here `up` is the work of the stresses, ∫ R'·∇(j̄/n̄), on all points, split into what goes to the smooth flow without divergence, that of vortices, and what goes
// to the rest, long sound. `flux` works it out from how ψ changes. `grid` is how much more `flux` gives: an error of the numbers with points as far apart as
// the cores are wide, which goes away on a finer grid. A warm cloud is in neither, so with one the parts do not add up to `growth`.
//
//     node tests/reference/wide_boxes.mjs n=512 box=459 paddles=8 run1.bin run2.bin run3.bin

import { closeSync, fstatSync, openSync, readSync } from "node:fs";
import { Fluid, likeness } from "../../js/fluid.js";

const words = process.argv.slice(2);
const options = Object.fromEntries(words.filter((w) => w.includes("=")).map((w) => w.split("=")).map(([k, v]) => [k, +v]));
const { n = 512, dx = 1, box = 459, paddles = 8, speed = 0.5, waist = 4.9, height = 4, radius = 0.24, off = Infinity, seed = 1, after = 0 } = options;
const files = words.filter((w) => !w.includes("="));
const size = n * n;
const mean = (list) => list.reduce((a, b) => a + b, 0) / list.length;
// From the box down to a quarter of the distance between the paddles, in steps of √2.
const scales = Array.from({ length: 2 * Math.log2(4 * paddles) + 1.5 }, (_, i) => box / 2 ** (i / 2));
const PARTS = ["held", "up", "to vortices", "to sound", "grid", "pressure", "beams", "loop"];

/** The numbers of drand48() after srand48(seed), as the run took them for the phases of its paddles. */
function drand(seed) {
  let x = (BigInt(seed) << 16n) + 0x330en;
  return () => Number((x = (x * 0x5deece66dn + 0xbn) & ((1n << 48n) - 1n))) / 2 ** 48;
}

/** What `flux` gives, with `up` from the stresses and its two parts, and as `grid` the difference from what `flux` has for it. */
function budget(fluid, list) {
  const { grid, psi, dA } = fluid;
  const { kx, ky, sx, sy, other } = grid;
  const waves = (f, by) => { // a field, put through a factor for each wave
    const z = grid.room();
    for (let q = 0; q < size; q++) [z.re[q], z.im[q]] = f(q);
    grid.forward(z);
    for (let q = 0; q < size; q++) {
      const [a, b] = by(q);
      [z.re[q], z.im[q]] = [(z.re[q] * a - z.im[q] * b) / size, (z.re[q] * b + z.im[q] * a) / size];
    }
    return z;
  };
  const field = (f, by) => {
    const z = waves(f, by);
    grid.inverse(z);
    return z;
  };
  const [a, b] = [psi.re, psi.im];
  const [X, Y] = [sx, sy].map((k) => field((q) => [a[q], b[q]], (q) => [0, k[q]]));
  const density = (q) => [a[q] ** 2 + b[q] ** 2, 0];
  // Half the difference of the stresses along x and along y, and the shear: ½(|∂ₓψ|² − |∂ᵧψ|²) − ⅛(∂ₓ² − ∂ᵧ²)n and Re ∂ₓψ*∂ᵧψ − ¼∂ₓ∂ᵧn.
  const [P, Q] = [(q) => (kx[q] ** 2 - ky[q] ** 2) / 8, (q) => (sx[q] * sy[q]) / 4].map((f) => field(density, (q) => [f(q), 0]));
  const once = () => [1, 0];
  const fields = [
    waves(density, once),
    waves((q) => [a[q] * X.im[q] - b[q] * X.re[q], a[q] * Y.im[q] - b[q] * Y.re[q]], once),
    waves((q) => [(X.re[q] ** 2 + X.im[q] ** 2 - Y.re[q] ** 2 - Y.im[q] ** 2) / 2 + P.re[q], X.re[q] * Y.re[q] + X.im[q] * Y.im[q] + Q.re[q]], once),
  ];
  return fluid.flux(list).map((it) => {
    const [n, j, S] = fields.map((f) => {
      const z = grid.room();
      for (let q = 0; q < size; q++) {
        const soft = Math.exp(-grid.k2[q] / (2 * it.K ** 2));
        [z.re[q], z.im[q]] = [f.re[q] * soft, f.im[q] * soft];
      }
      grid.inverse(z);
      return z;
    });
    const rho = n.re.map((v) => Math.max(v, 1e-3));
    const v = waves((q) => [j.re[q] / rho[q], j.im[q] / rho[q]], once);
    // ∂ₓuₓ − ∂ᵧuᵧ and ∂ₓuᵧ + ∂ᵧuₓ of the smooth flow, all of it or only what is along k.
    const work = (along) => {
      const [g, h] = [grid.room(), grid.room()];
      for (let q = 0; q < size; q++) {
        const o = other[q];
        let [xr, xi, yr, yi] = [v.re[q] + v.re[o], v.im[q] - v.im[o], v.im[q] + v.im[o], v.re[o] - v.re[q]].map((w) => w / 2);
        if (along) {
          const k2 = grid.k2[q] || 1;
          const [r, i] = [(sx[q] * xr + sy[q] * yr) / k2, (sx[q] * xi + sy[q] * yi) / k2];
          [xr, xi, yr, yi] = [sx[q] * r, sx[q] * i, sy[q] * r, sy[q] * i];
        }
        [g.re[q], g.im[q]] = [sy[q] * yi - sx[q] * xi, sx[q] * xr - sy[q] * yr];
        [h.re[q], h.im[q]] = [-sx[q] * yi - sy[q] * xi, sx[q] * yr + sy[q] * xr];
      }
      grid.inverse(g);
      grid.inverse(h);
      let sum = 0;
      for (let q = 0; q < size; q++) sum += (S.re[q] - (j.re[q] ** 2 - j.im[q] ** 2) / 2 / rho[q]) * g.re[q] + (S.im[q] - (j.re[q] * j.im[q]) / rho[q]) * h.re[q];
      return sum * dA;
    };
    const [up, sound] = [work(false), work(true)];
    return { ...it, up, "to vortices": up - sound, "to sound": sound, grid: it.up - up };
  });
}

/** Every look of one run: vortices, energies and the budget at each scale, for each area. */
function read(file, seed) {
  const random = drand(seed);
  const phases = Array.from({ length: paddles ** 2 }, () => 2 * Math.PI * random());
  const R = (radius * box) / paddles;
  const beams = (t) => t >= off ? [] : phases.map((p, a) => {
    const [i, j] = [a % paddles, Math.floor(a / paddles)];
    const angle = p + (((i + j) % 2 ? 1 : -1) * speed * t) / R;
    return { x: ((i + 0.5) / paddles - 0.5) * box + R * Math.cos(angle), y: ((j + 0.5) / paddles - 0.5) * box + R * Math.sin(angle), height: height * Math.min(t / 30, 1), waist };
  });
  const fluid = new Fluid({ n, dx, dt: 0.05, box, psi: { re: new Float64Array(size), im: new Float64Array(size) } });
  const x = fluid.grid.x;
  const walls = Float64Array.from({ length: size }, (_, q) => {
    const out = Math.max(Math.abs(x[Math.floor(q / n)]), Math.abs(x[q % n])) - box / 2;
    return out < -20 ? 0 : 2.5 * (1 + Math.tanh(out));
  });
  const bytes = 8 + 12 * size;
  const from = openSync(file);
  const looks = [];
  const raw = Buffer.alloc(bytes);
  const now = new Float32Array(raw.buffer, raw.byteOffset, bytes / 4);
  for (let i = 0; i < Math.floor(fstatSync(from).size / bytes); i++) {
    readSync(from, raw, 0, bytes, i * bytes);
    const t = now[0];
    if (t < after) continue;
    for (let q = 0; q < size; q++) {
      fluid.psi.re[q] = now[2 + 2 * q];
      fluid.psi.im[q] = now[3 + 2 * q];
      fluid.control[q] = now[2 + 2 * size + q];
      fluid.V[q] = walls[q] + fluid.control[q];
    }
    for (const b of beams(t)) {
      const reach = 2.4 * waist;
      const [low, high] = [(v) => Math.max(Math.ceil((v - reach - x[0]) / dx), 0), (v) => Math.min(Math.floor((v + reach - x[0]) / dx), n - 1)];
      for (let u = low(b.x); u <= high(b.x); u++) for (let v = low(b.y); v <= high(b.y); v++) fluid.V[u * n + v] += b.height * Math.exp((-2 * ((x[u] - b.x) ** 2 + (x[v] - b.y) ** 2)) / waist ** 2);
    }
    const vortices = fluid.vortices();
    const { vortical, sound } = fluid.energies();
    looks.push({
      t, vortices: vortices.length, alike: likeness(vortices), vortical: (1e4 * vortical) / box ** 2, sound: (1e4 * sound) / box ** 2,
      budget: budget(fluid, scales.map((l) => (2 * Math.PI) / l)).map((it) => PARTS.map((name) => (1e7 * it[name]) / box ** 2)),
    });
  }
  closeSync(from);
  return looks;
}

const runs = files.map((file, i) => read(file, seed + i));
/** How fast a number grows from look to look, by the straight line of least squares. */
const slope = (looks, f) => {
  const t = mean(looks.map((it) => it.t));
  const v = mean(looks.map(f));
  return looks.reduce((s, it) => s + (it.t - t) * (f(it) - v), 0) / looks.reduce((s, it) => s + (it.t - t) ** 2, 0);
};
// With json=1, one line for each run in place of the table: means over its looks, and the slopes, for wide_boxes.json.
if (options.json) {
  const short = (v) => +v.toPrecision(4);
  runs.forEach((looks, i) => {
    const each = (f) => scales.map((_, k) => short(f(k)));
    console.log(JSON.stringify({
      seed: seed + i, looks: looks.length, from: looks[0].t, to: looks.at(-1).t, scale: each((k) => scales[k]),
      ...Object.fromEntries(PARTS.map((name, j) => [name, each((k) => mean(looks.map((it) => it.budget[k][j])))])),
      growth: each((k) => slope(looks, (it) => it.budget[k][0])),
      ...Object.fromEntries(["vortices", "alike", "vortical", "sound"].map((name) => [name, short(mean(looks.map((it) => it[name])))])),
      "vortices, slope": short(slope(looks, (it) => it.vortices)), "vortical, slope": short(slope(looks, (it) => it.vortical)),
    }));
  });
  process.exit();
}
const line = (name, f, digits = 1) => console.log(name.padEnd(12) + scales.map((_, i) => f(i).toFixed(digits).padStart(8)).join(""));
console.log(`${runs.length} runs, ${runs[0].length} looks from ${runs[0][0].t} to ${runs[0].at(-1).t} ξ/c`);
line("scale", (i) => scales[i], 0);
const part = (j) => (i) => runs.map((looks) => mean(looks.map((it) => it.budget[i][j])));
for (let j = 1; j < PARTS.length; j++) {
  line(PARTS[j], (i) => mean(part(j)(i)));
  if (j < 5 && runs.length > 1) line("  ±", (i) => { const all = part(j)(i), m = mean(all); return Math.sqrt(all.reduce((s, v) => s + (v - m) ** 2, 0) / all.length / (all.length - 1)); });
}
line("growth", (i) => mean(runs.map((looks) => slope(looks, (it) => it.budget[i][0]))));
line("held", (i) => mean(part(0)(i)), 0);
for (const name of ["vortices", "alike", "vortical", "sound"]) console.log(name.padEnd(12), runs.map((looks) => mean(looks.map((it) => it[name])).toFixed(2)).join("  "));
