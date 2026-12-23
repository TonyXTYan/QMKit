// Atoms built up one electron at a time. For each element: how tightly the next electron would be held in every subshell that has room, in
// the field of the nucleus and of the electrons that are there already.
//
// The electrons that are there make a field that agrees with their own cloud (a self-consistent field). They push on the next one with
// their charge, spread evenly around, and exchange is that of an even electron gas of the same density, −(3n/π)^⅓. No number is fitted.
// Relativity is left out, which matters for the heaviest atoms.

import { REGULAR, SHELLS, ground, pour } from "./elements.js?v=a605257e84";

const { PI, abs, cbrt, exp, log, max, min, sqrt } = Math;
export const HARTREE = 27.211386; // electronvolts
export const BOHR = 0.529177; // ångströms

// Radii in Bohr radii, evenly spaced in their logarithm, and u(r) = √r y(ln r), for which Numerov's method holds on such a grid.
const N = 420;
const [FROM, TO] = [-8.5, log(60)];
const H = (TO - FROM) / (N - 1);
const R = Float64Array.from({ length: N }, (_, i) => exp(FROM + i * H));

/** Walks out from the nucleus at energy E. Returns how often the wave changed sign before it is far outside of what it may reach. */
function nodes(V, l, E) {
  const spin = (l + 0.5) ** 2;
  const f = (i) => 1 - (H * H / 12) * (spin + 2 * R[i] * R[i] * (V[i] - E));
  let [a, b, count] = [1e-30, 1e-30 * exp((l + 0.5) * H), 0]; // close to the nucleus u goes as r^(l + 1)
  let [before, here] = [f(0), f(1)];
  for (let i = 1; i < N - 1; i++) {
    const next = f(i + 1);
    if (next < 0.8 && i > 9) break;
    const c = ((12 - 10 * here) * b - before * a) / next;
    if (c * b < 0) count++;
    [a, b, before, here] = [b, c, here, next];
    if (abs(b) > 1e100) [a, b] = [a / 1e100, b / 1e100];
  }
  return count;
}
/** The energy of a subshell in the potential V, in hartrees. `near` is a guess that saves time. */
export function level(V, { n, l }, z, near = 0) {
  const inner = n - l - 1;
  let [low, high] = [(-z * z) / (2 * n * n) - 1, -1e-4];
  if (near < 0) {
    const [a, b] = [1.02 * near, 0.98 * near];
    if (a > low && nodes(V, l, a) <= inner) low = a;
    if (b < high && nodes(V, l, b) > inner) high = b;
  }
  while (high - low > 1e-6 * abs(low) + 1e-7) {
    const middle = (low + high) / 2;
    if (nodes(V, l, middle) > inner) high = middle;
    else low = middle;
  }
  return (low + high) / 2;
}
/** Its wave y at that energy, joined from both ends where it turns back, so that ∫u² dr = 1. */
export function wave(V, { l }, E) {
  const spin = (l + 0.5) ** 2;
  const q = (i) => spin + 2 * R[i] * R[i] * (V[i] - E);
  const f = (i) => 1 - (H * H / 12) * q(i);
  const y = new Float64Array(N);
  let turn = N - 3;
  while (turn > 2 && q(turn) > 0) turn--;
  y[0] = 1e-30;
  y[1] = y[0] * exp((l + 0.5) * H);
  for (let i = 1; i < turn; i++) {
    y[i + 1] = ((12 - 10 * f(i)) * y[i] - f(i - 1) * y[i - 1]) / f(i + 1);
    if (abs(y[i + 1]) > 1e100) for (let j = 0; j <= i + 1; j++) y[j] /= 1e100;
  }
  let [end, fade] = [turn, 0];
  while (end < N - 1 && fade < 40) fade += H * sqrt(max(q(end++), 0));
  const back = new Float64Array(N);
  back[end - 1] = 1e-30;
  for (let i = end - 1; i > turn; i--) back[i - 1] = ((12 - 10 * f(i)) * back[i] - f(i + 1) * back[i + 1]) / f(i - 1);
  const join = y[turn] / back[turn];
  let norm = 0;
  for (let i = 0; i < N; i++) {
    if (i >= turn) y[i] = back[i] * join;
    norm += y[i] * y[i] * R[i] * R[i] * H;
  }
  return y.map((v) => v / sqrt(norm));
}
/** What an electron feels at each radius from the nucleus and from the others, `cloud` of them per Bohr radius. */
export function field(z, cloud, exchange) {
  const V = new Float64Array(N);
  let within = 0;
  for (let i = 0; i < N; i++) {
    const shell = cloud[i] * R[i] * H;
    V[i] = (within + shell / 2 - z) / R[i];
    within += shell;
  }
  let beyond = 0;
  for (let i = N - 1; i >= 0; i--) {
    const ring = cloud[i] * H;
    V[i] += beyond + ring / 2;
    beyond += ring;
    if (exchange) V[i] -= cbrt((3 * cloud[i]) / (4 * PI * R[i] * R[i]) / PI);
  }
  return V;
}
/** The field that these electrons make around a nucleus `z`, and that they are at rest in. `cloud` and `known` are where to start from. */
export function settleField(z, config, { exchange = true, cloud = new Float64Array(N), known = {} } = {}) {
  const held = Object.entries(config).map(([key, count]) => [SHELLS[key], count]);
  const all = held.reduce((s, [, count]) => s + count, 0);
  cloud = cloud.slice();
  const energies = { ...known };
  // Without exchange an electron would push on itself, so each feels only the others.
  const own = exchange || !all ? 1 : (all - 1) / all;
  for (let round = 0; round < 90 && all; round++) {
    const V = field(z, own === 1 ? cloud : cloud.map((v) => own * v), exchange);
    const now = new Float64Array(N);
    for (const [shell, count] of held) {
      const E = (energies[shell.key] = level(V, shell, z, energies[shell.key]));
      wave(V, shell, E).forEach((y, i) => (now[i] += count * y * y * R[i]));
    }
    let off = 0;
    for (let i = 0; i < N; i++) {
      off += abs(now[i] - cloud[i]) * R[i] * H;
      cloud[i] += 0.45 * (now[i] - cloud[i]);
    }
    if (off < 2e-4 * all) break;
  }
  return { V: field(z, cloud, exchange), cloud, energies };
}

/** How many points a cloud or a wave is given on for drawing, and how far out they go, in Bohr radii. They are evenly spaced in √r. */
export const POINTS = 72;
export const REACH = 9;
export const radius = (i) => REACH * (i / (POINTS - 1)) ** 2;
const sample = (of) => Float64Array.from({ length: POINTS }, (_, i) => {
  const at = min(max((log(max(radius(i), 1e-9)) - FROM) / H, 0), N - 1.001);
  const k = Math.floor(at);
  return of(k) * (1 - at + k) + of(k + 1) * (at - k);
});

/** What the electrons can be. `last` is the last element there is a place for in the table. */
export const RULES = {
  /** As they are: they push on each other, and no two share a state. */
  real: { last: 118, config: ground },
  /** They do not push on each other, so every atom has the levels of hydrogen, and a shell is one height. Four rows. Within a shell any
   *  order is as good as another, and `config` gives one of them. */
  alone: { last: 60, config: (z) => pour(z, [...REGULAR].sort((a, b) => a.n - b.n || a.l - b.l)) },
  /** Any number may share a state. */
  shared: { last: 118, config: (z) => (z ? { "1s": z } : {}) },
};
/** How many electrons a subshell takes. */
export const roomOf = (rule, { room }) => (rule === "shared" ? Infinity : room);

const made = { real: [], alone: [], shared: [] };
/**
 * Element `z` on the way: the atom before it with one more charge in the nucleus, and one electron still to come.
 *   levels   the subshells with electrons, and in each of s, p, d and f the lowest with room: { key, count, energy } in electronvolts
 *   lowest   the ones with room where the next electron is held most tightly
 *   right    the ones that gain an electron by the time that the new atom is in its ground state
 * Without repulsion the electrons that are there may be given as `config`, since they can be in the levels of a shell in any order.
 */
export function step(rule, z, config) {
  if (rule === "alone") return alone(z, config);
  const list = made[rule];
  for (let k = list.length + 1; k <= z; k++) list.push(make(rule, k, list[k - 2]));
  return list[z - 1];
}
function alone(z, config = RULES.alone.config(z - 1)) {
  const it = sort("alone", z, config, ({ n }) => (-z * z) / (2 * n * n));
  return { ...it, V: R.map((r) => -z / r), config, right: it.lowest };
}
function make(rule, z, before) {
  const { config: of } = RULES[rule];
  const [config, next] = [of(z - 1), of(z)];
  const { V, cloud, energies } = settleField(z, config, { exchange: rule === "real", cloud: before?.cloud, known: before?.energies });
  const right = Object.keys(next).filter((key) => next[key] > (config[key] ?? 0));
  return { ...sort(rule, z, config, (it) => (config[it.key] ? energies[it.key] : level(V, it, z))), V, cloud, energies, config, right };
}
/** The levels to show, from the lowest up. `energy` is in hartrees. */
function sort(rule, z, config, energy) {
  const free = (it) => (config[it.key] ?? 0) < roomOf(rule, it);
  const shown = REGULAR.filter((it) => config[it.key] || (free(it) && !REGULAR.some((o) => o.l === it.l && o.n < it.n && free(o))));
  const levels = shown.map((it) => ({ key: it.key, count: config[it.key] ?? 0, energy: HARTREE * energy(it) })).sort((a, b) => a.energy - b.energy);
  const open = levels.filter(({ key }) => free(SHELLS[key]));
  const best = open[0].energy;
  return { z, levels, lowest: open.filter((it) => it.energy < best + 1e-9 * abs(best)).map(({ key }) => key) };
}
const seen = new Map();
/** For drawing: electrons per unit of √r in the whole atom, and the wave u/r of the electron that came last, into `key`, scaled to at most 1. */
export function pictures(rule, z, key, before) {
  const name = `${rule} ${z} ${key} ${rule === "alone" ? JSON.stringify(before) : ""}`;
  if (!seen.has(name)) {
    if (seen.size > 500) seen.clear();
    const { V, cloud, config } = step(rule, z, before);
    const waveOf = (it) => wave(V, it, level(V, it, z));
    const y = waveOf(SHELLS[key]);
    const all = Float64Array.from(cloud ?? new Float64Array(N));
    if (!cloud) for (const [k, count] of Object.entries(config)) waveOf(SHELLS[k]).forEach((v, i) => (all[i] += count * v * v * R[i]));
    y.forEach((v, i) => (all[i] += v * v * R[i]));
    const amplitude = sample((i) => y[i] / sqrt(R[i]));
    const most = amplitude.reduce((m, v) => max(m, abs(v)), 0);
    seen.set(name, { cloud: sample((i) => 2 * sqrt(R[i]) * all[i]), wave: amplitude.map((v) => v / most) });
  }
  return seen.get(name);
}
/** The radius inside which half of the last electron's cloud lies, in Bohr radii. */
export function size(rule, z, key = step(rule, z).right.at(-1)) {
  const { V } = step(rule, z);
  const shell = SHELLS[key];
  let sum = 0;
  return R[wave(V, shell, level(V, shell, z)).findIndex((y, i) => (sum += y * y * R[i] * R[i] * H) > 0.5)];
}
/** True where the sums here put the last electron in the subshell that the measured ground state has it in. */
export const agrees = (z) => step("real", z).right.includes(step("real", z).lowest[0]);
