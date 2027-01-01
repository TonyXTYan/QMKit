// The Hofstadter butterfly, and what its gaps mean: a particle on a square lattice in a magnetic field, whose edge carries a wave one way only. Sites can be cut out by
// hand while it runs. J = a = ħ = 1. The gauge is A = (+By, 0, 0), so a hop to the right at height y carries exp(+2πi α y): the bands, the gaps and the strip are in
// parts/harper.js, in the same gauge, and docs/hofstadter.md derives them.

import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, percent, polyline, signed } from "./kit/draw.js";
import { axes } from "./kit/axes.js";
import { gentle, touching } from "./kit/gentle.js";
import { canvas } from "./kit/pictures.js";
import { butterfly, edges, fraction } from "./parts/harper.js";
import { HOPPING } from "./parts/units.js";

const { PI, abs, atan2, cos, exp, floor, hypot, max, min, round, sin, sqrt } = Math;

export const NX = 32;
export const NY = 24;
export const SITES = NX * NY;
const NEAR = 3; // sites from an edge that still count as on it

// --- the wave ---------------------------------------------------------------------------------------------------------------------------
/** Which sites there are, 1 or 0, from the bottom row up. */
export function latticeOf(preset) {
  const mask = new Uint8Array(SITES).fill(1);
  const cut = (x0, x1, y0) => {
    for (let y = y0; y < NY; y++) for (let x = x0; x < x1; x++) mask[y * NX + x] = 0;
  };
  if (preset === "notch") cut(14, 18, NY - 4);
  if (preset === "corner") {
    cut(15, 18, NY - 3);
    cut(NX - 6, NX, NY - 6);
  }
  return mask;
}

/** 1 for each site that has a missing one, or the end of the lattice, at most `NEAR` sites away, also diagonally. */
export function edgeOf(mask) {
  const out = new Uint8Array(SITES);
  for (let y = 0; y < NY; y++) {
    for (let x = 0; x < NX; x++) {
      if (!mask[y * NX + x]) continue;
      search: for (let v = y - NEAR; v <= y + NEAR; v++) {
        for (let u = x - NEAR; u <= x + NEAR; u++) {
          if (u >= 0 && u < NX && v >= 0 && v < NY && mask[v * NX + u]) continue;
          out[y * NX + x] = 1;
          break search;
        }
      }
    }
  }
  return out;
}

/** Hψ times `scale`, into `out`: hops of strength −1 between neighbours that are both there. Waves are { re, im }. */
export function hop({ re, im }, out, mask, alpha, scale = 1) {
  for (let y = 0; y < NY; y++) {
    const [c, s] = [cos(2 * PI * alpha * y), sin(2 * PI * alpha * y)];
    for (let x = 0; x < NX; x++) {
      const i = y * NX + x;
      let [a, b] = [0, 0];
      if (mask[i]) {
        if (x + 1 < NX && mask[i + 1]) { // from the right, so against the phase
          a += c * re[i + 1] + s * im[i + 1];
          b += c * im[i + 1] - s * re[i + 1];
        }
        if (x > 0 && mask[i - 1]) {
          a += c * re[i - 1] - s * im[i - 1];
          b += c * im[i - 1] + s * re[i - 1];
        }
        if (y + 1 < NY && mask[i + NX]) {
          a += re[i + NX];
          b += im[i + NX];
        }
        if (y > 0 && mask[i - NX]) {
          a += re[i - NX];
          b += im[i - NX];
        }
      }
      out.re[i] = -scale * a;
      out.im[i] = -scale * b;
    }
  }
}

const wave = () => ({ re: new Float64Array(SITES), im: new Float64Array(SITES) });
export const DT = 0.15; // ħ/J, a step in time
const REACH = 4.05; // no energy lies outside ±4
const ORDER = 12;
/** J_k(REACH·DT) for k = 0 … ORDER, by their power series. The next one is 10⁻¹⁷. */
export const BESSEL = Array.from({ length: ORDER + 1 }, (_, k) => {
  const half = (REACH * DT) / 2;
  let term = 1;
  for (let j = 1; j <= k; j++) term *= half / j;
  let sum = 0;
  for (let m = 0; m < 20; m++, term *= -(half * half) / (m * (m + k))) sum += term;
  return sum;
});
/** ψ after a step of DT, or before one with `way` −1: e^{−iHt} as a sum of Chebyshev polynomials of H/REACH, Σ (2 − δ_k0) (−i)^k J_k T_k. */
export function step(psi, mask, alpha, way = 1) {
  let [last, now, next] = [{ re: psi.re.slice(), im: psi.im.slice() }, wave(), wave()];
  hop(last, now, mask, alpha, 1 / REACH);
  for (let i = 0; i < SITES; i++) {
    psi.re[i] = BESSEL[0] * last.re[i];
    psi.im[i] = BESSEL[0] * last.im[i];
  }
  for (let k = 1; k <= ORDER; k++) {
    const [a, b] = [[1, 0], [0, -way], [-1, 0], [0, way]][k % 4].map((v) => 2 * BESSEL[k] * v); // (−i)^k
    for (let i = 0; i < SITES; i++) {
      psi.re[i] += a * now.re[i] - b * now.im[i];
      psi.im[i] += a * now.im[i] + b * now.re[i];
    }
    hop(now, next, mask, alpha, 2 / REACH);
    for (let i = 0; i < SITES; i++) {
      next.re[i] -= last.re[i];
      next.im[i] -= last.im[i];
    }
    [last, now, next] = [now, next, last];
  }
}

/** The probability that crosses each site to the right and up in one ħ/J: the mean of the bond before it and the bond behind it. */
export function currents({ re, im }, mask, alpha) {
  const [jx, jy] = [new Float64Array(SITES), new Float64Array(SITES)];
  const bond = (i, j, c, s, out) => { // from i to j, whose hop carries c + i s: 2 Im(ψ_j* (c + i s) ψ_i) times −1 for the sign of the hop
    const flow = 2 * (re[i] * (c * im[j] - s * re[j]) - im[i] * (c * re[j] + s * im[j]));
    out[i] += flow / 2;
    out[j] += flow / 2;
  };
  for (let y = 0; y < NY; y++) {
    const [c, s] = [cos(2 * PI * alpha * y), sin(2 * PI * alpha * y)];
    for (let x = 0; x < NX; x++) {
      const i = y * NX + x;
      if (!mask[i]) continue;
      if (x + 1 < NX && mask[i + 1]) bond(i, i + 1, c, s, jx);
      if (y + 1 < NY && mask[i + NX]) bond(i, i + NX, 1, 0, jy);
    }
  }
  return { jx, jy };
}

// --- how it starts ----------------------------------------------------------------------------------------------------------------------
/** From where to where a wave of a few sites can be made of states in the large gap that keep to one edge of 24 rows. */
export const SHOWN = [0.04, 0.48];
/** How a wave starts at a flux p/q in one of the two large gaps: `chern`, its Chern number, or 0 where no wave of one gap is made, and which `way` it goes along the top. */
export function launch([p, q], gap = "lower") {
  const alpha = p / q;
  const upper = gap === "upper";
  if (abs(alpha) < SHOWN[0] - 1e-9 || abs(alpha) > SHOWN[1] + 1e-9) return { chern: 0, way: alpha < 0 ? -1 : 1, kx: 0, E: null, speed: 0, states: [] };
  const { gap: [low, high], edge } = edges(p, q, NY);
  const middle = edge.reduce((a, b) => (abs(b.E - (low + high) / 2) < abs(a.E - (low + high) / 2) ? b : a));
  const turn = upper ? -1 : 1;
  const chern = turn * (alpha < 0 ? -1 : 1);
  return { chern, way: chern, kx: middle.kx, E: turn * middle.E, speed: turn * middle.speed, states: edge, upper };
}

/**
 * The wave at the start, `width` sites wide along x. On the edge it is a sum of the strip's edge states whose energies lie in the gap, and nothing else. In the upper gap every
 * other site has the opposite sign, which turns E into −E and the way it goes. In the bulk it is a round Gaussian that moves to the right with momentum 1 whatever the
 * gauge, so that the field turns it round a circle of radius 1/(2π|α|), put in the middle of the lattice.
 */
export function start({ packet, lattice, width }, [p, q], from) {
  const alpha = p / q;
  const psi = wave();
  if (packet === "bulk") {
    const x0 = alpha ? (NX - 1) / 2 : 8;
    const y0 = (NY - 1) / 2 - (alpha ? (alpha < 0 ? -1 : 1) * min(6, 1 / (2 * PI * abs(alpha))) : 0);
    for (let y = 0, i = 0; y < NY; y++) {
      for (let x = 0; x < NX; x++, i++) {
        const [u, v] = [x - x0, y - y0];
        const size = exp(-(u * u + v * v) / (2 * width * width));
        const phase = u + 2 * PI * alpha * (y0 * u + (u * v) / 2);
        psi.re[i] = size * cos(phase);
        psi.im[i] = size * sin(phase);
      }
    }
    return psi;
  }
  const x0 = from.way > 0 ? 8 : lattice === "corner" ? 21.5 : 23;
  if (!from.chern) { // a wave along the top row, as fast as it can be: its momentum there is a quarter of a turn from site to site
    for (let y = 0, i = 0; y < NY; y++) {
      for (let x = 0; x < NX; x++, i++) {
        const size = exp(-(((x - x0) / width) ** 2) / 2 - (((NY - 1 - y) / 1.2) ** 2) / 2);
        const phase = ((from.way * PI) / 2 + 2 * PI * alpha * (NY - 1)) * (x - x0);
        psi.re[i] = size * cos(phase);
        psi.im[i] = size * sin(phase);
      }
    }
    return psi;
  }
  for (const { kx, wave: across } of from.states) {
    const off = ((kx - from.kx + 3 * PI) % (2 * PI)) - PI;
    const size = exp(-((off * width) ** 2) / 2);
    if (size < 1e-9) continue;
    for (let x = 0; x < NX; x++) {
      const phase = off * (x - x0) + from.kx * (x - x0);
      const [a, b] = [size * cos(phase), size * sin(phase)];
      for (let y = 0; y < NY; y++) {
        const other = from.upper && (x + y) % 2 ? -1 : 1;
        psi.re[y * NX + x] += other * a * across[y];
        psi.im[y * NX + x] += other * b * across[y];
      }
    }
  }
  return psi;
}

const TRAIL = 200; // steps that the path of the middle is remembered for
export class Hofstadter {
  t = 0;
  #edge = null;
  constructor(params) {
    this.set(params);
  }
  set(params, changed = null) {
    this.params = params;
    if (!changed || changed.includes("lattice")) this.mend(false);
    this.flux = fraction(params.flux);
    this.alpha = this.flux[0] / this.flux[1];
    this.from = launch(this.flux, params.gap);
    this.restart();
    return true;
  }
  /** Back to the start. What was cut out by hand stays cut out. */
  restart() {
    this.t = this.steps = 0;
    this.psi = start(this.params, this.flux, this.from);
    this.#project();
    this.trail = [];
    this.#note();
  }
  /** Takes the wave off the sites that are gone, and makes what is left 1 again. */
  #project() {
    const { psi: { re, im }, mask } = this;
    const all = re.reduce((s, v, i) => s + (mask[i] ? v * v + im[i] ** 2 : 0), 0);
    const by = all > 0 ? 1 / sqrt(all) : 0;
    for (let i = 0; i < SITES; i++) {
      re[i] *= mask[i] * by;
      im[i] *= mask[i] * by;
    }
  }
  #note() {
    const { re, im } = this.psi;
    let [x, y] = [0, 0];
    for (let i = 0; i < SITES; i++) {
      const w = re[i] ** 2 + im[i] ** 2;
      x += w * (i % NX);
      y += w * floor(i / NX);
    }
    this.trail.push([x, y]);
    if (this.trail.length > TRAIL) this.trail.shift();
  }
  advance(by) {
    this.seek(this.t + by);
  }
  seek(t) {
    if (t < this.steps * DT - 1e-9) this.restart();
    while ((this.steps + 1) * DT <= t + 1e-9) {
      step(this.psi, this.mask, this.alpha);
      this.steps++;
      this.#note();
    }
    this.t = t;
  }
  /** Cuts out the sites on the line from one to another, or puts them back. A cut that would leave less than a thousandth of the wave is not made. */
  carve(there, x0, y0, x1 = x0, y1 = y0) {
    const { mask, psi: { re, im } } = this;
    const n = max(1, round(2 * hypot(x1 - x0, y1 - y0)));
    for (let k = 0; k <= n; k++) {
      const [x, y] = [round(x0 + ((x1 - x0) * k) / n), round(y0 + ((y1 - y0) * k) / n)];
      const i = y * NX + x;
      if (x < 0 || x >= NX || y < 0 || y >= NY || mask[i] === (there ? 1 : 0)) continue;
      if (!there && re[i] ** 2 + im[i] ** 2 > 0.999) continue;
      mask[i] = there ? 1 : 0;
      this.byHand = true;
      this.#edge = null;
      if (!there) this.#project();
    }
  }
  /** The lattice as it was picked, without what was cut out by hand. */
  mend(anew = true) {
    this.mask = latticeOf(this.params.lattice);
    this.byHand = false;
    this.#edge = null;
    if (anew) this.restart();
  }
  frame() {
    const { psi, mask, alpha, from, t, trail, byHand } = this;
    const near = (this.#edge ??= edgeOf(mask));
    let [norm, edge, past, there] = [0, 0, 0, 0];
    for (let i = 0; i < SITES; i++) {
      const w = psi.re[i] ** 2 + psi.im[i] ** 2;
      norm += w;
      if (near[i]) edge += w;
      if (from.way > 0 ? i % NX > 17 : i % NX < 14) past += w;
      there += mask[i];
    }
    const moved = wave();
    hop(psi, moved, mask, alpha);
    const energy = psi.re.reduce((s, v, i) => s + v * moved.re[i] + psi.im[i] * moved.im[i], 0);
    const { chern, way, kx, E, speed } = from;
    return {
      t, alpha, flux: this.flux, re: psi.re.slice(), im: psi.im.slice(), mask: mask.slice(), ...currents(psi, mask, alpha), trail: trail.slice(),
      norm, energy, edge, past, chern, way, kx, E, speed, cut: SITES - there, byHand,
    };
  }
}

// --- pictures ---------------------------------------------------------------------------------------------------------------------------
/** The lattice and the butterfly side by side, or one above the other: [x, y, w, h] of each. */
function layout({ w, h, room = 0, head = 0 }) {
  const [top, free] = [head ? head + 4 : 4, h - (head ? head + 4 : 4) - (room ? room + 4 : 4)];
  if (w > 1.15 * free) {
    const left = min(0.6 * w, ((free - TITLE) * NX) / NY + 16);
    const tall = ((left - 16) * NY) / NX + TITLE;
    return { lattice: [8, top + (free - tall) / 2, left - 16, tall], fly: [left, top, w - left - 8, free] };
  }
  const upper = min(0.56 * free, ((w - 16) * NY) / NX + TITLE);
  return { lattice: [8, top, w - 16, upper], fly: [8, top + upper + 4, w - 16, free - upper - 4] };
}
const TITLE = 18;
/** Where the sites are in the lattice's part: the side of one, and the box they fill. */
function sites([x, y, w, h]) {
  const side = min(w / NX, (h - TITLE) / NY);
  return { side, x: x + (w - side * NX) / 2, y: y + TITLE, w: side * NX, h: side * NY };
}
function siteAt(box, { x, y }) {
  const at = sites(box);
  const [i, j] = [floor((x - at.x) / at.side), NY - 1 - floor((y - at.y) / at.side)];
  return i >= 0 && i < NX && j >= 0 && j < NY ? [i, j] : null;
}
const HIGH = 4.2;
/** Where the butterfly is in its part: inside the axes. */
function wings([x, y, w, h]) {
  const [left, below] = [w < 230 ? 26 : 38, h < 170 ? 18 : 32];
  return { x: x + left, y: y + TITLE, w: max(20, w - left - 6), h: max(20, h - TITLE - below) };
}

const BRIGHT = 24; // 1 − e^−BRIGHT·|ψ|²: a wave of 12 sites or so is bright, and a hundredth of it spread over the lattice is not
function drawLattice(c, { frame, params, theme, keep, hands }, box) {
  const at = sites(box);
  const { side } = at;
  const { re, im, mask, jx, jy, trail } = frame;
  const phase = params.view === "phase";
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText({ phase: "The wave: hue is its phase", current: "The wave, and which way it flows", density: "The wave: its density" }[params.view], at.x, box[1] + 12);
  const seam = side > 6 ? 0.5 : 0;
  for (let i = 0; i < SITES; i++) {
    const [x, y] = [at.x + (i % NX) * side, at.y + (NY - 1 - floor(i / NX)) * side];
    if (!mask[i]) continue;
    const glow = 1 - exp(-BRIGHT * (theme.light ? 1.6 : 1) * (re[i] ** 2 + im[i] ** 2));
    if (glow > 0.004) {
      const tone = phase ? phaseColour(re[i], im[i]) : null;
      c.fillStyle = phase ? css(tone.map((v, k) => theme.ground[k] * (1 - glow) + v * theme.look.strength * glow)) : theme.veil(glow);
      c.fillRect(x + seam, y + seam, side - 2 * seam, side - 2 * seam);
    }
    if (glow < 0.25) {
      c.fillStyle = theme.line;
      const dot = max(1, side * 0.13);
      c.fillRect(x + (side - dot) / 2, y + (side - dot) / 2, dot, dot);
    }
  }
  outline(c, at, mask, theme.bar);
  if (hands && keep.keys) {
    const [i, j] = keep.keys;
    c.strokeStyle = theme.strong;
    c.lineWidth = 2;
    c.strokeRect(at.x + i * side - 1, at.y + (NY - 1 - j) * side - 1, side + 2, side + 2);
  }
  if (params.view === "current") {
    for (let i = 0; i < SITES; i++) {
      const flow = hypot(jx[i], jy[i]);
      if (flow < 0.004) continue;
      const long = side * min(0.95, 0.35 + 9 * flow);
      const [u, v] = [(jx[i] / flow) * long, (-jy[i] / flow) * long];
      const [x, y] = [at.x + (i % NX + 0.5) * side, at.y + (NY - 0.5 - floor(i / NX)) * side];
      const turn = atan2(v, u);
      const [tip, barb] = [[x + u / 2, y + v / 2], 0.38 * long];
      const colour = 1 - exp(-BRIGHT * (re[i] ** 2 + im[i] ** 2)) > 0.45 ? theme.paper : theme.strong;
      polyline(c, [[x - u / 2, y - v / 2], tip], colour, 1.2);
      polyline(c, [-1, 0, 1].map((k) => (k ? [tip[0] - barb * cos(turn + 0.55 * k), tip[1] - barb * sin(turn + 0.55 * k)] : tip)), colour, 1.2);
    }
  }
  if (params.packet === "bulk") {
    const put = ([x, y]) => [at.x + (x + 0.5) * side, at.y + (NY - 0.5 - y) * side];
    if (trail.length > 1) polyline(c, trail.map(put), theme.strong, 1.4);
    disc(c, ...put(trail.at(-1)), 3.2, theme.strong, theme.paper, 1.2);
  }
}
/** A line round the lattice and round whatever is cut out of it. */
function outline(c, at, mask, colour) {
  const is = (x, y) => (x >= 0 && x < NX && y >= 0 && y < NY ? mask[y * NX + x] : 0);
  c.beginPath();
  const stroke = (across, k, from, to) => { // along x at height k, or along y at place k
    const p = (u) => (across ? [at.x + u * at.side, at.y + (NY - k) * at.side] : [at.x + k * at.side, at.y + (NY - u) * at.side]);
    c.moveTo(...p(from));
    c.lineTo(...p(to));
  };
  for (const across of [true, false]) {
    const [lines, long] = across ? [NY, NX] : [NX, NY];
    for (let k = 0; k <= lines; k++) {
      let from = -1;
      for (let u = 0; u <= long; u++) {
        const wall = u < long && (across ? is(u, k) !== is(u, k - 1) : is(k, u) !== is(k - 1, u));
        if (wall && from < 0) from = u;
        if (!wall && from >= 0) {
          stroke(across, k, from, u);
          from = -1;
        }
      }
    }
  }
  c.setLineDash([]);
  c.strokeStyle = colour;
  c.lineWidth = 1.2;
  c.lineCap = "square";
  c.stroke();
  c.lineCap = "butt";
}

/** The colour of a gap: one hue for each sign of its Chern number, stronger for a small one. No phases: the picture and the notes say so. */
const hueOf = (theme, chern) => theme.apart[chern > 0 ? 0 : 1];
const PLACED = [[1, 0.345, -1.14], [2, 0.154, -1.13], [2, 0.282, 0.38]]; // Chern numbers written into the wings: at which flux and energy there is most room
function drawButterfly(c, { frame, theme }, box) {
  const at = wings(box);
  const { outline: rim, gaps } = butterfly();
  const [xOf, yOf] = [(a) => at.x + (a + 0.5) * at.w, (E) => at.y + (0.5 - E / (2 * HIGH)) * at.h];
  c.font = `12px ${SANS}`;
  c.textAlign = "left";
  c.fillStyle = theme.soft;
  c.fillText(box[2] < 250 ? "Energies at each flux" : "Allowed energies at each flux, gaps in colour", at.x, box[1] + 12);
  const area = (list, a, E) => {
    c.beginPath();
    list.forEach(([f, , high], i) => c[i ? "lineTo" : "moveTo"](xOf(a * f), yOf(E * high)));
    for (let i = list.length - 1; i >= 0; i--) c.lineTo(xOf(a * list[i][0]), yOf(E * list[i][1]));
    c.closePath();
    c.fill();
  };
  c.fillStyle = theme.ink;
  for (const a of [-1, 1]) area(rim, a, 1);
  for (const { chern, edge } of gaps) {
    for (const [a, E] of [[1, 1], [-1, 1], [1, -1], [-1, -1]]) {
      c.fillStyle = theme.paper;
      area(edge, a, E);
      c.fillStyle = hueOf(theme, a * E);
      c.globalAlpha = 0.9 / (1 + 0.42 * (chern - 1));
      area(edge, a, E);
      c.globalAlpha = 1;
    }
  }
  axes(c, theme, [at.x, at.y, at.w, at.h], {
    bottom: { at: xOf, ticks: [[-0.5, "−1/2"], [-0.25, "−1/4"], [0, "0"], [0.25, "1/4"], [0.5, "1/2"]], name: box[3] < 170 ? "" : at.w < 240 ? "Flux, in quanta" : "Flux through a square, in flux quanta" },
    left: { at: yOf, ticks: [[-4, "−4"], [-2, "−2"], [0, "0"], [2, "2"], [4, "4"]], name: box[2] < 230 ? "" : "Energy / J" },
  });
  c.textAlign = "center";
  for (const [chern, f, e] of PLACED) {
    if (chern > 1 && min(at.w, at.h) < 280) continue;
    c.font = `600 12px ${SANS}`;
    c.fillStyle = chern === 1 ? theme.paper : theme.strong;
    for (const [a, E] of [[1, 1], [-1, 1], [1, -1], [-1, -1]]) c.fillText(signed(a * E * chern, 0, "+"), xOf(a * f), yOf(E * e) + 4);
  }
  c.font = `12px ${SANS}`;
  c.textAlign = "left";
  const x = xOf(frame.alpha);
  polyline(c, [[x, at.y], [x, at.y + at.h]], theme.paper, 3.4);
  polyline(c, [[x, at.y], [x, at.y + at.h]], theme.strong, 1.2);
  disc(c, x, yOf(frame.energy), 5, theme.strong, theme.paper, 2);
}

/** The energies of a strip as wide as the lattice against kx, with what runs along its top edge in the two large gaps. */
function chart(c, { frame, params, theme, w, h }) {
  const [p, q] = frame.flux;
  const { levels, edge, gap } = edges(p, q, NY);
  const low = h < 190; // beside the lab there is little height, so the names go into the title
  const at = { x: low ? 24 : 40, y: 20, w: w - (low ? 30 : 48), h: h - (low ? 38 : 54) };
  const [xOf, yOf] = [(k) => at.x + (0.5 + k / (2 * PI)) * at.w, (E) => at.y + (0.5 - E / (2 * HIGH)) * at.h];
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.fillText(low ? "A strip: energy against momentum along it" : "A strip of the lattice, 24 rows high", at.x, 13);
  if (gap) {
    for (const E of [1, -1]) {
      const chern = (frame.alpha < 0 ? -1 : 1) * E;
      c.globalAlpha = 0.28;
      c.fillStyle = hueOf(theme, chern);
      c.fillRect(at.x, min(yOf(E * gap[0]), yOf(E * gap[1])), at.w, abs(yOf(gap[0]) - yOf(gap[1])));
      c.globalAlpha = 1;
    }
  }
  axes(c, theme, [at.x, at.y, at.w, at.h], {
    bottom: { at: xOf, ticks: [[-PI, "−π"], [0, "0"], [PI, "π"]], name: low ? "" : "Momentum along the strip, kₓ" },
    left: { at: yOf, ticks: [[-4, "−4"], [-2, "−2"], [0, "0"], [2, "2"], [4, "4"]], name: low ? "" : "Energy / J" },
  });
  for (let n = 0; n < NY; n++) polyline(c, levels.map(({ kx, states }) => [xOf(kx), yOf(states[n].E)]), theme.bar, 1);
  const around = (k) => ((k + 5 * PI) % (2 * PI)) - PI;
  const held = edge.filter(({ wave: across }) => across.slice(-6).reduce((s, v) => s + v * v, 0) > 0.6); // the rest are about to join a band
  for (const E of [1, -1]) {
    const line = held.map((it) => [around(it.kx + (E < 0 ? PI : 0)), E * it.E]).sort((a, b) => a[0] - b[0]);
    const pieces = [];
    for (const [k, v] of line) {
      const last = pieces.at(-1);
      if (last && k - last.at(-1)[0] < 0.1) last.push([k, v]);
      else pieces.push([[k, v]]);
    }
    for (const piece of pieces) polyline(c, piece.map(([k, v]) => [xOf(k), yOf(v)]), theme.strong, 2.6);
  }
  if (params.packet === "edge" && frame.chern) disc(c, xOf(around(frame.kx + (params.gap === "upper" ? PI : 0))), yOf(frame.E), 5, theme.strong, theme.paper, 2);
}

function draw(c, state) {
  const { lattice, fly } = layout(state);
  drawLattice(c, state, lattice);
  drawButterfly(c, state, fly);
}

/** The settings that a press on the butterfly picks: the flux, in the slider's steps, and the gap on that side of E = 0. */
function pickAt(box, { x, y }) {
  const at = wings(box);
  const flux = min(0.5, max(-0.5, round(100 * ((x - at.x) / at.w - 0.5)) / 100));
  return { flux: flux || 0, gap: y < at.y + at.h / 2 ? "upper" : "lower" };
}
const inside = ({ x, y, w, h }, p) => p.x >= x - 4 && p.x <= x + w + 4 && p.y >= y && p.y <= y + h;
/** Where the flux and the energy in use are on the butterfly. */
const dotOf = (state) => {
  const at = wings(layout(state).fly);
  return { x: at.x + (state.frame.alpha + 0.5) * at.w, y: at.y + (0.5 - state.frame.energy / (2 * HIGH)) * at.h };
};
const done = (_, { keep }) => {
  const had = Boolean(keep.cutting || keep.sweeping);
  keep.cutting = null;
  keep.sweeping = false;
  return had;
};
const hand = gentle({
  down(p, state, view) {
    const { lattice, fly } = layout(state);
    const site = siteAt(lattice, p);
    if (site) {
      const there = !state.frame.mask[site[1] * NX + site[0]];
      state.keep.cutting = { there, last: site };
      view.act("carve", there, ...site);
      return true;
    }
    if (!inside(wings(fly), p)) return false;
    state.keep.sweeping = true;
    view.set(pickAt(fly, p));
    return true;
  },
  move(p, state, view) {
    const { lattice, fly } = layout(state);
    const { cutting, sweeping } = state.keep;
    if (sweeping) {
      view.set({ flux: pickAt(fly, p).flux });
      return true;
    }
    const site = cutting && siteAt(lattice, p);
    if (site && (site[0] !== cutting.last[0] || site[1] !== cutting.last[1])) {
      view.act("carve", cutting.there, ...cutting.last, ...site);
      cutting.last = site;
    }
    return Boolean(cutting);
  },
  up: done,
  cancel: done,
  leave: (_, { keep }) => {
    const had = Boolean(keep.keys);
    keep.keys = null;
    return had;
  },
  keys: { " ": "Cut out the chosen site, or put it back" },
  /** The arrow keys go from site to site, from the notch on. Enter or the space bar cuts one out or puts it back. */
  key(key, { frame, keep }, view) {
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[key];
    if (!step && key !== "Enter" && key !== " ") return false;
    const at = keep.keys ?? keep.last ?? [NX / 2, NY - 1];
    if (step && keep.keys) keep.last = keep.keys = [min(max(at[0] + step[0], 0), NX - 1), min(max(at[1] + step[1], 0), NY - 1)];
    else keep.last = keep.keys = at; // the first press only shows where it is
    if (!step) view.act("carve", !frame.mask[at[1] * NX + at[0]], ...at);
    return true;
  },
}, {
  takes: (p, state) => Boolean(siteAt(layout(state).lattice, p)) || inside(wings(layout(state).fly), p),
  near: (p, state) => touching(p, dotOf(state)),
});

const fluxWords = (v) => {
  const [p, q] = fraction(v);
  const sign = p < 0 ? "−" : p > 0 ? "+" : "";
  return p === 0 ? "0" : q <= 6 ? `${sign}${abs(p)}/${q}` : signed(p / q, 2, "+");
};
const sideways = (way) => (way > 0 ? "to the right" : "to the left");

export default define({
  name: "hofstadter",
  title: "Hofstadter butterfly",
  tab: "Hofstadter",
  line: "In a gap of the butterfly a wave runs along the edge, one way only.",
  thumb: { from: 0, to: 24, seconds: 6, width: 520 },
  still: 12,
  shape: "tall", // two pictures, one above the other on a phone
  backends: ["js"], // none of its work is the library's
  params: {
    flux: range("Flux through a square", [-0.5, 0.5, 0.01], 0.25, { text: fluxWords }),
    packet: choice("The wave starts", [["edge", "On the edge"], ["bulk", "In the bulk"]], "edge"),
    gap: choice("With energies in", [["lower", "The lower large gap"], ["upper", "The upper one"]], "lower", {
      off: ({ packet, flux }) => packet === "bulk" || abs(flux) < SHOWN[0] || abs(flux) > SHOWN[1],
    }),
    lattice: choice("Lattice", [["notch", "With a notch"], ["corner", "Notch and corner cut"], ["clean", "Whole"]], "notch"),
    view: choice("Picture", [["phase", "Phase"], ["current", "Current"], ["density", "Density"]], "phase", { look: true }),
    width: range("Width of the wave", [1.5, 4, 0.1], 2.5, {
      as: ["width", Math.SQRT1_2], advanced: true, text: (v) => `${v.toFixed(2)} sites`, note: "How wide it is at the start. A narrow wave needs a wider range of momenta. On the edge only those are used whose energies lie in the gap.",
    }),
  },
  presets: {
    "Round the notch": { flux: 0.25, packet: "edge", gap: "lower", lattice: "notch", width: 2.5 },
    "Field turned over": { flux: -0.25, packet: "edge", gap: "lower", lattice: "notch", width: 2.5 },
    "The other gap": { flux: 0.25, packet: "edge", gap: "upper", lattice: "notch", width: 2.5 },
    "No field": { flux: 0, packet: "edge", lattice: "notch", width: 2.5 },
    "Circles in the bulk": { flux: 0.04, packet: "bulk", lattice: "clean", width: 2.5 },
    "Strong field in the bulk": { flux: 0.25, packet: "bulk", lattice: "clean", width: 2.5 },
  },
  units: { ...HOPPING, also: ["energy", "speed"] },
  clock: { unit: "$\\hbar/J$", real: { unit: "$\\hbar/J$", of: "time", per: () => 1 }, step: 0.6, most: 1.2, pace: () => 4 },
  simulate: (params) => new Hofstadter(params),
  readings: ({ norm, energy, edge, past, chern, speed, cut }) => ({ norm, energy, edge, past, chern, speed, cut }),
  again: { act: "restart", play: true },
  buttons: [{ label: "Mend the lattice", act: "mend", off: ({ byHand }) => !byHand }],
  pictures: {
    stage: canvas(draw, {
      numbers: true,
      hand,
      hint: "Press a site to cut it out, or the butterfly for another flux.",
      label: "A square lattice with a wave on it, coloured by phase, beside the Hofstadter butterfly: the allowed energies against the flux, with each gap in one of two colours for the sign of its Chern number. A press on the lattice cuts a site out or puts it back. A press on the butterfly picks the flux and the gap. With the keyboard, arrow keys go from site to site, and Enter cuts one out or puts it back.",
    }),
    chart: canvas(chart, { label: "The energies of a strip of the lattice against the momentum along it. A thick line crosses each large gap: the states on the top edge. A dot shows where the wave is." }),
  },
  words: [
    STORY,
    "The butterfly shows which energies a particle on the lattice can have at each flux. What is coloured is a gap: no state in the bulk has such an energy. The number in a gap is its Chern number. Its size says how many kinds of wave an edge can carry at such an energy, and its sign, shown by the colour, says which way they run.",
    "Press the butterfly to pick a flux and a gap. Press or drag on the lattice to cut sites out, or to put them back.",
  ],
  tell: (f, p, say) => {
    const size = abs(f.alpha);
    let story;
    if (p.packet === "bulk") {
      story = !size ? "Without a field the wave goes straight on, spreads, and comes back from the far end."
        : size < 0.1 ? "Away from the edge a magnetic field bends the path into a circle, as it does for a free particle. The weaker the field, the wider the circle. The line is the path of the middle of the wave."
          : "In a strong field the circles are smaller than a square. The middle of the wave stays where it is, and the wave spreads to all sides alike. Only on an edge does it go one way.";
    } else if (f.chern) {
      story = `The energies of this wave lie in a gap, so it cannot enter the bulk. The only states there are on the edge, and at the top they all run ${sideways(f.way)}. ${f.cut ? "None runs back, so it has to go round whatever is cut out." : "None runs back, so it has to go round the corner."}`;
    } else if (!size) story = "Without a field there is no gap and nothing holds the wave at the edge. It spreads into the lattice and bounces off what it meets.";
    else {
      story = size > 0.4 ? "Near a flux of 1/2 the two large gaps close. A wave this short needs more energies than are left in one, so much of it leaves the edge."
        : "In a weak field the gap is narrow. A wave this short needs more energies than fit in it, so much of it leaves the edge.";
    }
    const notched = p.packet === "edge" && p.lattice !== "clean";
    return {
      story,
      figure: [percent(f.edge), `of the particle is within ${NEAR} sites of an edge`],
      rows: [
        ["Time", say(f.t, "time", `$${f.t.toFixed(1)}\\,\\hbar/J$`)],
        ...(p.packet === "edge" ? [["Chern number of the gap", f.chern ? signed(f.chern, 0, "+") : "no wave of one gap here"], ["Speed along the edge", f.chern ? say(f.speed, "speed", `${signed(f.speed, 2, "+")} $aJ/\\hbar$`) : "—"]] : []),
        ["Mean energy", say(f.energy, "energy", `${signed(f.energy, 2)} $J$`)],
        ...(notched ? [[`${f.way > 0 ? "Right" : "Left"} of the notch`, percent(f.past)]] : []),
        ["Sites cut out", String(f.cut)],
      ],
    };
  },
  notes: [
    ["What is computed", "One particle on 32 × 24 sites with hard edges, which hops to its four neighbours: the model of Harper and Hofstadter. The field gives each hop to the right at height $y$ the phase $2\\pi\\alpha y$, so that a way round one square gathers $2\\pi\\alpha$, where α is the flux through it in units of $h/e$. The Schrödinger equation is solved for the whole lattice in steps of $0.15\\,\\hbar/J$, and nothing about edges is put in after the start. The slider goes in hundredths, but 0.33 and 0.17 count as $1/3$ and $1/6$."],
    ["The butterfly", `Its energies are those of a lattice without edges, at every fraction with a denominator of up to 40. At a flux of $p/q$ there are $q$ bands. Between neighbouring fractions the edges of the gaps are joined by straight lines, and gaps with Chern numbers above 16 are left out, so the finest parts of the wings look fuller than they are. The colours are no phases: they tell the two signs of the Chern number apart.`],
    ["The Chern number", "Fill all states below a gap, and count them for each site. As the flux changes, that number changes in proportion for as long as the gap stays open, and the slope is a whole number: the gap's Chern number. The lower large gap has α states to a site below it, so its number is +1 for a positive flux. It is open for every flux between 0 and $1/2$. The upper one is its mirror image and has −1. Turn the field over, and both change sign."],
    ["The start", "On the edge, the wave is put together from the states of an endless strip that run along its top edge, and only from those with energies in the gap. That works for fluxes from 0.04 to 0.48. Outside that the gap is narrower than the energies such a short wave needs, and it starts as a plain wave along the top row. In the bulk it is a round Gaussian that starts to the right with a momentum of $1\\,\\hbar/a$, and in a weak field it goes round once in about $\\hbar/(2\\alpha J)$."],
    ["Cutting sites out", "A site that is cut out is gone, with the part of the wave that was on it, and what is left is scaled back to 1. Cuts stay when the flux changes or the wave starts again, until you mend the lattice or pick another."],
    ["Checks", "The bands and the Chern numbers agree with a separate calculation, which integrates the Berry curvature over the Brillouin zone. At small flux the lowest energies are Landau levels. The wave agrees to 14 digits with one worked out from all 768 states of the lattice, and the current adds up to how fast its middle moves. With the notch, and for fluxes from 0.06 to 0.47 either way, at least 91% of the wave is within three sites of the edge after $24\\,\\hbar/J$, and at least 81% past the notch."],
    ["Where it stops", "There is one particle with no spin, no disorder, no hops beyond the nearest neighbour and no other particle to push. In an ordinary crystal a flux of $1/4$ through one cell would take a field of ten thousand tesla or more. It has been reached with larger cells, in graphene on boron nitride, and with cold atoms in lattices of light."],
    ["Where to read more", "P. G. Harper, Proceedings of the Physical Society A 68, 874 (1955). D. R. Hofstadter, Physical Review B 14, 2239 (1976), has the butterfly. D. J. Thouless, M. Kohmoto, M. P. Nightingale and M. den Nijs, Physical Review Letters 49, 405 (1982), have its whole numbers, and P. Středa, Journal of Physics C 15, L717 (1982), the slope. Y. Hatsugai, Physical Review Letters 71, 3697 (1993), ties them to the edge. The butterfly in colour is after D. Osadchy and J. E. Avron, Journal of Mathematical Physics 42, 5665 (2001)."],
  ],
});
