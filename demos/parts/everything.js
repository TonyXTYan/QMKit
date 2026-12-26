// All of the Standard Model's matter of one generation on one map, and what each of its three symmetries turns into what: colour, the weak force, and a phase that turns at a rate of each
// one's own, its hypercharge Y. The numbers come from standard-model.js, and whether a term minds a turn is worked out from them.

import { disc, polyline } from "../kit/draw.js";
import { level } from "../kit/plain.js";
import { linear } from "../kit/style.js";
import { arrow, fitting, since, words } from "./glide.js";
import { drawSheet, say } from "./law-sheet.js";
import { FERMIONS, particle } from "./standard-model.js";

const { PI, abs, cos, floor, min, sin } = Math;
export const TURNS = ["colour", "weak", "phase"];
/** The four of a generation: up kind, down kind, neutrino, charged lepton. */
export const generation = (n) => ["quark", "neutrino", "lepton"].flatMap((kind) => FERMIONS.map(particle).filter((it) => it.gen === n && it.kind === kind)).map(({ id }) => id);
/** The Higgs field's hypercharge. It comes as φ for the lower row and turned over, with −Y, for the upper one. */
const HIGGS = 1;
/** By how much a turn changes the term that ties left to right, m ψ̄ψ, or y ψ̄φψ with the Higgs field in it: nought for each if it does not mind. */
export function minds(turn, id, higgs) {
  const { YL, YR, T3 } = particle(id);
  if (YR === null || turn === "colour") return 0; // colour is the same on both sides
  const field = higgs ? (T3 < 0 ? HIGGS : -HIGGS) : 0;
  if (turn === "phase") return YR - YL + field;
  return higgs ? 0 : 1; // the weak force turns only the left one, and φ along with it
}
/** What quarks and leptons add to the two sums that have to be nought: the weak force squared with Y, and Y three times. Left counts plus, right minus. */
export function sums(n = 1) {
  const of = (kinds) => {
    let [weak, cube] = [0, 0];
    for (const it of generation(n).map(particle)) {
      if (!kinds.includes(it.kind)) continue;
      weak += (it.colours * it.YL) / 2;
      cube += it.colours * (it.YL ** 3 - (it.YR ?? 0) ** 3);
    }
    return [weak, cube];
  };
  return { quarks: of(["quark"]), leptons: of(["lepton", "neutrino"]) };
}

export class World {
  t = 0;
  constructor(params) {
    this.params = params;
    this.seen = this.#look(-Infinity);
  }
  advance(by) {
    this.t += by;
  }
  #look(when) {
    const { params: { mass: masses, turned, without }, seen } = this;
    const ids = generation(1);
    const kept = masses === "none" || ids.every((id) => abs(minds(turned, id, masses === "higgs")) < 1e-9);
    return { hand: since(seen?.hand, masses === "hand", when), higgs: since(seen?.higgs, masses === "higgs", when), minds: since(seen?.minds, !kept, when), kept: since(seen?.kept, kept, when), without };
  }
  set(params) {
    if (params.chapter !== this.params.chapter) return false;
    this.params = params;
    this.seen = this.#look(this.t === 0 ? -Infinity : this.t);
    return true;
  }
  frame() {
    const { t, seen, params: { turned, mass: masses, without, generation: n } } = this;
    return { chapter: "model", t, seen, turned, masses, without, n: Number(n), ids: generation(Number(n)) };
  }
}

// --- what stands on the sheet ----------------------------------------------------------------------------------------------------
const ASK = {
  colour: "Turn the three colours into each other, at each place in its own way: each term changes by", weak: "Turn the left-handed upper row into the lower, at each place in its own way: each term changes by",
  phase: "Turn the phase of each at the rate of its Y, at each place in its own way: each term changes by",
};
export function sheet(c, box, theme, { seen, t, turned, masses }) {
  const small = box[2] < 560;
  const row = (id, i, it) => ({ id, i, called: id, minus: false, pair: false, guilty: false, pieces: [], change: null, left: null, there: true, age: Infinity, since: Infinity, ...it });
  const age = (it) => t - it.at;
  const change = turned === "phase" ? { minus: true, words: say("iθ(Y_R − Y_L)mψ\u0304_Lψ_R") } : { minus: true, words: say("mδ(ψ\u0304_Lψ_R)") };
  const columns = [row("forces", 0, { minus: true, words: say("¼F²") }), row("matter", 1, { words: say("iψ\u0304γ·Dψ") })];
  if (seen.hand.is || age(seen.hand) < 0.8) columns.push(row("masses by hand", 2, { minus: true, words: say("mψ\u0304ψ"), there: seen.hand.is, guilty: seen.minds.is, change, left: change, age: age(seen.hand), since: min(age(seen.hand), age(seen.minds)) }));
  if (seen.higgs.is || age(seen.higgs) < 0.8) {
    const it = { there: seen.higgs.is, age: age(seen.higgs) };
    columns.push(row("masses", 3, { minus: true, words: say("yψ\u0304_Lφψ_R"), ...it }), row("Higgs", 4, { words: say("|Dφ|²"), ...it }), row("its hat", 5, { minus: true, words: say("V(φ)"), ...it }));
  }
  const kept = seen.kept.is;
  drawSheet(c, box, theme, {
    columns, lit: ["φ", "m"], tint: theme.apart[2], rate: false, quantity: say("δℒ"), kept, age: age(seen.kept), ask: ASK[turned], adds: "Added up, that is how much the Lagrangian notices",
    says: kept ? (masses === "higgs" ? "φ turns along, and the masses stay" : masses === "hand" ? "both hands have the same colour" : small ? "but nothing has a mass" : "it notices nothing, but nothing has a mass either") : small ? "left and right differ" : "a mass ties left to right, and only the left one turns so",
    made: null,
  });
}

// --- the map ---------------------------------------------------------------------------------------------------------------------
const blend = (hexes, shares) => `rgb(${[0, 1, 2].map((k) => level(hexes.reduce((sum, hex, i) => sum + shares[i] * linear(hex)[k], 0))).join(" ")})`;
export function lay({ w, h, room = 0, head = 0 }) {
  const edge = min(18, 0.03 * w + 2);
  const [x, y, wide, high] = [edge, head + 0.5 * edge, w - 2 * edge, h - head - room - edge];
  if (w > 1.05 * high) {
    const law = min(0.36 * high, 220);
    const left = 0.72 * wide;
    const top = y + law + 8;
    return { law: [x, y, wide, law], map: [x, top, left, y + high - top], chart: [x + left + 24, top, wide - left - 24, y + high - top] };
  }
  const [law, map] = [0.26 * high, 0.5 * high];
  return { law: [x, y, wide, law], map: [x, y + law + 4, wide, map], chart: [x, y + law + map + 14, wide, high - law - map - 14] };
}
export function map(c, [x, y, w, h], theme, frame) {
  const { t, turned, masses, without, ids } = frame;
  const small = w < 420 || h < 230;
  const size = small ? 10 : 13;
  const strip = small ? 0.27 * h : 0.25 * h;
  const tall = h - strip;
  const half = w / 2;
  const angle = 0.9 * t;
  const cold = masses === "higgs";
  // Colour turns r to g to b and round again, the weak force the rows up and down
  const colours = [0, 1, 2].map((k) => ((1 + 2 * cos(angle - (2 * PI * k) / 3)) / 3) ** 2);
  const swap = turned === "weak" ? sin(angle / 2) ** 2 : 0;
  const kinds = [theme.carriers[2], theme.carriers[0]];
  const [up, down, nu, e] = ids;
  const columns = [[0, up, down], [1, up, down], [2, up, down], [null, nu, e]];
  const r = min(half / 12.5, tall / 8, 26);
  ["Left-handed", "Right-handed"].forEach((title, side) => {
    const left = x + side * half;
    words(c, title, left + 4, y + size, theme.ink, size);
    if (side) polyline(c, [[left - 6, y], [left - 6, y + tall - 6]], theme.line, 1);
    columns.forEach(([colour, ...pair], i) => pair.forEach((id, row) => {
      const it = particle(id);
      const Y = side ? it.YR : it.YL;
      if (Y === null) return; // no right-handed neutrino has been seen
      const gone = (without === "leptons" && colour === null) || (without === "quarks" && colour !== null);
      const px = left + (half - 14) * ((i + 0.62 + (i === 3 ? 0.18 : 0)) / 4.2);
      const py = y + size + 6 + (tall - size - 10) * (row ? 0.73 : 0.27);
      const moves = turned === "phase" || (turned === "colour" && colour !== null) || (turned === "weak" && !side);
      c.globalAlpha = gone ? 0.12 : moves ? 1 : 0.55;
      const shares = [0, 1, 2].map((k) => (turned === "colour" ? colours[(k - colour + 3) % 3] : Number(k === colour)));
      disc(c, px, py, r, colour === null ? theme.bar : blend(theme.colours, shares), null);
      // The ring: how much of it is of the upper kind and how much of the lower
      const other = side ? 0 : swap;
      const own = row ? 1 - other : other; // of the lower kind
      const start = -PI / 2;
      for (const [a, b, hue] of [[0, 1 - own, kinds[0]], [1 - own, 1, kinds[1]]]) {
        if (b - a < 0.005) continue;
        c.beginPath();
        c.arc(px, py, r + 3.5, start + 2 * PI * a, start + 2 * PI * b);
        c.strokeStyle = hue;
        c.lineWidth = small ? 2 : 3;
        c.stroke();
      }
      const name = (which) => particle(which).name;
      const s = r * (colour === null && row === 0 ? 0.95 : 1.1);
      const alpha = c.globalAlpha;
      c.globalAlpha = alpha * (1 - other);
      words(c, name(id), px, py + 0.35 * s, theme.paper, s, "center");
      if (other > 0.02) {
        c.globalAlpha = alpha * other;
        words(c, name(pair[1 - row]), px, py + 0.35 * s, theme.paper, s, "center");
      }
      c.globalAlpha = alpha;
      const rate = cold && turned === "phase" ? 2 * it.Q : Y;
      if (turned === "phase") {
        const [dx, dy] = [sin(angle * rate), -cos(angle * rate)];
        arrow(c, px + 0.95 * r * dx, py + 0.95 * r * dy, 0.95 * r * dx, 0.95 * r * dy, theme.strong, small ? 1.5 : 2.4);
      }
      const third = (v) => (abs(v) < 1e-9 ? "0" : `${v < 0 ? "−" : "+"}${abs(v) % 1 < 1e-6 ? abs(v) : `${abs(v) > 1 ? "4" : abs(v) > 0.5 ? "2" : "1"}/3`}`);
      const shown = other > 0.5 ? particle(pair[1 - row]) : it;
      const under = turned === "phase" ? (cold ? `charge ${third(it.Q)}` : `Y ${third(Y)}`) : cold && shown.mass ? (shown.mass < 1 ? `${(1000 * shown.mass).toFixed(shown.mass < 0.01 ? 1 : 0)} MeV` : `${shown.mass.toFixed(1)} GeV`) : "";
      if (under && !(small && colour !== null && colour !== 1)) words(c, small ? under.replace("charge ", "") : under, px, py + (turned === "phase" ? 1.9 : 1) * r + (small ? 12 : 18), theme.soft, small ? 9 : 11, "center");
      c.globalAlpha = 1;
    }));
  });
  // The carriers, under the matter
  const top = y + tall;
  polyline(c, [[x, top], [x + w, top]], theme.line, 1);
  const groups = [
    ["colour", small ? "8 gluons" : "Eight gluons, for colour", 8], ["weak", cold ? "W⁺ W⁻ and Z" : small ? "W⁺ W⁻ W³" : "Three W, for the weak turns", 3], ["phase", cold ? "photon" : small ? "B" : "One B, for the phase", 1],
  ];
  const places = [0, 0.48, 0.8];
  groups.forEach(([id, title, n], g) => {
    const px = x + places[g] * w;
    const on = id === turned;
    c.globalAlpha = on ? 1 : 0.45;
    words(c, title, px + 4, top + size + 6, on ? theme.ink : theme.soft, small ? 9 : 12);
    const step = small ? 15 : 27;
    for (let i = 0; i < n; i++) {
      const [ax, ay] = [px + 12 + i * step, top + size + (small ? 20 : 30)];
      const lean = on ? 0.5 * sin(2 * t + i) : 0.4;
      const long = small ? 8 : 14;
      const [dx, dy] = [long * cos(lean), long * sin(lean)];
      const hue = id === "colour" ? [theme.colours[i % 3], theme.colours[(i + 1 + floor(i / 3)) % 3]] : id === "weak" ? (i < 2 ? [kinds[i], kinds[1 - i]] : [kinds[0], kinds[0]]) : [theme.apart[2], theme.apart[2]];
      const wide = small ? 1.6 : 2.4;
      hue.forEach((colour, k) => polyline(c, [[ax - dx / 2 - (k ? 1 : -1) * wide * 0.6 * sin(lean), ay - dy / 2 + (k ? 1 : -1) * wide * 0.6 * cos(lean)], [ax + dx / 2 - (k ? 1 : -1) * wide * 0.6 * sin(lean), ay + dy / 2 + (k ? 1 : -1) * wide * 0.6 * cos(lean)]], colour, wide));
    }
    if (cold && !small) words(c, { colour: "no mass", weak: "80.4, 80.4 and 91.2 GeV", phase: "no mass" }[id], px + 4, top + size + 52, theme.soft, 11);
    c.globalAlpha = 1;
  });
}
/** Two sums that have to come out as nought, or the quantum theory falls apart. Quarks and leptons do it only together. */
export function course(c, [x, y, w, h], theme, { without }) {
  const all = sums();
  const small = h < 120 || w < 180;
  words(c, fitting(c, ["Quarks and leptons need each other", "They need each other", "Both needed"], w, small || w < 230 ? 11 : 13), x, y + 11, theme.ink, small || w < 230 ? 11 : 13);
  const items = [["weak² × Y", 0, 1.3], ["Y × Y × Y", 1, 7.5]];
  const [top, tall] = [y + 24, h - 24];
  const one = tall / 2;
  items.forEach(([name, k, most], i) => {
    const mid = top + one * i + 0.42 * one;
    const zero = x + w * 0.5;
    const by = (0.44 * w) / most;
    words(c, name, x, top + one * i + 11, theme.soft, small ? 10 : 12);
    const bar = min(16, one * 0.17);
    let sum = 0;
    [["quarks", theme.matter[0]], ["leptons", theme.matter[1]]].forEach(([id, hue], j) => {
      if (without === id) return;
      const v = all[id][k];
      sum += v;
      c.fillStyle = hue;
      c.fillRect(zero + min(0, v * by), mid - bar + j * (bar + 2), abs(v * by), bar);
      if (!small) words(c, id, zero + (v > 0 ? -6 : 6), mid - bar + j * (bar + 2) + bar * 0.8, theme.soft, 11, v > 0 ? "right" : "left");
    });
    polyline(c, [[zero, mid - bar - 4], [zero, mid + bar + 6]], theme.rule, 1);
    const ok = abs(sum) < 1e-9;
    words(c, ok ? "together 0" : `together ${sum > 0 ? "+" : "−"}${abs(sum).toFixed(0)}`, zero, mid + bar + (small ? 14 : 22), theme.apart[ok ? 0 : 1], small ? 10 : 13, "center");
  });
}
export function draw(c, state) {
  const { frame, theme } = state;
  const its = lay(state);
  sheet(c, its.law, theme, frame);
  map(c, its.map, theme, frame);
  course(c, its.chart, theme, frame);
}
