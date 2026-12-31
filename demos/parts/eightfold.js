// The eightfold way as a thing to play with: a family of particles as a solid shape that turns, the quarks to put one together, what it weighs, and which of them were known in a year.

import { disc, polyline } from "../kit/draw.js";
import { gentle } from "../kit/gentle.js";
import { CALLED, FAMILIES, QUARKS, beside, foretold, madeOf, massOf, members } from "./families.js";
import { fitting, words } from "./glide.js";
import { drawSheet, say } from "./law-sheet.js";
import { within } from "./steps.js";

const { PI, abs, cos, hypot, max, min, round, sin, sqrt } = Math;
export const PICKS = ["first", "second", "third"];
const picksOf = (p) => PICKS.map((name) => p[name]);
const kindsOf = ({ kinds }) => Number(kinds);

export class Family {
  t = 0;
  constructor(params) {
    this.params = params;
    this.seen = { strange: params.weight > 0, at: -Infinity };
  }
  advance(by) {
    this.t += by;
  }
  set(params) {
    if (params.chapter !== this.params.chapter) return false;
    this.params = params;
    if (params.weight > 0 !== this.seen.strange) this.seen = { strange: params.weight > 0, at: this.t === 0 ? -Infinity : this.t };
    return true;
  }
  frame() {
    const { t, seen, params: { family, weight, year } } = this;
    const kinds = kindsOf(this.params);
    const all = members(family, kinds);
    const found = madeOf(family, picksOf(this.params)).filter((it) => it.heaviest < kinds);
    return { chapter: "eightfold", t, seen, family, kinds, weight, year, picks: picksOf(this.params), found: found.map(({ name }) => name), ring: found[0]?.at ?? null, known: all.filter((it) => it.year && it.year <= year).length, count: all.length };
  }
}

// --- what stands on the sheet ----------------------------------------------------------------------------------------------------
export function sheet(c, box, theme, { seen, t, kinds }) {
  const heavy = seen.strange && kinds > 2;
  const row = (id, i, it) => ({ id, i, called: box[2] < 560 ? id.split(",")[0].replace("strange is ", "") : id, minus: true, pair: false, guilty: false, pieces: [], change: null, left: null, there: true, age: Infinity, since: Infinity, ...it });
  const change = { minus: true, words: say("(m_s − m)(s\u0304δs + δs\u0304s)") };
  const columns = [row("motion, gluons", 0, { minus: false, words: say("iψ\u0304γ·Dψ") }), row("mass", 1, { words: say("mψ\u0304ψ") })];
  if (kinds > 2) columns.push(row("strange is heavier", 2, { words: say("(m_s − m)s\u0304s"), guilty: heavy, change, left: change, there: heavy, age: t - seen.at, since: t - seen.at }));
  drawSheet(c, box, theme, {
    columns, lit: ["s"], rate: false, quantity: say("δℒ"), kept: !heavy, age: t - seen.at,
    ask: "Turn up, down and strange into each other, everywhere alike: each term changes by", adds: "Added up, that is how much the Lagrangian notices",
    says: heavy ? (box[2] < 560 ? "nearly alike" : "so a family weighs nearly the same, not quite") : box[2] < 560 ? "all alike" : "so all of a family weigh the same", made: null,
  });
}

// --- where things are ------------------------------------------------------------------------------------------------------------
export function lay({ w, h, room = 0, head = 0 }) {
  const edge = min(18, 0.03 * w + 2);
  const [x, y, wide, high] = [edge, head + 0.5 * edge, w - 2 * edge, h - head - room - edge];
  if (w > 1.05 * high) {
    const law = min(0.34 * high, 210);
    const left = min(0.6 * wide, 1.25 * (high - law));
    const top = y + law + 8;
    const tall = y + high - top;
    const side = [x + left + 20, wide - left - 20];
    const card = min(0.5 * tall, 190);
    return { law: [x, y, wide, law], solid: [x, top, left, tall], card: [side[0], top, side[1], card], chart: [side[0], top + card + 10, side[1], tall - card - 10], small: high < 330 };
  }
  const [law, solid, card] = [0.24 * high, 0.4 * high, 0.16 * high];
  return { law: [x, y, wide, law], solid: [x, y + law + 4, wide, solid], card: [x, y + law + solid + 12, wide, card], chart: [x, y + law + solid + card + 20, wide, high - law - solid - card - 20], small: true };
}
/** How the shape is turned: flat on the paper for three kinds of quark, and as a solid for four. A hand can change it. */
function view(state) {
  const { frame, keep } = state;
  const solid = frame.kinds > 3;
  const own = keep.view?.kinds === frame.kinds ? keep.view : null;
  return own ?? { kinds: frame.kinds, yaw: solid ? -0.32 + 0.35 * sin(0.3 * frame.t) : 0, pitch: solid ? 0.4 : PI / 2 };
}
function camera([x, y, w, h], { yaw, pitch }, family, kinds) {
  // As large as fits, however it is turned
  const own = members(family, kinds).map(({ at }) => at);
  const solid = kinds > 3;
  const [up, lean] = [cos(pitch), sin(pitch)];
  let [wide, top, low] = [0.5, -9, 9];
  for (const [u, v, z] of own) {
    const far = hypot(u, v);
    wide = max(wide, solid ? far : abs(u));
    top = max(top, z * up + (solid ? far : v) * lean);
    low = min(low, z * up - (solid ? far : -v) * lean);
  }
  const [side, over] = [min(52, 0.13 * w), min(42, 0.14 * h)];
  const k = min((w - 2 * side) / (2 * wide), (h - 2 * over) / max(top - low, 0.6));
  const [cx, cy] = [x + w / 2, y + h / 2 + ((top + low) / 2) * k];
  return ([u, v, z]) => {
    const [a, b] = [u * cos(yaw) - v * sin(yaw), u * sin(yaw) + v * cos(yaw)];
    return [cx + a * k, cy - (b * lean + z * up) * k, b * up - z * lean, k];
  };
}
/** The outline of points in a plane, as seen: the smallest shape without dents that holds them. */
function outline(points) {
  const all = [...points].sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const turn = (o, a, b) => (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0]);
  const half = (list) => list.reduce((out, p) => {
    while (out.length > 1 && turn(out.at(-2), out.at(-1), p) <= 1e-6) out.pop();
    out.push(p);
    return out;
  }, []).slice(0, -1);
  return [...half(all), ...half(all.reverse())];
}
export const hueOf = (theme, q) => (q === "c" ? theme.carriers[1] : theme.matter[QUARKS.indexOf(q)]);

/** The spots of a family, each with those who stand on it. */
function spots(family, kinds) {
  const out = [];
  for (const it of members(family, kinds)) {
    const same = out.find(({ at }) => hypot(...at.map((v, k) => v - it.at[k])) < 1e-6);
    if (same) same.its.push(it);
    else out.push({ at: it.at, its: [it] });
  }
  return out;
}
export function solid(c, state, box) {
  const { frame, theme } = state;
  const { family, kinds, year, ring, found } = frame;
  const [x, y, w, h] = box;
  const see = camera(box, view(state), family, kinds);
  const all = spots(family, kinds);
  const levels = [...new Set(all.map(({ its }) => its[0].charm))].sort((a, b) => a - b);
  c.save();
  c.beginPath();
  c.rect(x, y, w, h);
  c.clip();
  const line = (points, colour, width) => polyline(c, [...points, points[0]], colour, width);
  // One sheet for each number of charm quarks, the lowest first
  for (const level of levels) {
    const here = all.filter(({ its }) => its[0].charm === level).map(({ at }) => see(at));
    if (here.length < 3) continue;
    const edge = outline(here);
    if (edge.length < 3) continue;
    c.beginPath();
    edge.forEach((p, i) => c[i ? "lineTo" : "moveTo"](p[0], p[1]));
    c.closePath();
    c.fillStyle = theme.veil(0.13);
    c.fill();
    line(edge, theme.soft, 1.3);
  }
  // The edges from one sheet to the next
  if (kinds > 3) for (const a of all) for (const b of all) {
    const near = beside(a.its[0], b.its[0]);
    if (near && b.its[0].charm === a.its[0].charm + 1) polyline(c, [see(a.at), see(b.at)], theme.line, 1);
  }
  const picked = all.find(({ its }) => its.some((it) => found.includes(it.name)));
  if (picked) for (const it of all) if (beside(picked.its[0], it.its[0])) polyline(c, [see(picked.at), see(it.at)], theme.soft, 1.4, [4, 4]);
  const centre = see([0, 0, levels.reduce((s, v) => s + v, 0) / levels.length * sqrt(2 / 3)]);
  const small = w < 330;
  for (const { at, its } of [...all].sort((a, b) => see(b.at)[2] - see(a.at)[2])) {
    const [px, py] = see(at);
    const n = its.length;
    its.forEach((it, i) => {
      const dx = (i - (n - 1) / 2) * (small ? 9 : 13);
      const known = it.year && it.year <= year;
      const r = small ? 4 : 6;
      if (known) disc(c, px + dx, py, r, theme.strong, theme.paper, 1.5);
      else disc(c, px + dx, py, r, theme.paper, theme.soft, 1.5);
    });
    const size = small ? 11 : 14;
    const names = its.map((it) => (it.year && it.year <= year ? it.name : "?")).join("  ");
    const flat = hypot(px - centre[0], py - centre[1]) < 8;
    const [ox, oy] = flat ? [0, -1] : [(px - centre[0]) / hypot(px - centre[0], py - centre[1]), (py - centre[1]) / hypot(px - centre[0], py - centre[1])];
    const side = abs(ox) > 0.55 ? (ox > 0 ? "left" : "right") : "center";
    const off = side === "center" ? 0 : ox > 0 ? 12 : -12;
    const down = side === "center" ? (oy > 0 ? 21 : -12) : 5;
    words(c, names, px + off, py + down, theme.ink, size, side);
    if (!small && w > 420) words(c, n === 1 || FAMILIES[family].of === 3 ? its[0].quarks : "", px + off, py + down + (side === "center" && oy <= 0 ? -15 : 14), theme.soft, 11, side);
  }
  if (ring) {
    const [px, py] = see(ring);
    disc(c, px, py, small ? 11 : 15, null, theme.apart[0], 2.5);
  }
  c.restore();
}

/** Where the quarks are that can be tapped: [x, y, radius] for each. */
function buttons([x, y, w, h], family) {
  const r = min(0.19 * h, 24, w / 14);
  return Array.from({ length: FAMILIES[family].of }, (_, i) => [x + r + 2 + i * (2.35 * r), y + r + 2, r]);
}
/** The quarks, to be tapped, and what they make. */
export function card(c, [x, y, w, h], theme, frame) {
  const { family, picks, found, weight, year, kinds } = frame;
  const { of, spin } = FAMILIES[family];
  const r = min(0.19 * h, 24, w / 14);
  buttons([x, y, w, h], family).forEach(([px, py], i) => {
    disc(c, px, py, r, hueOf(theme, picks[i]), theme.paper, 1);
    words(c, picks[i] + (of === 2 && i ? "\u0304" : ""), px, py + 0.32 * r, theme.paper, 1.1 * r, "center");
  });
  const small = h < 120;
  const at = x + of * 2.35 * r + 12;
  if (x + w - at > 58) words(c, "Tap a quark", at, y + r + 5, theme.soft, small ? 10 : 12);
  const its = FAMILIES[family].all.filter((it) => found.includes(it.name));
  const top = y + 2 * r + (small ? 16 : 26);
  const step = small ? 13 : 19;
  if (!its.length) {
    const none = picks.slice(0, of).every((q) => q === picks[0]) && family === "eight";
    (none ? ["Three alike make no spin ½.", "Look for it among the ten."] : [`These need ${kinds < 4 ? "charm" : "other quarks"}.`, "Let more kinds of quark in."]).forEach((text, i) => words(c, text, x, top + i * step, theme.ink, small ? 11 : 14));
    return;
  }
  let line = top;
  its.slice(0, 2).forEach((it) => {
    const known = it.year && it.year <= year;
    const mass = massOf(family, it, weight);
    words(c, it.name, x, line, known ? theme.ink : theme.soft, small ? 13 : 19);
    const charge = round(it.charge);
    const facts = `charge ${charge > 0 ? "+" : charge < 0 ? "−" : ""}${abs(charge)}, spin ${spin}${mass === null ? "" : `, ${round(mass)} MeV`}`;
    const wide = small ? 40 : 62;
    words(c, fitting(c, [facts, facts.replace("charge ", ""), facts.replace(/charge (.+), spin .+?(, |$)/, "$1$2")], w - wide, small ? 11 : 13), x + wide, line, theme.ink, small ? 11 : 13);
    words(c, fitting(c, known ? [`found in ${it.year}`] : it.year ? [`not found yet in ${year}`, "not found yet"] : ["nobody has seen it yet", "not seen yet"], w - wide, small ? 10 : 12), x + wide, line + (small ? 12 : 16), theme.soft, small ? 10 : 12);
    line += small ? 28 : 42;
  });
}
/** What they weigh against how many strange quarks are in them: steps, all about as high. */
export function course(c, [x, y, w, h], theme, { family, kinds, weight, year, found }) {
  const all = members(family, kinds).filter((it) => it.mass !== null);
  const small = w < 230 || h < 110;
  words(c, fitting(c, ["What they weigh, by how many strange quarks", "Weight, by strange quarks", "MeV, by strange"], w - 34, small ? 11 : 13), x, y + 11, theme.ink, small ? 11 : 13);
  const masses = all.map((it) => massOf(family, it, weight));
  const guess = family === "ten" ? foretold(weight) : null;
  let [lo, hi] = [min(...masses, 900), max(...masses, 1500)];
  if (family === "mesons" || family === "vectors") lo = 0;
  const [top, tall] = [y + 22, h - 40];
  if (tall < 20) return;
  const left = small ? 34 : 44;
  const most = max(...all.map((it) => it.strange), 1);
  const px = (n) => x + left + 26 + (n / most) * (w - left - 60);
  const py = (m) => top + tall * (1 - (m - lo) / (hi - lo || 1));
  const step = hi - lo > 2000 ? 1000 : hi - lo > 900 ? 500 : 200;
  for (let m = Math.ceil(lo / step) * step; m <= hi; m += step) {
    polyline(c, [[x + left, py(m)], [x + w, py(m)]], theme.line, 1);
    words(c, String(m), x + left - 5, py(m) + 4, theme.soft, small ? 9 : 11, "right");
  }
  if (guess !== null) {
    const mean = (n) => {
      const its = all.filter((it) => !it.charm && it.strange === n).map((it) => massOf(family, it, weight));
      return its.reduce((a, b) => a + b, 0) / its.length;
    };
    if (most === 3) polyline(c, [[px(0), py(mean(0))], [px(3), py(guess)]], theme.apart[0], 1.6, [4, 4]);
  }
  all.forEach((it, i) => {
    const known = it.year <= year;
    const on = found.includes(it.name);
    disc(c, px(it.strange), py(masses[i]), on ? 6 : 4, known ? (on ? theme.apart[0] : theme.strong) : theme.paper, known ? theme.paper : theme.soft, 1.3);
  });
  for (let n = 0; n <= most; n++) words(c, String(n), px(n), top + tall + 14, theme.soft, small ? 9 : 11, "center");
  if (w > 170) words(c, "MeV", x + w, y + 11, theme.soft, small ? 9 : 11, "right");
}
export function draw(c, state) {
  const { frame, theme, hands, keep } = state;
  const its = lay(state);
  sheet(c, its.law, theme, frame);
  solid(c, state, its.solid);
  card(c, its.card, theme, frame);
  course(c, its.chart, theme, frame);
  if (hands && !keep.known && !its.small) words(c, frame.kinds > 3 ? "Drag to turn it, tap a particle" : "Tap a particle", its.solid[0] + 4, its.solid[1] + its.solid[3] - 6, theme.soft, 12);
}

// --- a hand ----------------------------------------------------------------------------------------------------------------------
export const hand = gentle({
  down(p, state) {
    const its = lay(state);
    if (within(its.solid, p)) state.keep.hold = { from: p, last: p, view: { ...view(state) }, far: 0 };
    else if (within(its.card, p)) state.keep.hold = { from: p, card: true, far: 0 };
    else return false;
    return true;
  },
  move(p, state) {
    const { hold } = state.keep;
    if (!hold) return false;
    hold.far = max(hold.far, hypot(p.x - hold.from.x, p.y - hold.from.y));
    if (hold.card || hold.far < 6) return true;
    if (state.frame.kinds < 4) return true;
    const yaw = hold.view.yaw + 0.008 * (p.x - hold.from.x);
    state.keep.view = { kinds: 4, yaw, pitch: min(max(hold.view.pitch + 0.006 * (p.y - hold.from.y), 0.05), PI / 2) };
    state.keep.known = true;
    return true;
  },
  up(p, state, own) {
    const { frame, keep, params } = state;
    const { hold } = keep;
    keep.hold = null;
    if (!hold || hold.far > 8) return true;
    const its = lay(state);
    if (hold.card) {
      buttons(its.card, frame.family).forEach(([x, y, r], i) => {
        if (hypot(p.x - x, p.y - y) > r + 6) return;
        const kinds = QUARKS.slice(0, frame.kinds);
        own.set({ [PICKS[i]]: kinds[(kinds.indexOf(params[PICKS[i]]) + 1) % kinds.length] });
        keep.known = true;
      });
      return true;
    }
    const see = camera(its.solid, view(state), frame.family, frame.kinds);
    let best = [26, null];
    for (const it of spots(frame.family, frame.kinds)) {
      const [px, py] = see(it.at);
      const far = hypot(px - p.x, py - p.y);
      if (far < best[0]) best = [far, it.its[0]];
    }
    if (best[1]) {
      keep.known = true;
      own.set(pickOf(best[1]));
    }
    return true;
  },
  cancel(p, { keep }) {
    keep.hold = null;
    return true;
  },
}, { takes: (p, state) => [lay(state).solid, lay(state).card].some((it) => within(it, p)) });
/** The settings that put a particle together. */
export const pickOf = (it) => Object.fromEntries(it.parts.map(([q], i) => [PICKS[i], q]));
export const named = (p) => picksOf(p).slice(0, FAMILIES[p.family].of).map((q) => CALLED[q]);
