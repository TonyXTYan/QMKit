// The pictures of the three steps of the Symmetry lab that show two things side by side: an electron and a copy of it with turned phases, and a ball seen from outside and from a lift.
// With them the chart of the last seconds, and the equations over them.

import { disc, pixels, polyline, signed } from "../kit/draw.js";
import { HUES, hues, level } from "../kit/plain.js";
import { drawSheet, say } from "./law-sheet.js";
import { chart, linesOf, words } from "./glide.js";
import { ROOM } from "./lift.js";
import { N, SIZE, at } from "./phase-field.js";
import { TERMS, WRITTEN, changeOf } from "./phase-law.js";
import { within } from "./steps.js";

const { PI, exp, hypot, max, min, round, sqrt } = Math;
const between = (v, a, b) => min(max(v, a), b);
function arrow(c, x, y, dx, dy, colour, width = 1.5) {
  const long = hypot(dx, dy);
  if (long < 1.5) return;
  const [u, v] = [dx / long, dy / long];
  const head = min(0.45 * long, 5 + width);
  polyline(c, [[x - dx / 2, y - dy / 2], [x + dx / 2 - 0.6 * head * u, y + dy / 2 - 0.6 * head * v]], colour, width);
  c.beginPath();
  c.moveTo(x + dx / 2, y + dy / 2);
  c.lineTo(x + dx / 2 - head * u + 0.5 * head * v, y + dy / 2 - head * v - 0.5 * head * u);
  c.lineTo(x + dx / 2 - head * u - 0.5 * head * v, y + dy / 2 - head * v + 0.5 * head * u);
  c.closePath();
  c.fillStyle = colour;
  c.fill();
}

// --- the equations ---------------------------------------------------------------------------------------------------------------
const CALLED = { time: "time", motion: "motion", floor: "bowl", pairs: "pairs come and go" };
export function sheet(c, box, theme, frame) {
  const { seen, t, rate, chapter } = frame;
  const ages = (it) => t - (it.at ?? -Infinity);
  const field = seen.field.is;
  const kept = seen.kept.is;
  const come = between(ages(seen.field) / 0.9, 0, 1);
  const common = { kept, age: ages(seen.kept), tint: theme.apart[2], rate: chapter === "phase" };
  if (chapter === "view") {
    const age = ages(seen.field);
    const change = (minus) => ({ minus, words: say("myh\u0308") });
    const columns = [{
      id: "motion", i: 0, called: "motion", minus: false, words: say("½my\u0307²"), change: change(true), guilty: !field, paid: field, left: change(true), there: true, age: Infinity, since: age,
    }];
    if (field || age < 0.8) columns.push({ id: "field", i: 1, called: "gravity", minus: true, words: say("mgy"), change: change(false), guilty: false, paid: true, there: field, age, since: age });
    return drawSheet(c, box, theme, {
      ...common, columns, lit: ["g"], quantity: say("δℒ"),
      ask: "Step out of the lift, y → y + h(t): each term changes by", adds: "Added up, that is how much the Lagrangian notices",
      says: kept ? "it notices nothing, because g goes along" : `now ${signed(rate, 2)} J`, made: field ? say("g → g − h\u0308") : say("h(t) = [height of the lift]"),
    });
  }
  const which = chapter === "local" ? "each" : "all";
  const inside = field ? come * come * (3 - 2 * come) : 1 - min(1, 1.6 * come);
  const text = { time: say("iψ*ψ\u0307"), motion: which === "each" ? say("|∇ψ{ − iqAψ}|²/2m", inside) : say("|∇ψ|²/2m"), floor: say("V|ψ|²"), pairs: say("½Δ(ψ² + ψ*²)") };
  const columns = TERMS.filter((id) => seen.terms[id].is || ages(seen.terms[id]) < 0.8).map((id, i) => {
    const { parts, sum } = changeOf(which, id, field);
    const age = ages(seen.terms[id]);
    const there = seen.terms[id].is;
    const w = WRITTEN[which][id];
    const change = w && { minus: w.minus, words: say(w.words), lands: say(w.lands) };
    const pair = parts.length === 2 && !sum.length;
    return {
      id, i, called: CALLED[id], minus: id !== "time", words: text[id], pair, guilty: sum.length > 0, change,
      pieces: pair ? [change, { ...change, minus: !change.minus }] : [], left: pair ? change : null, there, age, since: there ? ages(seen.parts[id]) : age,
    };
  });
  return drawSheet(c, box, theme, {
    ...common, columns, lit: which === "each" ? ["A"] : ["ψ"], quantity: say(which === "each" ? "δℒ" : "N"),
    ask: which === "each" ? "Turn each phase by an angle α(x, y) of its own: each term changes by" : "Turn every phase by the same small angle: each term changes by",
    adds: which === "each" ? "Added up, that is how much the Lagrangian notices" : "Added up, that is how fast the amount of electron changes",
    says: kept ? (which === "each" ? "it notices nothing, because A goes along" : "so it stays the same, for ever") : `now ${signed(rate, 2)}`,
    made: which === "each" ? say(field ? "A → A + ∇α/q" : "j = [Im] ψ*∇ψ/m") : say("N = ∫|ψ|² d²x,   [charge] = −eN"),
  });
}

// --- an electron and its copy ----------------------------------------------------------------------------------------------------
const SHOWN = 4.4; // metres from the middle to each edge
const [FROM, TO] = [round(N / 2 - (SHOWN * N) / (2 * SIZE)), round(N / 2 + (SHOWN * N) / (2 * SIZE))];
/** Where a point of a picture is on the table. */
export const placeOn = ([x, y, s], p) => [((p.x - x) / s - 0.5) * 2 * SHOWN, (0.5 - (p.y - y) / s) * 2 * SHOWN];

/** The wave on its table, in the colours of its phase, with a clock hand here and there that points along the phase. `field` gives A at a place, for the arrows. */
export function electron(c, [x, y, s], theme, re, im, { keep, field = null, hands = true }) {
  const n = TO - FROM;
  const M = 2 * n;
  const strength = theme.light ? 0.88 : 1;
  const bright = theme.light ? 9 : 6;
  const read = (v, i, j) => { // between the points of the lattice
    const [a, b] = [Math.floor(i), Math.floor(j)];
    const [u, w] = [i - a, j - b];
    const q = b * N + a;
    return (v[q] * (1 - u) + v[q + 1] * u) * (1 - w) + (v[q + N] * (1 - u) + v[q + N + 1] * u) * w;
  };
  pixels(c, {
    width: M, height: M, at: [x, y, s, s], keep,
    fill: (out) => {
      for (let j = 0, o = 0; j < M; j++) for (let i = 0; i < M; i++, o += 4) {
        const [u, v] = [FROM + (i + 0.5) / 2 - 0.5, TO - (j + 0.5) / 2 - 0.5];
        const [a, b] = [read(re, u, v), read(im, u, v)];
        const shown = 1 - exp(-bright * hypot(a, b));
        const hue = 3 * ((round((Math.atan2(b, a) * HUES) / (2 * PI)) + HUES) % HUES);
        for (let k = 0; k < 3; k++) out[o + k] = level((1 - shown) * theme.ground[k] + hues[hue + k] * strength * shown);
        out[o + 3] = 255;
      }
    },
  });
  polyline(c, [[x, y], [x + s, y], [x + s, y + s], [x, y + s], [x, y]], theme.rule, 1);
  const px = (u) => x + s * (0.5 + u / (2 * SHOWN));
  const py = (v) => y + s * (0.5 - v / (2 * SHOWN));
  const gap = s > 220 ? 4 : 5;
  const long = (0.86 * gap * s) / n;
  const first = FROM + round((((TO - FROM - 1) % gap) + 1) / 2);
  if (hands) for (let j = first; j < TO; j += gap) for (let i = first; i < TO; i += gap) {
    const q = j * N + i;
    const size = hypot(re[q], im[q]);
    if (size < 0.012) continue;
    const k = (long * min(1, sqrt(size / 0.1))) / size;
    arrow(c, px(at(i)), py(at(j)), re[q] * k, -im[q] * k, theme.light ? theme.strong : theme.paper, max(1.1, s / 220));
  }
  if (!field) return;
  const step = SHOWN / 5;
  for (let j = -4; j <= 4; j++) for (let i = -4; i <= 4; i++) {
    const [u, v] = [i * step, j * step];
    const [ax, ay] = field(u, v);
    const size = hypot(ax, ay);
    if (size < 0.12) continue;
    const k = ((0.42 * s) / 5) * (1 - exp(-size / 1.4)) / size;
    arrow(c, px(u), py(v), ax * k, -ay * k, theme.apart[2], max(1.5, s / 170));
  }
}
/** A at a place: the slope of the copy's angle, if that is asked for, and a swirl of its own. */
export function fieldOf({ angle, swirl }, turned) {
  const D = at(1) - at(0);
  return (u, v) => {
    const [i, j] = [u, v].map((w) => between(round(w / D + (N - 1) / 2), 1, N - 2));
    const q = j * N + i;
    const own = [-0.5 * swirl * v, 0.5 * swirl * u];
    return turned ? [own[0] + (angle[q + 1] - angle[q - 1]) / (2 * D), own[1] + (angle[q + N] - angle[q - N]) / (2 * D)] : own;
  };
}

// --- the lift --------------------------------------------------------------------------------------------------------------------
const TALL = 1.25; // half the height of the lift
const stars = Array.from({ length: 46 }, (_, i) => [((i * 0.618034) % 1) * 2 - 1, ((i * 0.754878) % 1) * 2 - 1, 0.6 + ((i * 7) % 5) / 6]);
/** One view of the ball. From outside space stands still and the lift moves; from inside it is the other way round. */
export function lift(c, [x, y, w, h], theme, frame, inside) {
  const [keep, broke, green] = theme.apart;
  const k = min(w / (2 * ROOM.wide), h / (2 * ROOM.high));
  const [cx, cy] = [x + w / 2, y + h / 2];
  const px = (u) => cx + u * k;
  const py = (v) => cy - v * k;
  const by = inside ? frame.lift.h : 0;
  c.save();
  c.beginPath();
  c.rect(x, y, w, h);
  c.clip();
  for (const [u, v, size] of stars) {
    const high = ((((v * 3 - by + 3) % 6) + 6) % 6) - 3;
    disc(c, px(u * ROOM.wide), py(high), size, theme.rule);
  }
  const box = (inside ? 0 : frame.lift.h);
  const edge = ROOM.wide - 0.12;
  const wall = [[px(-edge), py(box - TALL)], [px(edge), py(box - TALL)], [px(edge), py(box + TALL)], [px(-edge), py(box + TALL)], [px(-edge), py(box - TALL)]];
  c.beginPath();
  wall.forEach((p, i) => c[i ? "lineTo" : "moveTo"](...p));
  c.closePath();
  c.fillStyle = theme.veil(0.05);
  c.fill();
  polyline(c, wall, theme.soft, 1.5);
  polyline(c, wall.slice(0, 2), theme.ink, 4);
  const { trail } = frame;
  const path = (col) => {
    const out = [];
    for (let i = 0; i < trail.length; i += 4) out.push([px(trail[i]), py(trail[i + col])]);
    return out;
  };
  if (inside && frame.field) for (let u = -2.4; u <= 2.4; u += 1.2) for (const v of [-0.6, 0.6]) arrow(c, px(u), py(v), 0, between(frame.lift.a * 22, -34, 34), green, 2);
  if (inside) {
    polyline(c, [...path(3), [px(frame.x), py(frame.ghost.y)]], broke, 2, [5, 5]);
    disc(c, px(frame.x), py(frame.ghost.y), 7, null, broke, 2);
  }
  polyline(c, [...path(inside ? 2 : 1), [px(frame.x), py(inside ? frame.y : frame.outside)]], keep, 2);
  disc(c, px(frame.x), py(inside ? frame.y : frame.outside), 7, theme.strong, theme.paper, 1.5);
  c.restore();
  polyline(c, [[x, y], [x + w, y], [x + w, y + h], [x, y + h], [x, y]], theme.rule, 1);
  return k;
}

// --- all of it -------------------------------------------------------------------------------------------------------------------
/** Where the parts stand: the equations over all, two pictures side by side, and the chart beside or under them. */
export function lay({ w, h, room = 0, head = 0 }) {
  const edge = min(18, 0.03 * w + 2);
  const [x, y, wide, high] = [edge, head + 0.5 * edge, w - 2 * edge, h - head - room - edge];
  const line = high < 280 ? 13 : 20;
  if (w > 1.05 * high) {
    const law = min(0.47 * high, 300);
    const top = y + law + 6;
    const rest = y + high - top - line;
    const s = min(rest, 0.32 * wide);
    return { law: [x, y, wide, law], one: [x, top + line, s, s], two: [x + s + 14, top + line, s, s], chart: [x + 2 * s + 38, top + 4, wide - 2 * s - 38, line + s - 4], line };
  }
  const law = 0.4 * high;
  const s = min((wide - 10) / 2, high - law - 0.16 * high - line - 16);
  const top = y + law + 6;
  return { law: [x, y, wide, law], one: [x, top + line, s, s], two: [x + s + 10, top + line, s, s], chart: [x, top + line + s + 10, wide, y + high - top - line - s - 10], line };
}

const HEADS = {
  phase: ["The electron", "Every phase turned"], local: ["The electron", "Phases turned here and there"], view: ["From outside", "From the lift"],
};
export function draw(c, state) {
  const { frame, theme, keep } = state;
  const { chapter } = frame;
  const its = lay(state);
  sheet(c, its.law, theme, frame);
  const [keeps, broke] = theme.apart;
  const s = its.one[2];
  const size = its.line < 16 ? 10 : s < 210 ? 11 : 13;
  const [first, second] = HEADS[chapter];
  words(c, first, its.one[0], its.one[1] - 6, theme.ink, size);
  words(c, s < 210 ? second.replace("Phases turned here and there", "Turned by place").replace("Every phase turned", "Phase turned") : second, its.two[0], its.two[1] - 6, theme.ink, size);
  const alike = frame.apart < 0.01;
  if (s > 170) words(c, alike ? "alike" : chapter === "view" ? "wrong forecast" : `${round(100 * frame.apart)}% astray`, its.two[0] + s, its.two[1] - 6, alike ? keeps : broke, size, "right");
  if (chapter === "view") {
    lift(c, its.one, theme, frame, false);
    lift(c, its.two, theme, frame, true);
  } else {
    const [re, im, re2, im2] = frame.waves;
    electron(c, its.one, theme, re, im, { keep: (keep.one ??= {}), field: frame.swirl ? fieldOf(frame, false) : null });
    electron(c, its.two, theme, re2, im2, { keep: (keep.two ??= {}), field: frame.field ? fieldOf(frame, true) : null });
  }
  const hint = { phase: "Drag to turn it", local: "Drag to turn phases", view: "Drag the lift" }[chapter];
  if (state.hands && !keep.known && s > 170) {
    c.fillStyle = theme.sheer(0.6);
    c.fillRect(its.two[0] + 6, its.two[1] + s - 26, 126, 20);
    words(c, hint, its.two[0] + 12, its.two[1] + s - 12, theme.ink, 12);
  }
  course(c, its.chart, theme, frame);
}

/** The last seconds: what is kept, or how far the two have come apart, or where the ball is and where the equation has it. */
export function course(c, box, theme, frame) {
  const { chapter, history, t, changed, copied } = frame;
  const [keep, broke] = theme.apart;
  const from = t - 14;
  const [one, two] = [linesOf(history, 3, 1, from), linesOf(history, 3, 2, chapter === "view" ? from : Math.max(from, copied))];
  if (chapter === "phase") chart(c, box, theme, { title: [`Amount of electron: ${frame.number.toFixed(2)}`, `Amount: ${frame.number.toFixed(2)}`], t, changed, least: 0.5, lines: [{ parts: one, colour: keep, name: "the electron" }, { parts: two, colour: theme.ink, width: 1.6, dash: [3, 4], name: "its copy" }] });
  else if (chapter === "view") chart(c, box, theme, { title: "Height in the lift", t, changed, least: 2, clip: [-2.2, 2.2], lines: [{ parts: one, colour: keep, name: "the ball" }, { parts: two, colour: broke, width: 1.6, dash: [3, 4], name: "the equation" }] });
  else chart(c, box, theme, { title: `Astray: ${round(100 * frame.apart)}%`, t, changed, least: 0.3, floor: 0, lines: [{ parts: one, colour: one.some((part) => part.some(([, v]) => v > 0.01)) ? broke : keep, name: box[2] < 190 ? "elsewhere" : "part of the copy elsewhere" }] });
}

/** What a hand does on the second picture: turns every phase like a dial, turns some of them, or pulls the lift. */
export const hand = {
  down(p, state) {
    const { frame, keep, params } = state;
    const its = lay(state);
    if (!within(its.two, p) && !(frame.chapter === "view" && within(its.one, p))) return false;
    keep.known = true;
    keep.pair = { last: p, from: p, high: frame.lift?.h, turn: params.turn };
    return true;
  },
  move(p, state, own) {
    const { frame, keep } = state;
    if (!keep.pair) return false;
    const [x, y, s] = lay(state).two;
    const { last, from, high, turn } = keep.pair;
    if (frame.chapter === "view") own.act("pull", between(high - ((p.y - from.y) / s) * 6.4, -1.4, 1.4));
    else if (frame.chapter === "phase") {
      const angle = (q) => Math.atan2(y + s / 2 - q.y, q.x - x - s / 2);
      const d = hypot(p.x - x - s / 2, p.y - y - s / 2) < 0.08 * s ? 0 : angle(p) - angle(last);
      keep.pair.turn = turn + ((d - 2 * PI * round(d / (2 * PI))) * 180) / PI;
      own.set({ turn: round(((keep.pair.turn % 360) + 360) % 360) });
    } else {
      const [u, v] = placeOn([x, y, s], p);
      own.act("twist", u, v, ((p.x - last.x - (p.y - last.y)) / s) * 5);
    }
    keep.pair.last = p;
    own.play();
    return true;
  },
  up(p, { frame, keep }, own) {
    keep.pair = null;
    if (frame.chapter === "view") own.act("pull", null);
    return true;
  },
  cancel(p, state, own) {
    return hand.up(p, state, own);
  },
  key(name, { frame, params, keep }, own) {
    const way = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 }[name];
    if (!way) return false;
    if (frame.chapter === "phase") own.set({ turn: (params.turn + 10 * way + 360) % 360 });
    else if (frame.chapter === "view") own.act("pull", between(frame.lift.h + 0.3 * way, -1.4, 1.4));
    else own.act("twist", 0, 0, 0.25 * way);
    keep.known = true;
    own.play();
    return true;
  },
  lift(name, { frame }, own) {
    if (frame.chapter === "view") own.act("pull", null);
    return false;
  },
};
