// Name that star: the light of a star with its dark lines, the bright lines of a few elements under it, and a clock. Whose lines are in
// the light? The lines, and which of them a star shows, are in spectra.js.

import { STORY, choice, define, range } from "./kit/define.js";
import { css } from "./kit/colour.js";
import { NIGHT, SANS, SERIF, count, disc, glow, polyline } from "./kit/draw.js";
import { inTurn } from "./kit/effects.js";
import { canvas } from "./kit/pictures.js";
import { CLASSES, KINDS, MEASURED, RANGE, apart, hydrogenLevel, hydrogenLine, ready, star } from "./parts/spectra.js";
import { glowing, light } from "./kit/light.js";

const { abs, ceil, floor, max, min, round, sqrt } = Math;
const clamp = (v, lo = 0, hi = 1) => min(max(v, lo), hi);
const ease = (v) => clamp(v) ** 2 * (3 - 2 * clamp(v));

/** Seconds: how long a star's name stays, between two picks of the show game, until a finished game makes way for the show, and what a wrong pick costs. */
export const WAIT = { named: 9, show: 2.2, idle: 45 };
export const COST = 5;
/** A wrong element always has a line at least this far, in nm, from every line of the light, so that nobody needs sharp eyes. */
export const CLEAR = 8;
/** Lamps are filled with these. */
const GASES = ["H", "He", "Ne", "Na", "Hg"];
/** How many elements there are to choose from, star after star. */
const SIZES = [4, 4, 5, 5, 6];

const shuffled = (list, random) => {
  const out = [...list];
  for (let i = out.length - 1; i > 0; i--) {
    const j = floor(random() * (i + 1));
    [out[i], out[j]] = [out[j], out[i]];
  }
  return out;
};
/** A light and what to choose from. `seen` counts the classes that have been named, so that new ones come first. */
export function deal(random, { lamp, turn, seen = {}, last = null, clear = CLEAR }) {
  const size = SIZES[min(turn, SIZES.length - 1)];
  let light;
  let inside;
  let outside;
  if (lamp) {
    inside = shuffled(GASES, random).slice(0, turn < 2 ? 1 : 2);
    if (inside.includes(last) && inside.length === 1) inside = [GASES[(GASES.indexOf(last) + 1) % GASES.length]];
    const lines = inside.flatMap((key) => [...KINDS[key].lines, ...KINDS[key].more].map(({ nm }) => ({ nm, dark: 1, key }))).sort((a, b) => a.nm - b.nm);
    light = { lines, kelvin: null, kind: null };
    outside = Object.keys(KINDS).filter((key) => !inside.includes(key));
  } else {
    const names = Object.keys(CLASSES).filter((name) => name !== last);
    const least = min(...names.map((name) => seen[name] ?? 0));
    const few = names.filter((name) => (seen[name] ?? 0) === least);
    const kind = few[floor(random() * few.length)];
    const { range: [lo, hi], round: step } = CLASSES[kind];
    const kelvin = lo + step * floor(random() * ((hi - lo) / step + 1));
    const { lines, shows } = star(kelvin);
    light = { lines, kelvin, kind };
    const which = (what) => Object.keys(shows).filter((key) => shows[key] === what);
    inside = shuffled(which("all"), random).slice(0, turn < 1 ? 2 : 3);
    outside = which("none"); // those that show some of their lines and not others are nobody's fault, so they are not on offer
  }
  const wrong = shuffled(outside.filter((key) => apart(key, light.lines) >= clear), random).slice(0, size - inside.length);
  return { ...light, options: shuffled([...inside, ...wrong], random).map((key) => ({ key, fits: inside.includes(key), state: null })) };
}
/** Lines of a kind's fingerprint that a light does not have. */
export const missing = (key, lines) => KINDS[key].lines.map(({ nm }) => nm).filter((nm) => !lines.some((it) => abs(it.nm - nm) < 0.6));

/** A game with its clock, in seconds. Until somebody plays, it plays by itself. */
export class Starlight {
  t = 0;
  best = 0;
  constructor(params, { random }) {
    Object.assign(this, { params, random });
    this.#start(true);
  }
  #start(show) {
    Object.assign(this, { show, seen: {}, turn: 0, stars: 0, misses: 0, left: this.params.clock || Infinity, last: null });
    this.#deal();
  }
  #deal() {
    const lamp = this.params.level === "lamp";
    Object.assign(this, deal(this.random, { lamp, turn: this.show ? 1 : this.turn, seen: this.seen, last: this.last, clear: this.params.clear }), { phase: "find", since: 0, tried: null });
  }
  get need() {
    return this.options.filter((it) => it.fits && it.state === null).length;
  }
  /** The row that the show game looks at: the right ones, with a wrong one on the way. */
  get look() {
    if (!this.show || this.phase !== "find") return null;
    const { options } = this;
    const wrong = options.some((it) => it.state === "wrong");
    const found = options.some((it) => it.state === "found");
    const next = options.findIndex((it) => it.state === null && it.fits === (wrong || !found));
    return next < 0 ? options.findIndex((it) => it.state === null && it.fits) : next;
  }
  /** Seconds until something happens by itself. */
  #wait() {
    const { phase, show, since, left } = this;
    if (phase === "named") return WAIT.named - since;
    if (phase === "over") return WAIT.idle - since;
    return show ? WAIT.show - since : left;
  }
  #act() {
    if (this.phase === "over") return this.#start(true);
    if (this.phase === "named") return this.next();
    if (this.show) return this.#take(this.look);
    this.left = 0;
    this.#end();
  }
  #end() {
    this.best = max(this.best, this.stars);
    Object.assign(this, { phase: "over", since: 0 });
  }
  #take(i) {
    const it = this.options[i];
    it.state = it.fits ? "found" : "wrong";
    this.tried = { i, fits: it.fits, missing: it.fits ? [] : missing(it.key, this.lines) };
    this.since = 0;
    if (it.fits && !this.need) {
      this.phase = "named";
      this.stars++;
      if (this.kind) this.seen[this.kind] = (this.seen[this.kind] ?? 0) + 1;
    }
    if (!it.fits) this.misses++;
  }
  // --- what a hand can do ---
  begin() {
    this.#start(false);
  }
  pick(i) {
    if (this.show || this.phase !== "find" || !this.options[i] || this.options[i].state) return;
    this.#take(i);
    if (this.options[i].fits || !this.params.clock) return;
    this.left -= this.params.cost ?? COST;
    if (this.left <= 0) {
      this.left = 0;
      this.#end();
    }
  }
  next() {
    if (this.phase !== "named") return;
    this.last = this.kind ?? this.options.find((it) => it.fits).key;
    this.turn++;
    this.#deal();
  }
  /** Ends a game that has no clock, or one that has. */
  stop() {
    if (!this.show && this.phase !== "over") this.#end();
  }
  advance(by) {
    this.t += by;
    for (let rest = by; rest > 1e-9;) {
      const go = clamp(this.#wait(), 0, rest);
      this.since += go;
      if (this.phase === "find" && !this.show) this.left -= go;
      rest -= go;
      if (this.#wait() <= 1e-9) this.#act();
    }
  }
  set(params) {
    this.params = params;
    this.best = 0; // of another game
    this.#start(this.show);
    return true;
  }
  frame() {
    const { lines, kelvin, kind, options, phase, since, tried, show, look, need, stars, best, misses, left, seen, turn } = this;
    return { lines, kelvin, kind, options: options.map((it) => ({ ...it })), phase, since, tried, show, look, need, stars, best, misses, left, seen: { ...seen }, turn };
  }
}

// --- the picture --------------------------------------------------------------------------------------------------------------------------
/** Where things are, for `n` rows: the band of the star's light, and under it the rows with the elements' lines on the same scale. */
export function lay({ w, h, room = 0, head = 0 }, n) {
  const unit = clamp(min(w / 900, (h - room) / 560), 0.8, 2.2);
  const slim = w < 620 && h > w; // names go over the strips and not beside them
  const pad = max(10, 0.02 * w);
  const names = slim ? 0 : clamp(0.2 * w, 92, 230 * unit);
  const x = pad + names;
  const wide = w - pad - x;
  const title = head + pad * 0.6 + 20 * unit;
  const y = title + 17 * unit + 4 + 19 * max(unit, 0.95); // room for a line of words, and the signs of the elements over the band
  const tall = clamp(0.18 * (h - room), 34, 190);
  const top = y + tall + 24 * unit;
  const row = min((h - room - top - 6) / n, (slim ? 108 : 88) * unit);
  return { unit, slim, pad, names, x, wide, title, y, tall, top, row, at: (nm) => x + (wide * (nm - RANGE[0])) / (RANGE[1] - RANGE[0]) };
}
/** Which row lies under a point, or null. */
export function under({ y }, state) {
  const it = lay(state, state.frame.options.length);
  const i = floor((y - it.top) / it.row);
  return i >= 0 && i < state.frame.options.length ? i : null;
}

const hues = new Map();
const hue = (nm) => {
  const key = round(nm);
  if (!hues.has(key)) hues.set(key, css(light(key)));
  return hues.get(key);
};
const BLACK = NIGHT.veil; // the dark between lines is dark on every theme

/** Words within a width, line after line, each at most `most` lines; returns the y after the last. */
function write(c, text, x, y, wide, step) {
  let line = "";
  for (const word of text.split(" ")) {
    const longer = line ? `${line} ${word}` : word;
    if (line && c.measureText(longer).width > wide) {
      c.fillText(line, x, y);
      y += step;
      line = word;
    } else line = longer;
  }
  c.fillText(line, x, y);
  return y + step;
}
const font = (c, size, weight = "") => (c.font = `${weight ? `${weight} ` : ""}${size.toFixed(1)}px ${SANS}`);

/** What a press does: on a row, or anywhere while there is nothing to pick. */
function press(i, { frame }, view) {
  const { show, phase, since } = frame;
  if (show || phase === "over") {
    if (!show && since < 1) return; // that press was meant for a row
    view.act("begin");
  } else if (phase === "named") {
    if (since < 0.5) return;
    view.act("next");
  } else if (i !== null) view.act("pick", i);
  view.play();
}
const hand = {
  cursor: "pointer",
  scroll: true,
  down(p, state) {
    state.keep.down = state.keep.at = under(p, state);
    return true;
  },
  move(p, state) {
    state.keep.at = under(p, state);
    return true;
  },
  over(p, state) {
    const i = under(p, state);
    if (i === (state.keep.at ?? null)) return false;
    state.keep.at = i;
    return true;
  },
  up(p, state, view) {
    const i = under(p, state);
    if (i === state.keep.down) press(i, state, view);
    state.keep.down = null;
    if (p.touch) state.keep.at = null;
    return true;
  },
  cancel(p, { keep }) {
    keep.down = keep.at = null;
    return true;
  },
  leave(p, { keep }) {
    keep.at = null;
    return true;
  },
  keys: { " ": "Pick the chosen row" },
  /** Up and down go from row to row, Enter or the space bar presses, and a number picks its row at once. */
  key(key, state, view) {
    const { keep, frame: { options } } = state;
    const n = options.length;
    if (key === "ArrowDown" || key === "ArrowUp") {
      const by = key === "ArrowDown" ? 1 : -1;
      keep.at = keep.at === null || keep.at === undefined ? (by > 0 ? 0 : n - 1) : (keep.at + by + n) % n;
      return true;
    }
    if (key >= "1" && key <= String(n)) {
      press(Number(key) - 1, state, view);
      return true;
    }
    if (key !== "Enter" && key !== " ") return false;
    press(keep.at ?? null, state, view);
    return true;
  },
};

/** The bright lines of a lamp or of an element, on black. */
function strip(c, it, y, tall, nms, width) {
  c.fillStyle = BLACK(1);
  c.fillRect(it.x, y, it.wide, tall);
  for (const nm of nms) {
    c.fillStyle = hue(nm);
    c.fillRect(it.at(nm) - width / 2, y, width, tall);
  }
}
function draw(c, state) {
  const { frame, params, theme, keep, w } = state;
  const { lines, options, phase, show, look, tried, since, kelvin, need } = frame;
  const it = lay(state, options.length);
  const { unit, slim, pad, names, x, wide, y, tall, top, row, at } = it;
  const lamp = kelvin === null;
  const thin = max(1.6, 0.0036 * wide);
  const finding = phase === "find";

  // The question, the clock and the score.
  c.textAlign = "right";
  c.fillStyle = theme.ink;
  font(c, 17 * unit, 600);
  const clock = show ? "Press to play" : Number.isFinite(frame.left) ? `${floor(ceil(frame.left) / 60)}:${String(ceil(frame.left) % 60).padStart(2, "0")}` : "";
  c.fillText(clock, w - pad, it.title);
  font(c, 12.5 * unit);
  c.fillStyle = theme.soft;
  if (!show) c.fillText(`${count(frame.stars)} ${lamp ? "lamp" : "star"}${frame.stars === 1 ? "" : "s"}`, w - pad, it.title + 17 * unit);
  c.textAlign = "left";
  font(c, (slim ? 16 : 18) * unit, 600);
  c.fillStyle = theme.ink;
  c.fillText(phase === "over" ? (params.clock ? "Time!" : `Your ${lamp ? "lamps" : "stars"}`) : lamp ? "What is in this lamp?" : "Whose lines are in this star?", pad, it.title);
  font(c, 12.5 * unit);
  c.fillStyle = theme.soft;
  const rule = lamp ? "Find the same bright lines." : slim ? "Bright lines must meet dark ones." : "Every bright line of an element has to meet a dark one.";
  const missed = finding && tried && !tried.fits && since < 3.5;
  if (missed) {
    c.fillStyle = theme.ink;
    font(c, 12.5 * unit, 600);
    c.fillText(`${KINDS[options[tried.i].key].name}: no line there.${!show && params.clock && params.cost ? ` ${params.cost} second${params.cost === 1 ? "" : "s"} lost.` : ""}`, pad, it.title + 17 * unit);
  } else if (finding) c.fillText(`${rule} ${need} to find.`, pad, it.title + 17 * unit);

  // The light itself.
  if (lamp) strip(c, it, y, tall, lines.map(({ nm }) => nm), 1.3 * thin);
  else {
    const g = c.createLinearGradient(x, 0, x + wide, 0);
    for (let k = 0; k <= 48; k++) g.addColorStop(k / 48, css(light(RANGE[0] + ((RANGE[1] - RANGE[0]) * k) / 48)));
    c.fillStyle = g;
    c.fillRect(x, y, wide, tall);
    for (const { nm, dark } of lines) {
      c.fillStyle = BLACK(dark.toFixed(2));
      c.fillRect(at(nm) - (thin * (0.5 + dark)) / 2, y, thin * (0.5 + dark), tall);
    }
  }
  if (!slim && names > 100) {
    const [u, v, r] = [pad + names / 2 - 6, y + tall / 2, min(0.42 * tall, 0.3 * names)];
    if (lamp) {
      c.fillStyle = theme.ink;
      font(c, 14 * unit);
      c.textAlign = "center";
      c.fillText("The lamp", u, v + 5);
      c.textAlign = "left";
    } else {
      glow(c, u, v, 1.9 * r, theme);
      disc(c, u, v, r, css(glowing(kelvin)), theme.rule, 1);
    }
  }
  font(c, 11 * max(unit, 0.95));
  c.fillStyle = theme.soft;
  c.textAlign = "center";
  for (let nm = 400; nm <= 700; nm += 100) {
    polyline(c, [[at(nm), y + tall], [at(nm), y + tall + 4]], theme.rule, 1);
    c.fillText(`${nm}${nm === 700 ? " nm" : ""}`, at(nm), y + tall + 15 * unit);
  }

  // Lines that have been found carry the sign of their element. Once the star has its name, all do.
  const found = phase === "named" ? null : options.filter(({ state: s }) => s === "found").map(({ key }) => key);
  font(c, 11.5 * max(unit, 0.95), 600);
  let free = -Infinity;
  for (const { nm, key } of lines) {
    if (found && !found.includes(key)) continue;
    polyline(c, [[at(nm), y - 5], [at(nm), y]], theme.strong, 1.5);
    const { symbol } = KINDS[key];
    const half = c.measureText(symbol).width / 2 + 2;
    if (at(nm) - half < free) continue;
    c.fillStyle = theme.strong;
    c.fillText(symbol, at(nm), y - 8);
    free = at(nm) + half;
  }
  c.textAlign = "left";
  if (!finding) return aside(c, state, it);

  // The elements.
  const mark = finding ? (show ? look : keep.at ?? null) : null;
  const guides = params.level !== "blind" || show;
  options.forEach(({ key, state: s }, i) => {
    const { name, lines: own } = KINDS[key];
    const from = top + i * row;
    const gap = min(8, 0.16 * row);
    const say = slim ? 16 : 0;
    const [sy, sh] = [from + gap / 2 + say, row - gap - say];
    const on = mark === i && !s;
    if (on) {
      c.fillStyle = theme.veil(0.13);
      c.fillRect(pad - 6, from, w - 2 * pad + 12, row);
    }
    c.globalAlpha = s === "wrong" ? 0.4 : 1;
    strip(c, it, sy, sh, own.map(({ nm }) => nm), thin);
    font(c, clamp(0.38 * (slim ? 36 : sh), 11.5, 17 * unit), s === "found" || on ? 600 : "");
    c.fillStyle = theme.ink;
    const [tx, ty] = slim ? [pad + 18, from + gap / 2 + 11] : [pad + 20 * unit, sy + sh / 2 + 4.5 * unit];
    c.fillText(name, tx, ty);
    c.globalAlpha = 1;
    // A tick, a cross, or the number of its key.
    const [mx, my, r] = [pad + (slim ? 6 : 7 * unit), ty - 4.5 * unit, 4.5 * unit];
    if (s === "found") polyline(c, [[mx - r, my], [mx - 0.2 * r, my + 0.8 * r], [mx + r, my - r]], theme.strong, 2.2 * unit);
    else if (s === "wrong") {
      polyline(c, [[mx - r, my - r], [mx + r, my + r]], theme.ink, 2 * unit);
      polyline(c, [[mx - r, my + r], [mx + r, my - r]], theme.ink, 2 * unit);
    } else {
      font(c, 11.5 * max(unit, 0.95));
      c.fillStyle = theme.soft;
      c.fillText(String(i + 1), mx - 4, ty);
    }
    c.strokeStyle = s === "found" ? theme.strong : on ? theme.ink : theme.line;
    c.lineWidth = s === "found" ? 2 : 1;
    c.strokeRect(x, sy, wide, sh);
    // Threads up into the light, for the eye to follow.
    if (on && guides) for (const { nm } of own) polyline(c, [[at(nm), sy], [at(nm), y + 0.45 * tall]], theme.veil(0.8), 1.2, [4, 3]);
  });
  // Where a wrong one had a line and the light has none.
  if (missed) {
    c.globalAlpha = clamp((3.5 - since) / 0.6);
    const sy = top + tried.i * row + (slim ? 16 : 0) + 4;
    for (const nm of tried.missing) {
      polyline(c, [[at(nm), sy], [at(nm), y + tall]], theme.ink, 1.2, [4, 3]);
      disc(c, at(nm), y + tall / 2, 6 * unit, null, BLACK(1), 3.6);
      disc(c, at(nm), y + tall / 2, 6 * unit, null, NIGHT.white, 1.8);
    }
    c.globalAlpha = 1;
  }
}

/** In place of the rows: a star's name and why it looks like that, or how the game went. */
function aside(c, { frame, theme, w, h, room }, { unit, slim, pad, top }) {
  const { kelvin, kind, phase, options, stars, best, misses, seen, since } = frame;
  const lamp = kelvin === null;
  const deep = h - room - top;
  const size = min(unit, deep / 190);
  const wide = min(w - 2 * pad, 760 * unit);
  const x = (w - wide) / 2;
  c.globalAlpha = 0.25 + 0.75 * ease(since / 0.4);
  let y = top + 24 * size;
  c.fillStyle = theme.strong;
  font(c, 26 * size, 600);
  const title = phase === "over"
    ? `You named ${count(stars)} ${lamp ? "lamp" : "star"}${stars === 1 ? "" : "s"}`
    : lamp ? `${options.filter((it) => it.fits).map((it) => KINDS[it.key].name).join(" and ")}` : `A star like ${CLASSES[kind].stars.join(" or ")}`;
  y = write(c, title, x, y, wide, 30 * size);
  font(c, 15 * size);
  c.fillStyle = theme.ink;
  const text = phase === "over"
    ? `${misses ? `${count(misses)} wrong ${misses === 1 ? "pick" : "picks"}. ` : stars ? "Not one wrong pick. " : ""}The best so far is ${count(best)}. Press to play again.`
    : lamp ? "Every element has its own set of lines, like a fingerprint. In a star they turn dark." : `Class ${kind}, ${count(kelvin)} K at its surface. ${why(kind, kelvin)}`;
  y = write(c, text, x, y - 2 * size, wide, 21 * size);
  if (phase === "named" && !frame.show) {
    c.fillStyle = theme.soft;
    y = write(c, "Press to go on. The clock is waiting.", x, y + 2 * size, wide, 20 * size);
  }
  // The classes from hot to cool, with those that have been named filled in.
  if (!lamp) {
    const all = Object.keys(CLASSES);
    const step = min(wide / all.length, 92 * size);
    const r = min(0.24 * step, 15 * size);
    const base = y + r + 4 * size;
    if (base + r + 18 * size < h - room) {
      all.forEach((name, i) => {
        const u = x + r + 4 + i * step;
        const { range: [lo, hi] } = CLASSES[name];
        disc(c, u, base, r, seen[name] ? css(glowing((lo + hi) / 2)) : null, name === kind && phase === "named" ? theme.strong : theme.rule, name === kind && phase === "named" ? 3 : 1);
        font(c, 13 * size, seen[name] ? 600 : "");
        c.textAlign = "center";
        c.fillStyle = seen[name] ? theme.strong : theme.soft;
        c.fillText(name, u, base + r + 15 * size);
      });
      c.textAlign = "left";
      if (!slim && x + all.length * step + 90 < w) {
        font(c, 12 * size);
        c.fillStyle = theme.soft;
        c.fillText("hot to cool", x + all.length * step, base + 4 * size);
      }
    }
  }
  c.globalAlpha = 1;
}

/** "one atom in 180 million". */
export function oneIn(share) {
  const n = 1 / share;
  const [size, word] = [[1e9, " billion"], [1e6, " million"], [1, ""]].find(([s]) => n >= s) ?? [1, ""];
  const v = n / size;
  const step = 10 ** max(floor(Math.log10(v)) - 1, 0);
  return `one atom in ${count(v < 10 && word ? Number(v.toFixed(1)) : round(v / step) * step)}${word}`;
}
/** Why a star of a class shows the lines it does. */
export function why(kind, kelvin) {
  const waiting = oneIn(ready(kelvin));
  return {
    O: "In this heat helium has lost one of its electrons. The one that is left makes a pattern like hydrogen's, from jumps with four times the energy.",
    B: "Only heat like this lifts helium's electrons high enough to leave lines. Sodium and iron are here too, but have lost the electron that made theirs.",
    A: `Hydrogen is at its strongest here. Its lines need an electron that is already on the second level, and ${waiting} has one, more than in any other class.`,
    F: `Hydrogen is fading and the metals come up, though it is the same mixture. Of the hydrogen, only ${waiting} is ready to leave a line.`,
    G: `Nearly all of it is hydrogen, and yet only ${waiting} of that is ready to leave a line. Calcium has one atom for every 500,000 of hydrogen and leaves the darkest.`,
    K: `Hydrogen hardly shows, and still it is most of the star: at this temperature only ${waiting} is ready. The metals have kept their electrons, and their lines.`,
  }[kind];
}

/** Hydrogen's levels, and the jumps down to the second one that give its four lines of visible light. */
function ladder(c, { theme, w, h }) {
  const [left, right] = [44, w - 6];
  const floorAt = h - 18;
  const at = (n) => floorAt - (floorAt - 8) * (1 - hydrogenLevel(n) / hydrogenLevel(2));
  c.textAlign = "left";
  for (const n of [2, 3, 4, 5, 6]) {
    polyline(c, [[left, at(n)], [right, at(n)]], n === 2 ? theme.ink : theme.rule, 1);
    if (n > 4) continue;
    c.font = `italic 12px ${SERIF}`;
    c.fillStyle = theme.soft;
    c.fillText(`n = ${n}`, 0, at(n) + 4);
  }
  c.font = `11px ${SANS}`;
  c.textAlign = "center";
  [3, 4, 5, 6].forEach((n, i) => {
    const x = left + ((i + 0.5) * (right - left)) / 4;
    const { nm } = hydrogenLine(n);
    polyline(c, [[x, at(n)], [x, floorAt - 1]], hue(nm), 3);
    polyline(c, [[x - 4, floorAt - 7], [x, floorAt - 1], [x + 4, floorAt - 7]], hue(nm), 2);
    c.fillStyle = theme.ink;
    c.fillText(`${nm.toFixed(1)} nm`, x, h - 4);
  });
}

// --- words --------------------------------------------------------------------------------------------------------------------------------
function story({ show, phase, options, tried, need, kind, kelvin, stars, turn }, { level, clock }) {
  const lamp = kelvin === null;
  const first = show ? "This is a show game: press the picture to play. " : "";
  if (phase === "over") return `${clock ? "The time is up" : "The game is over"}, with ${count(stars)} ${lamp ? "lamp" : "star"}${stars === 1 ? "" : "s"} named. Press the picture for another game.`;
  if (phase === "named") return lamp ? `${first}That is everything in this lamp.` : `${first}This star has the lines of class ${kind}, like ${CLASSES[kind].stars.join(" or ")}. ${why(kind, kelvin)}`;
  if (tried && !tried.fits) {
    const at = tried.missing.map((nm) => round(nm));
    return `${first}${KINDS[options[tried.i].key].name} would leave a line at ${at[0]} nm${at.length > 1 ? `, and ${at.length - 1} more,` : ""} where this light has none.`;
  }
  if (tried) return `${first}${KINDS[options[tried.i].key].name} fits: all its lines are there. ${need} more to find.`;
  if (turn || show) return `${first}${need} of these ${options.length} are in the light.`;
  return `Hold a row${level === "blind" ? "" : " to send threads up from its lines"}, and let go to pick it. ${need} of these ${options.length} are in the light.`;
}

/** An element's lines as sound: their frequencies over 2⁴⁰, which puts all visible light into the octave above 370 Hz. */
export const heardAs = (nm) => 2.99792458e17 / nm / 2 ** 40;
const chord = (key) => {
  const { lines } = KINDS[key];
  return lines.map(({ nm }) => ({ pitch: heardAs(nm), seconds: 1, loud: 0.22 / sqrt(lines.length) }));
};

export default define({
  name: "starlight",
  title: "Name that star",
  shape: "full",
  kind: "games",
  line: "Find the elements whose lines are in a star's light, against the clock.",
  thumb: { from: 0, to: 13, seconds: 9, width: 560 },
  params: {
    level: choice("The light", [["lamp", "Lamps, with bright lines"], ["star", "Stars, with dark lines"], ["blind", "Stars, without the threads"]], "star"),
    clock: choice("The clock", [[60, "One minute"], [90, "A minute and a half"], [0, "None"]], 90),
    cost: range("Seconds that a wrong pick costs", [0, 20, 1], COST, { advanced: true, off: ({ clock }) => clock === 0 }),
    clear: range("A wrong element misses a line by at least", [1, 8, 1], CLEAR, { advanced: true, text: (v) => `${v} nm`, note: "The less, the sharper you have to look." }),
  },
  clock: { unit: "s", step: 0.5, most: 0.25, pace: () => 1 },
  still: 1,
  backends: ["js"], // none of its work is the library's
  simulate: (params, { random }) => new Starlight(params, { random }),
  readings: ({ kelvin, stars, best, left, need, misses }) => ({ temperature: kelvin ?? 0, stars, best, left: Number.isFinite(left) ? left : -1, need, misses }),
  again: { label: "New game", act: "begin", play: true },
  buttons: [{ label: "Stop here", act: "stop", when: ({ clock }) => clock === 0, off: ({ show, phase }) => show || phase === "over" }],
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: "Press an element whose every line meets a dark one.",
      label: "The spectrum of a star with dark lines, and under it, on the same scale, the bright lines of four to six elements. Press an element if every one of its lines meets a dark line. With the keyboard, up and down choose, Enter picks, and a number picks its row.",
    }),
    chart: canvas(ladder, { label: "Hydrogen's energy levels, with the four jumps down to the second one that give visible light, at 656, 486, 434 and 410 nanometres" }),
  },
  sound: {
    says: "Each element has a chord of its own: the frequencies of its lines, all 40 octaves lower, so that the intervals between them are true. You hear it when you find the element. A low knock follows if its lines are not there. When a light is done, two rising notes, and at the end of the game two falling ones.",
    hear: ({ frame }, { frame: was }) => {
      const { options, phase, tried, turn, show } = frame;
      if (turn !== was.turn || show !== was.show) return [];
      const i = options.findIndex(({ state }, k) => state && !was.options[k]?.state);
      const out = i < 0 ? [] : chord(options[i].key);
      if (i >= 0 && !tried.fits) out.push({ body: "knock", pitch: 130, seconds: 0.35, loud: 0.36, after: 0.12 });
      if (phase === "named" && was.phase === "find") out.push(...inTurn([784, 1047], { after: 0.55, loud: 0.16 }));
      if (phase === "over" && was.phase !== "over") out.push(...inTurn([523, 392], { after: 0.2, gap: 0.16, loud: 0.2 }));
      return out;
    },
  },
  words: [
    "Atoms take light of their own colours out of a star's glow and leave dark lines. Press each element whose bright lines all meet a dark one. When you have them all, the star gets its name.",
    STORY,
    "Dark lines that no row explains belong to elements that are not on offer.",
  ],
  tell: (frame, params) => {
    const { kelvin, stars, best, left, need, show, phase } = frame;
    const red = hydrogenLine(3).nm;
    return {
      story: story(frame, params),
      figure: show ? ["–", "nobody is playing"] : [count(stars), `${kelvin === null ? "lamp" : "star"}${stars === 1 ? "" : "s"} named`],
      key: "Hydrogen's levels, worked out by QMKit. Each jump down to level 2 gives light of one colour, and the same light lifts an electron back up.",
      rows: [
        ["Best so far", best ? count(best) : "–"],
        ["Time left", show || !params.clock ? "–" : `${ceil(left)} s`],
        ["Still to find", phase === "find" ? String(need) : "–"],
        ["Surface of this star", kelvin === null || phase === "find" ? "–" : `${count(kelvin)} K`],
        ["Hydrogen's red line", `${red.toFixed(2)} nm here, ${MEASURED.H[3].toFixed(2)} nm measured`],
      ],
    };
  },
  notes: [
    ["Where lines come from", "An electron in an atom can only have certain energies. A jump from one to another takes in or gives out light of exactly one wavelength, and since every element has its own set of energies, it has its own set of lines. For hydrogen, QMKit works them out from the wave equation. The small difference from the measured ones is what relativity and the electron's spin add."],
    ["Bright or dark", "A thin gas that glows by itself, as in a lamp, gives bright lines. In front of something hotter it takes the same wavelengths out, and they look dark. The rows show the bright lines of a lamp because they are easier to compare."],
    ["A missing line is not a missing element", "All the stars here are made of exactly the same mixture, the Sun's. Only the temperature differs. It decides how many atoms have an electron waiting on the right level, and how many have lost it. Cecilia Payne worked this out in 1925, and found that stars are nearly all hydrogen and helium when almost everyone thought they were made like the Earth."],
    ["What the ⁺ means", "Calcium⁺ is calcium that has lost one electron. Those that are left have other energies, so its lines are quite different ones. Helium⁺ has a single electron, like hydrogen, and is worked out by QMKit too."],
    ["What is real", "Wavelengths, strengths and energies are those of the NIST Atomic Spectra Database (physics.nist.gov/asd), in air. The mixture is from Asplund, Amarsi and Grevesse, Astronomy & Astrophysics 653, A141 (2021), and the classes and their members from OpenStax Astronomy 2e, section 17.3."],
    ["What is made up", "No star here is a real one. Each has a temperature drawn from its class, and the stars named after it are well-known members of that class, whose light is not shown. The lines are worked out for one layer of gas at one temperature and pressure, which gets the order of the classes right but not the exact strength of a line."],
    ["What is left out", "Real light has thousands more lines. Here are eleven patterns, each with its strongest visible lines that show together. Lines that would take less than about a hundredth of a nanometre out of the light are left out, and all others are at least 40% dark. Lines are drawn wider than they are. The violet and the red are drawn as bright as the green, though your eye would hardly see their ends. Class M, the coolest, is missing, because molecules fill its light with bands."],
    ["Neighbours", "Helium's yellow line at 587.6 nm is so close to sodium's pair at 589, called D1 and D2, that it was named D3. It was seen in the light of the Sun in 1868, long before anyone had found helium on Earth. With the usual settings you never have to tell the two apart here: a wrong element always has a line 8 nm or more from any in the light."],
  ],
});
