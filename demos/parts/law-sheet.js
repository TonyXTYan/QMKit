// A Lagrangian and a conservation law, set as formulas that move: a term that arrives, what it gives falling into the law, the nought that breaks, and all of it mended again.
// Every place is worked out from ages in seconds, so any moment can be drawn. What the formulas say comes from noether-sheet.js and phase-sheet.js.

import { Recorder, SANS, SERIF, disc, polyline } from "../kit/draw.js";

const { PI, max, min, sin } = Math;
const between = (v, a, b) => min(max(v, a), b);
const ease = (v) => between(v, 0, 1) ** 2 * (3 - 2 * between(v, 0, 1));
const share = (s, from, to) => ease((s - from) / (to - from));

// --- words -----------------------------------------------------------------------------------------------------------------------
/** A word that stands upright, and a letter by its name, which can have a dot and a power. */
export const plain = (s) => ({ s });
export const letter = (name, n = 1) => ({ s: name[0], it: true, dot: name.length > 1, up: n === 1 ? "" : String(n), name });
/**
 * A formula from a line of text: letters lean, ², † and * go up, and _x goes down. One dot over a letter is U+0307 and two are U+0308, and what is in [ ] stands upright. A part between { and } is one that comes in with `come`, from 0 to 1.
 */
export function say(text, come = 1) {
  const out = [];
  let inside = false;
  let upright = null;
  for (const ch of text.normalize("NFD")) {
    const last = out.at(-1);
    if (ch === "[") upright = "";
    else if (ch === "]") {
      out.push({ s: upright });
      upright = null;
    } else if (upright !== null) upright += ch;
    else if (ch === "{" || ch === "}") inside = ch === "{";
    else if (ch === "\u0307" || ch === "\u0308") Object.assign(last, { dot: ch === "\u0307" ? 1 : 2, name: `${last.s}${ch}` });
    else if (ch === "²" || ch === "†") last.up = ch === "²" ? "2" : ch;
    else if (ch === "*") last.star = true;
    else if (ch === "_") last.low = "";
    else if (last?.low === "") last.low = ch;
    else if (/\p{L}/u.test(ch) && !"ℒ".includes(ch)) out.push({ s: ch, it: true, name: ch });
    else if (/\p{M}/u.test(ch) && last) last.s += ch;
    else out.push({ s: { "⟦": "[", "⟧": "]" }[ch] ?? ch, name: ch });
    if (inside && ch !== "{" && out.at(-1) !== last) out.at(-1).come = come;
  }
  return out;
}

// --- setting them ----------------------------------------------------------------------------------------------------------------
// How wide the letters of STIX Two are, in thousandths of their size, for a still: that is written as SVG, where nothing can be measured.
const WIDTHS = { m: 820, k: 500, s: 370, A: 680, F: 580, a: 530, q: 520, Ω: 790, u: 560, ω: 660, r: 380, x: 450, y: 450, φ: 600, t: 300, L: 570, E: 610, p: 520, z: 420, d: 540, ℒ: 700,
  "½": 980, "¼": 910, "(": 340, ")": 340, "−": 720, "+": 720, "=": 720, " ": 230, c: 410, o: 480, i: 300, n: 560,
  M: 840, W: 930, H: 730, T: 600, K: 690, X: 680, R: 620, J: 420, G: 700, U: 700, Φ: 720, D: 730, β: 540, κ: 480, θ: 500, σ: 520, ψ: 630, h: 540, g: 510, ẏ: 450, "·": 240, "∇": 700, α: 560, Δ: 630, V: 640, N: 710, j: 270, I: 350, "|": 270, "′": 300, "∫": 420, "/": 390, "→": 1000, ",": 240, δ: 480, "*": 440 };
const lengthOf = (c, text, size) => (c instanceof Recorder ? [...text.replace(/\p{M}/gu, "")].reduce((s, ch) => s + (WIDTHS[ch] ?? 490), 0) * size / 1000 : c.measureText(text).width);
const known = new WeakMap(); // for each canvas, how wide each word is
function wide(c, w, size) {
  if (!known.has(c)) known.set(c, new Map());
  const all = known.get(c);
  const name = `${size.toFixed(1)} ${w.it ? "i" : ""}${w.s}|${w.up ?? ""}|${w.low ?? ""}${w.star ? "*" : ""}`;
  if (all.size > 4000) {
    const now = all.get("");
    all.clear();
    all.set("", now);
  }
  if (!all.has(name)) {
    c.font = `${w.it ? "italic " : ""}${size}px ${SERIF}`;
    let it = w.s === "∫" ? 0.46 * size : lengthOf(c, w.s, size) + (w.it ? 0.05 * size : 0);
    if (w.star) it += 0.3 * size;
    if (w.up || w.low) {
      c.font = `${0.62 * size}px ${SERIF}`;
      it += max(w.up ? lengthOf(c, w.up, 0.62 * size) : 0, w.low ? lengthOf(c, w.low, 0.62 * size) : 0) + 0.03 * size;
    }
    all.set(name, it);
  }
  return all.get(name);
}
/** A page's own font can come after the first picture, and then all widths are others. */
function fontOf(c) {
  c.font = `italic 100px ${SERIF}`;
  const now = lengthOf(c, "mkφ", 100);
  const all = known.get(c);
  if (all && all.get("") !== now) all.clear();
  if (!known.has(c)) known.set(c, new Map());
  known.get(c).set("", now);
}
export const across = (c, words, size) => words.reduce((at, w) => at + wide(c, w, size) * (w.come ?? 1), 0);
/** An integral sign, which the font of the pages has not. */
function integral(c, x, y, size, colour) {
  const [l, r, top, low] = [x + 0.04 * size, x + 0.42 * size, y - 0.92 * size, y + 0.26 * size];
  // Bézier curves, end to end, as short straight strokes: a slide or a film may have a pen that draws no curves
  const ends = [
    [r, top + 0.08 * size], [r - 0.03 * size, top - 0.05 * size], [r - 0.15 * size, top - 0.03 * size], [r - 0.17 * size, top + 0.2 * size],
    [r - 0.19 * size, top + 0.5 * size], [l + 0.19 * size, low - 0.5 * size], [l + 0.17 * size, low - 0.2 * size],
    [l + 0.15 * size, low + 0.03 * size], [l + 0.03 * size, low + 0.05 * size], [l, low - 0.08 * size],
  ];
  c.beginPath();
  c.moveTo(...ends[0]);
  for (let k = 0; k < 9; k += 3) for (let i = 1; i <= 8; i++) {
    const u = i / 8;
    const part = [(1 - u) ** 3, 3 * u * (1 - u) ** 2, 3 * u * u * (1 - u), u ** 3];
    c.lineTo(...[0, 1].map((d) => part.reduce((sum, p, j) => sum + p * ends[k + j][d], 0)));
  }
  c.strokeStyle = colour;
  c.lineWidth = max(1, 0.05 * size);
  c.stroke();
}
/** Writes words from `x` on the line `y`. `lit` are names of letters that have a colour of their own. */
export function set(c, words, x, y, size, colour, { lit = [], shine = colour } = {}) {
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  let at = x;
  const { globalAlpha } = c;
  const line = y;
  for (const w of words) {
    const { come = 1 } = w;
    if (come <= 0) continue;
    c.globalAlpha = globalAlpha * come;
    y = line - 1.6 * (1 - come) * size;
    c.fillStyle = lit.includes(w.name) ? shine : colour;
    c.font = `${w.it ? "italic " : ""}${size}px ${SERIF}`;
    if (w.s === "∫") integral(c, at, y, size, c.fillStyle);
    else c.fillText(w.s.trim(), at + (w.s[0] === " " ? 0.23 * size : 0), y); // SVG drops a space at the front
    let own = wide(c, { ...w, up: "", low: "", star: false }, size);
    for (let k = 0; k < Number(w.dot ?? 0); k++) disc(c, at + 0.5 * own + (0.05 + (w.dot === 2 ? 0.2 * k - 0.1 : 0)) * size, y - ({ φ: 0.66, ψ: 0.84, h: 0.86 }[w.s] ?? 0.6) * size, 0.05 * size, c.fillStyle);
    if (w.star) {
      c.font = `${0.72 * size}px ${SERIF}`;
      c.fillText("*", at + own - 0.02 * size, y - 0.1 * size);
      own += 0.3 * size;
    }
    c.font = `${w.low?.length > 1 ? "" : "italic "}${0.62 * size}px ${SERIF}`;
    if (w.low) c.fillText(w.low, at + own, y + 0.18 * size);
    c.font = `${0.62 * size}px ${SERIF}`;
    if (w.up) c.fillText(w.up, at + own + 0.02 * size, y - 0.36 * size);
    at += wide(c, w, size) * come;
  }
  c.globalAlpha = globalAlpha;
  return at;
}

// Seconds of the lab's clock after a change
const COMES = { term: [0, 0.8], change: [0.6, 1.2], cracks: [1.3, 2.3], falls: [1.5, 2.4], meets: [2, 2.9] };
const GOES = { term: [0, 0.6], rises: [0, 0.8], heals: [0.6, 1.5] };
/** When everything in the law has come to rest, after a change. */
export const SETTLED = COMES.meets[1];

const caption = (c, text, x, y, colour, size) => {
  if (!size) return;
  c.font = `${size}px ${SANS}`;
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.fillStyle = colour;
  c.fillText(text, x, y);
};
/** Half of a nought, cut along a crack, `s` of the way off. */
function half(c, side, x, y, size, colour, s) {
  c.save();
  c.globalAlpha = 1 - share(s, 0.4, 0.95);
  c.translate(x + side * 0.45 * s * size, y + (1.9 * s * s - 0.35 * s) * size);
  c.rotate(side * 0.9 * s);
  c.beginPath();
  const crack = [[0.04, -1.2], [-0.05, -0.55], [0.07, -0.35], [-0.06, -0.1], [0.03, 0.4]];
  crack.forEach(([u, v], i) => c[i ? "lineTo" : "moveTo"](u * size, v * size));
  c.lineTo(side * size, 0.4 * size);
  c.lineTo(side * size, -1.2 * size);
  c.closePath();
  c.clip();
  c.font = `${size}px ${SERIF}`;
  c.textAlign = "center";
  c.fillStyle = colour;
  c.fillText("0", 0, 0);
  c.restore();
}

/**
 * Draws a Lagrangian, what a symmetry makes of each term, and the law under them, into `box`:
 *   columns   for each term `called`, its name; `minus` and `words`; `change`, what it gives if it is `guilty`, or `pieces`, two that cancel, if it is a `pair`; `there`, whether
 *             it is, with the seconds since it came or went as `age`, and `since`, those since its part in the law became what it is; `left`, what it gave before that. What stands in
 *             the law can have other words, `lands`. `paid` is for a term whose change another one makes up for
 *   lit       names of letters that light up in such a term, in `tint` if it breaks nothing
 *   ask, adds the small lines over the second and the third row
 *   quantity  the words on the left of the law, under a d/dt if `rate`; `kept` and `age` say how it stands and for how long; `says` stands beside it, and `made` below
 * theme.apart[0] is the colour of what is kept, and [1] of what breaks a law. Returns the place of each term.
 */
export function drawSheet(c, [x, y, w, h], theme, { columns, lit, ask, adds, quantity, rate = true, kept, age, says, made, tint = theme.apart[0] }) {
  const [keep, broke] = theme.apart;
  fontOf(c);
  const small = w < 560;
  const bare = h < 175; // a slide: the formulas alone
  const note = bare ? 0 : small ? 11 : 12.5;
  const lead = [{ s: "ℒ" }, plain(" = ")];
  const sign = (it) => (it.i ? [plain(it.minus ? "− " : "+ ")] : it.minus ? [plain("−")] : []);
  const under = (it) => {
    if (it.guilty || it.paid) return [...(it.change.minus ? [plain("−")] : []), ...it.change.words];
    return [plain("0")];
  };
  const both = (it) => it.pieces.flatMap((p, i) => [plain(p.minus ? (i ? " − " : "−") : i ? " + " : ""), ...p.words]);
  const place = (size) => { // columns side by side, in as many rows as it takes
    const gap = 0.55 * size;
    const start = across(c, lead, size);
    const rows = [{ at: start, its: [] }];
    for (const it of columns) {
      const s = it.there ? share(it.age, 0, 0.5) : 1 - share(it.age, 0.3, 0.8);
      const full = max(across(c, [...sign(it), ...it.words], size), across(c, it.pair ? both(it) : under(it), 0.86 * size) + 0.5 * size);
      if (rows.at(-1).at + full > w && rows.at(-1).its.length) rows.push({ at: start, its: [] });
      const row = rows.at(-1);
      row.its.push({ it, x: row.at, w: full });
      row.at += (full + gap) * (0.02 + 0.98 * s);
    }
    return rows;
  };
  // Down one row: a small word, the term, a small line, and what it changes by. Then the law with a small line over it and what it is made of under it.
  const ROW = { term: [1.3, 0.95], ask: [2.6, 1.3], change: [2.9, 2.35], all: [2.9, 2.75] }; // [heights of small words, heights of letters]
  const LAW = { ask: [1.5, 0], line: [2, 1.6], made: [2.2, 3.3], all: [2.2, 3.6] };
  if (bare) Object.assign(LAW, { line: [0, 1.3], all: [0, 2.2] });
  if (bare) Object.assign(ROW, { change: [0, 2.2], all: [0, 2.5] });
  const far = ([n, l], size) => n * note + l * size;
  const high = (rows, size) => rows * far(ROW.all, size) + far(LAW.all, size);
  let size = min(34, w / 13);
  let rows = place(size);
  while (size > 8 && (rows.length > (small ? 2 : 1) || high(rows.length, size) > h)) rows = place((size -= 0.5));
  const deep = far(ROW.all, size);
  const top = y + max(0, (h - high(rows.length, size)) / 2);

  const places = [];
  rows.forEach(({ its }, k) => {
    const line = top + k * deep + far(ROW.term, size);
    if (!k) set(c, lead, x, line, size, theme.ink);
    for (const { it, x: dx, w: full } of its) {
      const left = x + dx;
      const come = it.there ? share(it.age, ...COMES.term) : 1 - share(it.age, ...GOES.term);
      const lift = (1 - come) * (it.there ? -1.1 : -0.8) * size;
      const signs = across(c, sign(it), size);
      const long = across(c, it.words, size);
      const glow = it.guilty ? come * (0.16 + 0.5 * max(0, 1 - it.since / 2.2) * (it.there ? 1 : 0)) : it.pair || it.paid ? 0.1 : 0;
      c.globalAlpha = it.there ? 0.35 + 0.65 * come : come;
      if (glow) {
        const a = c.globalAlpha;
        c.globalAlpha = min(1, glow * 1.4) * a;
        c.fillStyle = it.guilty ? broke : keep;
        c.fillRect(left + signs - 0.18 * size, line + lift - 0.98 * size, long + 0.36 * size, 1.34 * size);
        c.globalAlpha = a;
      }
      set(c, sign(it), left, line + lift, size, theme.ink);
      set(c, it.words, left + signs, line + lift, size, theme.ink, { lit: it.guilty || it.pair || it.paid ? lit : [], shine: it.guilty ? broke : tint });
      caption(c, it.called, max(x, min(left + signs, x + w - 0.56 * note * it.called.length)), line + lift - 1.12 * size, it.guilty ? broke : theme.soft, note);
      places.push([[left, line - 1.1 * size - note, full, 3 * size + note], it.id]);

      // What the symmetry makes of it
      const y2 = top + k * deep + far(ROW.change, size);
      const s2 = 0.86 * size;
      const own = it.there ? share(it.since, ...COMES.change) : 1 - share(it.age, ...GOES.rises);
      const mid = left + signs + long / 2;
      const spot = (words) => min(max(mid - across(c, words, s2) / 2, left), max(left, x + w - across(c, words, s2)));
      c.globalAlpha = own;
      if (it.pair) {
        const meet = it.there ? share(it.since, ...COMES.meets) : 1;
        const words = both(it);
        const whole = across(c, words, s2);
        const middle = spot(words) + whole / 2;
        c.globalAlpha = own * (1 - share(meet, 0.55, 1));
        let at = middle - whole / 2;
        it.pieces.forEach((p, i) => {
          const its = [plain(p.minus ? (i ? " − " : "−") : i ? " + " : ""), ...p.words];
          const go = across(c, its, s2);
          set(c, its, at + meet * (middle - at - go / 2), y2, s2, keep, {});
          at += go;
        });
        c.globalAlpha = own * share(meet, 0.75, 1);
        c.font = `${s2}px ${SERIF}`;
        c.textAlign = "center";
        c.fillStyle = keep;
        c.fillText("0", middle, y2);
      } else {
        const words = under(it);
        c.globalAlpha = own;
        set(c, words, spot(words), y2, s2, it.guilty ? broke : it.paid ? keep : theme.soft);
      }
      it.from = [spot(under(it)), y2, s2];
      c.globalAlpha = 1;
    }
  });
  caption(c, small ? ask.replace("each term changes", "each changes") : ask, x, top + far(ROW.ask, size), theme.soft, note);

  // The law
  const S = 1.45 * size;
  const below = top + rows.length * deep;
  const base = below + far(LAW.line, size);
  caption(c, adds, x, below + far(LAW.ask, size), theme.soft, note);
  let from = x;
  if (rate) {
    const f = 0.74 * S;
    const dd = [across(c, [plain("d")], f), across(c, [plain("d"), letter("t")], f)];
    set(c, [plain("d")], x + 0.1 * S + (dd[1] - dd[0]) / 2, base - 0.42 * S, f, theme.ink);
    set(c, [plain("d"), letter("t")], x + 0.1 * S, base + 0.52 * S, f, theme.ink);
    polyline(c, [[x, base - 0.27 * S], [x + dd[1] + 0.2 * S, base - 0.27 * S]], theme.ink, max(1, 0.045 * S));
    from += dd[1] + 0.38 * S;
  }
  let at = set(c, quantity, from, base, S, keep);
  at = set(c, [plain(" = ")], at, base, S, theme.ink);
  const zero = at + 0.28 * S;
  c.textAlign = "center";
  if (kept) { // whole, or on its way back
    const s = share(age, ...GOES.heals);
    if (s < 1) for (const side of [-1, 1]) half(c, side, zero, base, S, theme.strong, 1 - s);
    else {
      c.font = `${S}px ${SERIF}`;
      c.fillStyle = theme.strong;
      c.fillText("0", zero, base);
    }
    const ring = between((age - GOES.heals[1] + 0.15) / 0.7, 0, 1);
    if (ring > 0 && ring < 1) {
      c.globalAlpha = 1 - ring;
      disc(c, zero, base - 0.33 * S, (0.45 + 0.9 * ring) * S, null, keep, 2);
      c.globalAlpha = 1;
    }
  } else if (age < COMES.cracks[1]) {
    const s = between((age - COMES.cracks[0]) / (COMES.cracks[1] - COMES.cracks[0]), 0, 1);
    const shake = age > 0.9 && !s ? 0.12 * S * sin(60 * age) * (age - 0.9) : 0;
    for (const side of [-1, 1]) half(c, side, zero + shake, base, S, theme.strong, s);
  }
  // What has fallen into it
  // What falls: what a term gives now, or, for a moment, what it gave before it was mended (`left`)
  const drops = columns.filter((it) => it.from && (it.guilty || (it.left && it.since < GOES.rises[1])));
  const right = small ? x + w : x + w - 6 * size;
  const texts = drops.map((it, i) => {
    const { minus, words, lands = words } = it.guilty ? it.change : it.left;
    return [...(minus ? [plain(i ? " − " : "−")] : i ? [plain(" + ")] : []), ...lands];
  });
  const need = texts.reduce((s, words) => s + across(c, words, S), 0);
  const into = min(S, (S * (right - at)) / max(need, 1));
  drops.forEach((it, i) => {
    const words = texts[i];
    const comes = it.there && it.guilty;
    const fall = comes ? share(it.since, ...COMES.falls) : 1 - share(it.there ? it.since : it.age, ...GOES.rises);
    const [x0, y0, s0] = it.from;
    const go = across(c, words, into);
    const big = s0 + (into - s0) * fall;
    c.globalAlpha = min(1, comes ? 4 * fall : 1.5 * fall);
    if (fall > 0) set(c, words, x0 + (at - x0) * fall, y0 + (base - y0) * fall - 0.5 * size * sin(PI * fall), big, broke, {});
    c.globalAlpha = 1;
    at += go * (comes ? 1 : fall);
  });
  const told = kept ? share(age, 1.3, 1.8) : share(age, COMES.falls[1], COMES.meets[1]);
  c.globalAlpha = told;
  { // beside the law if it fits there, smaller if need be, or in the line below
    const want = small ? 12 : 15;
    const wide = (px) => 0.53 * px * says.length;
    let [sx, sy] = [kept ? zero + 0.9 * S : max(at + 0.4 * S, x), base];
    let px = min(want, (want * (x + w - sx)) / wide(want));
    if (px < 0.75 * want && !bare) [sx, sy, px] = [x, base + 1.1 * S, min(want, (want * w) / wide(want))];
    if (px > 7.5) caption(c, says, sx, sy, kept ? keep : broke, px);
  }
  c.globalAlpha = 1;

  if (!bare && made) {
    const s = min(0.72 * size, (0.72 * size * w) / across(c, made, 0.72 * size));
    set(c, made, x, below + far(LAW.made, size), s, theme.soft);
  }
  return places;
}
