// A clock held at two heights at once, for demos/reference-frames.js: how far gravity lets its two readings drift apart, and what that leaves
// of the fringe when its two paths are joined again. After Zych, Costa, Pikovski and Brukner, Nature Communications 2, 505 (2011).

import { SANS, count, disc, pixels, polyline } from "../kit/draw.js";
import { axes, even } from "../kit/axes.js";

const C = 299792458; // m/s, exact
const HBAR = 6.62607015e-34 / (2 * Math.PI); // J s, exact
const U = 1.6605390689e-27; // kg
const LONGEST = 5; // seconds that it is held at most
/** What ticks: the frequency between its two levels in Hz, and its mass in atomic units. */
export const CLOCKS = {
  strontium: { name: "Strontium", hertz: 429228004229873, mass: 86.9089 }, // ¹S₀ to ³P₀ of ⁸⁷Sr
  helium: { name: "Helium", hertz: 192510702148720, mass: 4.0026 }, // 2³S₁ to 2¹S₀ of ⁴He
  thorium: { name: "Thorium nucleus", hertz: 2020407384335000, mass: 229.0318 }, // the isomer of ²²⁹Th
  caesium: { name: "Caesium", hertz: 9192631770, mass: 132.9055 }, // what a second is made of
};
const TURN = 2 * Math.PI;

/** The frequencies of `n` parts against the first one's: spread evenly between a half and one and a half, in an order that never repeats. */
export const rates = (n) => Array.from({ length: n }, (_, i) => (i ? 0.5 + ((i * (Math.sqrt(5) - 1)) / 2 + 0.5) % 1 : 1));

/**
 * ⟨the clock that was low|the clock that was high⟩, where `lead` is how many turns the first part's hand is ahead and `upper` the chance of
 * its upper level. Each part keeps its two energies, so each gives a sum of two phases, and the parts together the product.
 */
export function overlap(lead, { upper = 0.5, each = [1] } = {}) {
  let [re, im] = [1, 0];
  for (const r of each) {
    const angle = TURN * r * lead;
    const [a, b] = [1 - upper + upper * Math.cos(angle), upper * Math.sin(angle)];
    [re, im] = [re * a - im * b, re * b + im * a];
  }
  return { re, im };
}

export class HeldClock {
  t = 0;
  constructor(params) {
    this.#take(params);
  }
  /** Takes new settings where it stands, so that raising the clock shows at once what the same time does there. */
  set(params, changed) {
    if (changed.includes("part") || changed.includes("backend")) return false;
    this.#take(params);
    this.seek(this.t);
    return true;
  }
  #take({ tick, height, clocks, upper, gravity }) {
    const { hertz, mass } = CLOCKS[tick];
    this.each = rates(Math.round(clocks));
    this.upper = upper / 100;
    this.dilation = (gravity * height) / C ** 2; // how much faster the upper clock runs
    this.turns = hertz * this.dilation; // that its hand gains in a second
    this.whole = (mass * U * gravity * height) / HBAR / TURN; // turns a second of the whole atom's phase, in its lower level
    // Held for as long as shows a few turns of the hand, and no more.
    this.end = [LONGEST, 2, 1, 0.5, 0.2, 0.1, 0.05].find((s) => s * this.turns <= 6) ?? 0.02;
    this.curve = Array.from({ length: 401 }, (_, i) => this.contrast((this.end * i) / 400));
  }
  seek(t) {
    this.t = Math.min(Math.max(t, 0), this.end);
  }
  advance(by) {
    this.seek(this.t + by);
  }
  contrast(t) {
    const { re, im } = overlap(this.turns * t, this);
    return Math.hypot(re, im);
  }
  frame() {
    const { t, end, each, upper, dilation, turns, whole, curve } = this;
    const lead = turns * t;
    return { part: "clock", t, end, lead, ahead: dilation * t, turns, whole: whole * t, upper, each, overlap: overlap(lead, this), contrast: this.contrast(t), curve };
  }
}
/** The chance of coming out one way when the lab adds a phase of `x` turns, counted from where an atom in its lower level has its peak. */
export const chance = ({ re, im }, x) => (1 + re * Math.cos(TURN * x) + im * Math.sin(TURN * x)) / 2;

export const readings = ({ contrast, lead, ahead, whole, each }) => ({
  contrast, distinguishability: Math.sqrt(Math.max(1 - contrast ** 2, 0)), turnsAhead: lead, secondsAhead: ahead, ...(each.length === 1 ? { wholeAtomTurns: whole } : {}),
});

const UP = [..."⁰¹²³⁴⁵⁶⁷⁸⁹"];
const raised = (n) => (n < 0 ? "⁻" : "") + [...String(Math.abs(n))].map((d) => UP[d]).join("");
/** Three figures, as a plain number or with a power of ten. */
const figures = (v) => {
  if (v === 0) return "0";
  const e = Math.floor(Math.log10(Math.abs(v)));
  return e >= -2 && e < 4 ? String(+v.toPrecision(3)) : `${(v / 10 ** e).toFixed(2)} × 10${raised(e)}`;
};
const seconds = (v) => {
  if (v === 0) return "0 s";
  const [size, unit] = [[1e-15, "fs"], [1e-18, "as"], [1e-21, "zs"]].find(([s]) => v >= s) ?? [1e-24, "ys"];
  return `${figures(v / size)} ${unit}`;
};
const turned = (v) => (v > 0 && v < 0.995 ? `${figures(v)} of a turn` : `${figures(v)} turns`);
const long = (s) => (s < 120 ? `${figures(s)} s` : s < 7200 ? `${figures(s / 60)} minutes` : s < 172800 ? `${figures(s / 3600)} hours` : `${figures(s / 86400)} days`);
const share = (v) => (v > 0.9995 && v < 1 - 1e-12 ? "over 99.9%" : `${(100 * v).toFixed(1)}%`);

export function tell({ contrast, lead, ahead, turns, whole, each, upper }, { seen, tick, height }) {
  const many = each.length > 1;
  const still = upper === 0 || upper === 1;
  const mine = seen === "clock";
  const where = mine
    ? "The clock finds itself in one place, with one reading. It is the lab that is at two heights, and the lab's clock that shows two times."
    : "The lab finds the clock at two heights at once, and the upper one runs faster.";
  const turn = lead - Math.floor(lead);
  const story = turns === 0 ? "Without gravity both heights keep the same time, and nothing fades."
    : still ? `${where} But with all of it in one level nothing ticks. The fringe only moves, and stays as strong as it was.`
    : many ? `${where} It has ${count(each.length)} parts, each with a rate of its own. Their hands fan out, and the fringe is only as strong as they still agree.${each.length > 9 && contrast < 0.1 ? " So many rates hardly ever all meet again, so it stays away." : ""}`
    : `${where} ${lead < 0.02 ? "So far the two hands agree, and the fringe is whole."
      : lead < 0.4 ? "The hands drift apart, and the fringe fades."
      : turn >= 0.4 && turn <= 0.6 && Math.abs(upper - 0.5) > 0.005 ? "The hands point opposite ways, and the fringe is about as weak as it gets. But with more of it in one level than in the other, a look at the clock would tell the two places apart only in part, so some of the fringe stays."
      : turn >= 0.4 && turn <= 0.6 ? `The hands point opposite ways. A look at the ${mine ? "lab's " : ""}clock would tell the two places apart, and that is enough for the fringe to be gone, though nobody looked.`
      : turn > 0.6 ? "With only two levels the hand goes round and meets the other again, and the fringe comes back."
      : "The hands part once more."}`;
  const p = upper * (1 - upper);
  const first = turns && !many && !still ? 0.5 / turns : null;
  return {
    story,
    figure: [share(contrast), "contrast of the fringe"],
    bar: { value: contrast, mark: null },
    key: `Chance of coming out one way, against the phase that the lab adds.${many || still ? "" : " Thin lines: atoms found in the lower level, and dashed, in the upper one. Each has a whole fringe. Thick line: all of them."}`,
    rows: [
      ["The upper clock is ahead by", seconds(ahead)],
      ["Which its hand shows as", still ? null : turned(lead)],
      ["The phase of the whole atom", many ? null : `${figures(whole)} turns`],
      ["How well the clock tells its places apart", share(Math.sqrt(Math.max(1 - contrast ** 2, 0)))],
      [4 * p > 0.9999 ? "The fringe is first gone after" : "The fringe is first weakest after", first === null ? null : `${long(first)} at ${figures(height)} m`],
      [`For ${CLOCKS[tick].name.toLowerCase()} that takes`, first === null ? null : `${figures(first * height)} m × s`],
    ],
  };
}

export const notes = [
  ["The clock at two heights", "A clock that is higher by Δh runs faster by the share g Δh/c², about 10⁻¹⁵ for ten metres. So after a time T a clock of frequency f is f g Δh T/c² turns ahead of itself. With two levels, half in each, what is left of the fringe is |cos(π f g Δh T/c²)|. This is the proposal of Zych, Costa, Pikovski and Brukner, Nature Communications 2, 505 (2011). The moves up and down are taken to be alike on both paths, so only the holding counts. The hands turn far slower here than real ones, but how far apart they stand is to scale."],
  ["Is this quantum gravity?", "No, though it comes close. Gravity here is a fixed, weak field from general relativity, and only the clock is quantum. A lab in a rocket that pushes as hard as gravity would find the same fringe, so not even curved space is needed. What the fringe would show is that one clock can live through two amounts of time at once. Whether gravity itself can be in two states at once is a further question."],
  ["Two phases, one fringe", "The whole atom's phase turns some 10¹⁰ times faster than the hand, because it goes by all of the atom's mass. That only moves the fringe, and a potential without any slowing of time would do the same. The fading comes from the small difference in mass between the two levels, E/c². Each level by itself keeps a whole fringe, and the two slide out of step."],
  ["Fading for good", "With many parts, each at its own rate, the hands fan out and in practice never all meet again. Pikovski, Zych, Costa and Brukner, Nature Physics 11, 668 (2015), work this out for the heat in a whole object: a gram of it, a micrometre apart, would fade in about a millisecond. In principle it can all come back, and it was disputed whether this explains why large things look classical, since a lab that falls freely has no gravity to blame. The authors answer that what counts is a clock held against its fall, beside a lab that is held too."],
  ["The clock as a frame", "In the jump, A calls its own place zero. A clock can do the same with time: by its own account it shows one time, and the lab's clock shows two. As with the jump, that is another description of the same state. The fringe is something the lab measures, so it has to be the same in both. The picture goes by the readings of an ideal clock and swaps who is ahead. It does not work out the state of a whole lab."],
  ["What it would take", "Height times time has to reach 10.7 m × s for strontium's optical clock, and 23.8 for helium's line at 1557 nm, whose upper level lives for only 20 ms. Atoms have been in two places 54 cm apart for about a second, and for 70 s where the two places were very close together. So far the fading has only been imitated, with magnetic fields in place of gravity: Margalit and others, Science 349, 1205 (2015)."],
];

// --- Pictures -----------------------------------------------------------------------------------------------------------------
/** A clock face with a hand for each part, and the first one's way to the other clock's hand as a wedge. */
function face(c, theme, x, y, r, { base, each, lead, alpha = 1, hands }) {
  c.globalAlpha = alpha;
  disc(c, x, y, r, theme.paper, theme.strong, 2);
  for (let k = 0; k < 12; k++) {
    const [s, co] = [Math.sin((TURN * k) / 12), Math.cos((TURN * k) / 12)];
    polyline(c, [[x + s * r * 0.86, y - co * r * 0.86], [x + s * r * 0.95, y - co * r * 0.95]], theme.soft, 1);
  }
  const at = (turns, long) => [x + Math.sin(TURN * turns) * r * long, y - Math.cos(TURN * turns) * r * long];
  const turn = lead - Math.trunc(lead);
  if (Math.abs(turn) > 0.004 && each.length === 1 && hands) {
    c.beginPath();
    c.moveTo(x, y);
    c.arc(x, y, r * 0.6, TURN * (base - 0.25), TURN * (base + turn - 0.25), turn < 0);
    c.closePath();
    c.fillStyle = theme.veil(0.22);
    c.fill();
    polyline(c, [[x, y], at(base, 0.72)], theme.soft, 1.5, [3, 3]);
  }
  if (hands) {
    const shown = each.slice(0, 60);
    const wide = shown.length === 1 ? 3 : shown.length < 12 ? 2 : 1.2;
    c.lineCap = "round";
    for (const rate of shown) polyline(c, [[x, y], at(base + lead * rate, 0.74)], theme.strong, wide);
    c.lineCap = "butt";
  }
  disc(c, x, y, Math.max(r * 0.07, 2), theme.strong);
  c.globalAlpha = 1;
}

export function draw(c, { frame, params, w, h, theme, keep, room }) {
  const small = w < 620;
  const stacked = w < 1.2 * h;
  const pad = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 14 - room;
  const box = stacked ? { x: pad, y: 30, w: w - 2 * pad, h: (bottom - 30) * 0.5 } : { x: pad, y: 30, w: (w - 2 * pad) * 0.46, h: bottom - 30 };
  const right = stacked ? { x: pad, y: box.y + box.h + 34, w: w - 2 * pad } : { x: box.x + box.w + (small ? 22 : 56), y: 30 };
  right.w ??= w - pad - right.x;
  right.h = bottom - right.y;
  const mine = params.seen === "clock";
  const { each, lead, t, end, upper, contrast, curve, overlap: z } = frame;
  const hands = upper > 0 && upper < 1;

  // Two levels, and who is on them. Whoever is looking is in one place with one reading, and drawn solid.
  c.font = `13px ${SANS}`;
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.fillStyle = theme.soft;
  c.fillText(mine ? "Seen from the clock" : "Seen from the lab", box.x, box.y - 10);
  const r = Math.min(box.h * 0.19, box.w * 0.14, (box.h - 70) / 4.2, 62); // with room for a name under the upper one
  const [high, low] = [box.y + r + 12, box.y + box.h - r - 22];
  const [near, far] = [box.x + box.w * 0.24, box.x + box.w * (mine ? 0.64 : 0.68)];
  const base = 0.12 * t + 0.03; // the hands' common pace is only for the eye
  for (const y of [high, low]) polyline(c, [[box.x, y + r + 5], [box.x + box.w, y + r + 5]], y === low ? theme.rule : theme.line, 1);
  if (low - high > 2.4 * r + 40) polyline(c, [[far, high + r + 28], [far, low - 1.15 * r - 4]], theme.soft, 1.5, [4, 5]);
  // How far the two are apart.
  const arrow = box.x + box.w - (small ? 8 : 14);
  polyline(c, [[arrow, high + r + 5], [arrow, low + r + 5]], theme.rule, 1);
  for (const [y, s] of [[high + r + 5, 1], [low + r + 5, -1]]) polyline(c, [[arrow - 4, y + 6 * s], [arrow, y], [arrow + 4, y + 6 * s]], theme.rule, 1);
  c.textAlign = "right";
  c.fillStyle = theme.ink;
  c.fillText(`${+params.height.toPrecision(3)} m`, arrow - 8, (high + low) / 2 + 9);
  const lab = (x, y, alpha, ahead) => {
    c.globalAlpha = alpha;
    c.fillStyle = theme.well;
    c.fillRect(x - r * 1.22, y - r * 1.12, 2.44 * r, 2.24 * r);
    c.strokeStyle = theme.strong;
    c.lineWidth = 2;
    c.strokeRect(x - r * 1.22, y - r * 1.12, 2.44 * r, 2.24 * r);
    c.globalAlpha = 1;
    face(c, theme, x, y, r * 0.92, { base, each: ahead ? each : [1], lead: ahead, alpha, hands });
  };
  const ghost = 0.62;
  const name = (text, x, y) => {
    c.font = `600 13px ${SANS}`;
    c.textAlign = "center";
    c.fillStyle = theme.strong;
    c.fillText(text, x, y);
    c.font = `13px ${SANS}`;
  };
  if (mine) {
    // The clock was low: the lab is beside it. The clock was high: the lab is below, and its clock is behind.
    face(c, theme, near, high, r, { base, each: [1], lead: 0, hands });
    lab(far, high, ghost, 0);
    lab(far, low, ghost, -lead);
    name("clock", near, high + r + 21);
    name("lab", far, high + r + 23);
    name("lab", far, low + r + 23);
  } else {
    lab(near, low, 1, 0);
    face(c, theme, far, low, r, { base, each: [1], lead: 0, alpha: ghost, hands });
    face(c, theme, far, high, r, { base, each, lead, alpha: ghost, hands });
    name("lab", near, low + r + 21);
    name("clock", far, low + r + 21);
    name("clock", far, high + r + 21);
  }
  if (Math.abs(lead) > 0.004 && hands) {
    const short = r > 34 || !stacked;
    c.textAlign = "right";
    c.fillStyle = theme.soft;
    const y = mine ? low : high;
    c.fillText(`${mine ? "behind" : "ahead"} by`, far - r * (mine ? 1.22 : 1) - 10, y - 2);
    c.fillText(`${lead < 0.995 ? lead.toFixed(2) : +lead.toPrecision(3)} ${lead < 0.995 && short ? "of a turn" : "turns"}`, far - r * (mine ? 1.22 : 1) - 10, y + 15);
  }

  // The stripes that come out, and how strong they are as time goes on.
  const band = Math.min(right.h * 0.3, 96);
  c.textAlign = "left";
  c.fillStyle = theme.soft;
  c.fillText(right.w > 270 ? "The fringe, with the two paths joined now" : "The fringe right now", right.x, right.y - 10);
  const cells = 240;
  pixels(c, {
    width: cells, height: 1, at: [right.x, right.y, right.w, band], keep,
    fill: (out) => {
      for (let i = 0; i < cells; i++) {
        const glow = 0.03 + 0.87 * chance(z, ((i + 0.5) / cells - 0.5) * 4);
        for (let k = 0; k < 3; k++) out[4 * i + k] = theme.tone(k, glow);
        out[4 * i + 3] = 255;
      }
    },
  });
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(right.x, right.y, right.w, band);
  const plot = [right.x + 40, right.y + band + 34, right.w - 46, right.h - band - 34 - 34];
  const [px, py] = [(v) => plot[0] + (v / end) * plot[2], (v) => plot[1] + (1 - v) * plot[3]];
  c.fillStyle = theme.soft;
  c.fillText("Its contrast", right.x, plot[1] - 9);
  c.font = `12px ${SANS}`;
  axes(c, theme, plot, { bottom: { at: px, ticks: even(0, end), name: "Seconds held at two heights" }, left: { at: py, ticks: [[0, "0"], [0.5, "50%"], [1, "100%"]] } });
  const line = curve.map((v, i) => [px((end * i) / (curve.length - 1)), py(v)]);
  polyline(c, line, theme.rule, 1.5);
  const now = line.filter(([x]) => x < px(t));
  polyline(c, [...now, [px(t), py(contrast)]], theme.strong, 2.5);
  disc(c, px(t), py(contrast), 5, theme.strong, theme.paper, 1.5);
}

export function chart(c, { frame, w, h, theme }) {
  const { overlap: z, each, upper } = frame;
  const y = (v) => h - 4 - v * (h - 10);
  const curve = (f) => Array.from({ length: 181 }, (_, i) => [(i * w) / 180, y(f((i / 180 - 0.5) * 3))]);
  polyline(c, [[0, y(0.5)], [w, y(0.5)]], theme.line, 1);
  if (each.length === 1 && upper > 0 && upper < 1) {
    const turn = TURN * frame.lead;
    polyline(c, curve((x) => chance({ re: 1, im: 0 }, x)), theme.soft, 1);
    polyline(c, curve((x) => chance({ re: Math.cos(turn), im: Math.sin(turn) }, x)), theme.soft, 1, [4, 4]);
  }
  polyline(c, curve((x) => chance(z, x)), theme.strong, 2.5);
  polyline(c, [[0, h - 2], [w, h - 2]], theme.rule, 1);
}
