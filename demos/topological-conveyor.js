// Topological conveyor: drive a lattice round a loop, and its filled band moves along by whole cells. A game about Thouless's pump, by ChatGPT Dot.
// The physics is js/rice-mele.js. docs/topological-conveyor.md says what it solves and how it was checked.

import { Pump, berryIndex, minimumGap } from "../js/rice-mele.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, polyline, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { HOPPING } from "./parts/units.js";

const { PI, abs, ceil, cos, floor, max, min, sin, sqrt } = Math;

// --- the game -------------------------------------------------------------------------------------------------------------------------
/** What to deliver, and with what: the greatest contrast and stagger, the range of the offset, and the time for all cycles together. */
export const MISSIONS = [
  { name: "First delivery", brief: "Move one particle past each cell boundary, forward, and leave almost nothing in the upper band.",
    target: 1, cycles: 1, tolerance: 0.08, maxLoss: 0.025, contrast: 0.65, stagger: 1.15, bias: [0, 1.4], deadline: 18,
    initial: { contrast: 0.25, stagger: 0.45, bias: 0, duration: 5, direction: "forward" } },
  { name: "Return express", brief: "Bring one back, with a weaker lattice and less time.",
    target: -1, cycles: 1, tolerance: 0.1, maxLoss: 0.035, contrast: 0.45, stagger: 0.7, bias: [0, 0.9], deadline: 12,
    initial: { contrast: 0.22, stagger: 0.35, bias: 0, duration: 6, direction: "forward" } },
  { name: "Two-cell crossing", brief: "The ground under the lattice adds an offset of 0.35 that you cannot change. Move two particles forward, in two cycles.",
    target: 2, cycles: 2, tolerance: 0.1, maxLoss: 0.025, contrast: 0.45, stagger: 0.8, bias: [0.35, 0.35], deadline: 40,
    initial: { contrast: 0.22, stagger: 0.42, bias: 0.35, duration: 8, direction: "forward" } },
];
const missionOf = (p) => MISSIONS[p.mission];
const free = (p) => p.limits === "off";
/** How finely a run has to be worked out to count. */
export const USUAL = { momenta: 80, dt: 0.025 };
export const counts = (p) => !free(p) && p.momenta >= USUAL.momenta && p.dt <= USUAL.dt;
export const cyclesOf = (p) => (free(p) ? p.cycles : missionOf(p).cycles);

/** Whether a finished run is a delivery, and what it is worth: up to 100 points more for time to spare, and 50 each for being on target and for a quiet upper band. */
export function evaluate(p, { q, excitation }) {
  const m = missionOf(p);
  const [error, time] = [abs(q - m.target), p.duration * m.cycles];
  const checks = { charge: error <= m.tolerance, loss: excitation <= m.maxLoss, deadline: time <= m.deadline + 1e-8 };
  const won = Object.values(checks).every(Boolean);
  const spare = (part, whole) => max(0, 1 - part / whole);
  return { won, checks, error, score: won ? Math.round(100 + 100 * spare(time, m.deadline) + 50 * spare(error, m.tolerance) + 50 * spare(excitation, m.maxLoss)) : 0 };
}

const KEPT = 200; // states that a run keeps on its way, to go back to
const DRAWN = 400; // points of the curve
/** A run of the pump that can be anywhere in its time. The steps lie on a grid that starts at 0, so what comes out never depends on the frames. */
export class Conveyor {
  records = {};
  attempts = {};
  constructor(params) {
    this.set(params);
  }
  set(params) {
    this.params = params;
    const { contrast: delta, stagger: Delta, bias, duration, momenta: nk, dt } = params;
    const pump = (this.pump = new Pump({ delta, Delta, bias, duration, direction: params.direction === "reverse" ? -1 : 1, cycles: cyclesOf(params), nk, dt }));
    this.end = pump.end;
    const steps = ceil(this.end / dt);
    Object.assign(this, { m: 0, every: ceil(steps / KEPT), stride: ceil(steps / DRAWN), kept: [], curve: [0], gap: minimumGap(pump.p), index: berryIndex(pump.p) });
    this.kept.push(this.#state());
    this.restart();
    return true;
  }
  #state() {
    const { t, q, spins } = this.pump;
    return { t, q, spins: spins.slice() }; // a step makes new spins and leaves these alone
  }
  /** Steps on, or goes back to a state that it kept and steps on from there. */
  #to(t) {
    const { pump, params: { dt }, every, stride, kept, curve } = this;
    const goal = floor(t / dt + 1e-9);
    if (goal < this.m) {
      const k = floor(goal / every);
      Object.assign(pump, kept[k], { spins: kept[k].spins.slice() });
      this.m = k * every;
    }
    while (this.m < goal) {
      pump.step(dt);
      pump.t = ++this.m * dt;
      if (this.m % every === 0) kept[this.m / every] ??= this.#state();
      if (this.m % stride === 0) curve[this.m / stride] ??= pump.q;
    }
    this.t = t;
  }
  /** Back to the start with these settings. What plays from here is a trial, until `launch`. */
  restart() {
    this.#to(0);
    this.scored = false;
    this.result = null;
  }
  launch() {
    this.restart();
    this.scored = true;
    const { mission } = this.params;
    this.attempts[mission] = (this.attempts[mission] ?? 0) + 1;
  }
  advance(by) {
    this.#to(min(this.end, this.t + by));
    if (!this.scored || this.t < this.end) return;
    this.scored = false;
    if (!counts(this.params)) return;
    const { params: { mission }, records } = this;
    this.result = evaluate(this.params, this.frame()); // of the very end, which may lie between two steps
    if (this.result.won) records[mission] = max(records[mission] ?? 0, this.result.score);
  }
  /** Going to a time is a look, never a delivery. */
  seek(t) {
    this.scored = false;
    this.#to(min(max(t, 0), this.end));
  }
  frame() {
    const { pump, t, end, params: { dt, mission }, stride, curve, gap, index, scored, result } = this;
    const rest = t - this.m * dt;
    const was = { t: pump.t, q: pump.q, spins: pump.spins.slice() };
    if (rest > 1e-12) pump.step(rest);
    const { q, theta, excitation, subA, current, normError } = pump.frame();
    Object.assign(pump, was);
    const passed = curve.slice(0, floor(this.m / stride) + 1).map((v, i) => [i * stride * dt, v]);
    return {
      t, end, q, theta, excitation, subA, current, normError, gap, index, scored, result, curve: [...passed, [t, q]],
      finished: t >= end, records: { ...this.records }, attempts: this.attempts[mission] ?? 0,
    };
  }
}

// --- the picture -----------------------------------------------------------------------------------------------------------------------
const CELLS = 6;
function draw(c, { frame: f, params: p, w, h, theme, room }) {
  const m = missionOf(p);
  const narrow = w < 570;
  const gutter = narrow ? 14 : min(48, 0.04 * w);
  const bottom = max(118, h - room - (room ? (narrow ? 64 : 10) : 8)); // on a phone the buttons take two rows
  const short = bottom < 235;
  const [left, right] = [gutter, w - gutter];
  const small = `${narrow || short ? 11 : 13}px ${SANS}`;
  const say = (text, x, y, align = "left", style = theme.soft) => {
    c.textAlign = align;
    c.fillStyle = style;
    c.fillText(text, x, y);
  };
  c.textBaseline = "middle";
  c.font = `${narrow ? 12 : 14}px ${SANS}`;
  if (!short) { // in a small frame there is no height for this row, and the page around it says the same
    say(`${p.mission + 1}  ${m.name}`, left, 16, "left", theme.ink);
    say(f.finished ? (f.result ? (f.result.won ? "Delivered" : "Not delivered") : "End of the run") : f.scored ? "On its way" : f.t === 0 ? "Ready" : "Trial run", right, 16, "right");
  }
  c.font = small;

  // The lattice: how easy the hops are, how high each site lies, and how full it is.
  const head = short ? 4 : 30;
  const tall = min(max(0.27 * bottom, 40), 130);
  const cy = head + tall / 2;
  const s = (right - left) / (2 * CELLS);
  const r = min(0.32 * s, 0.24 * tall, 18);
  const swing = p.contrast * cos(f.theta);
  const lift = ((p.stagger * sin(f.theta) + p.bias) / max(p.stagger + abs(p.bias), 1.2)) * (tall / 2 - r - 2);
  const site = (i) => [left + (i + 0.5) * s, i % 2 ? cy + lift : cy - lift];
  const thick = narrow || short ? 3 : 4.5;
  for (let i = -1; i < 2 * CELLS; i++) polyline(c, [i < 0 ? [left, cy] : site(i), i + 1 < 2 * CELLS ? site(i + 1) : [right, cy]], theme.rule, max(0.5, thick * (i % 2 ? 1 - swing : 1 + swing)));
  for (let i = 0; i < 2 * CELLS; i++) {
    const [x, y] = site(i);
    disc(c, x, y, r, theme.paper, theme.soft, 1.5);
    disc(c, x, y, max(0.1, (r - 2) * sqrt(i % 2 ? 1 - f.subA : f.subA)), theme.strong);
  }
  if (!short) for (const i of [0, 1]) say("AB"[i], site(i)[0], site(i)[1] + r + 11, "center");

  // The loop that the lattice is driven round, about the place where the gap closes.
  const top = head + tall + (short ? 6 : 40);
  const middle = (top + bottom - (short ? 0 : 10)) / 2;
  const high = bottom - top - (short ? 0 : 10);
  const wide = min(0.38 * (right - left), 1.5 * high);
  const cx = left + wide / 2;
  const k = min((wide / 2 - (narrow || short ? 6 : 40)) / max(2 * p.contrast, 0.8), (high / 2 - (narrow || short ? 6 : 20)) / max(p.stagger + abs(p.bias), 0.8));
  const at = (a) => [cx + 2 * p.contrast * cos(a) * k, middle - (p.stagger * sin(a) + p.bias) * k];
  polyline(c, [[left, middle], [left + wide, middle]], theme.line, 1);
  polyline(c, [[cx, middle - high / 2], [cx, middle + high / 2]], theme.line, 1);
  polyline(c, Array.from({ length: 121 }, (_, i) => at((i * PI) / 60)), theme.soft, 2);
  for (const d of [-1, 1]) polyline(c, [[cx - 4, middle - 4 * d], [cx + 4, middle + 4 * d]], theme.strong, 1.75);
  disc(c, ...at(f.theta), narrow || short ? 4 : 5.5, theme.strong);
  if (!short) {
    say(narrow ? "Loop of the lattice" : "Loop of the lattice. The gap closes at the cross", left, top - 14);
    if (!narrow) {
      say("v − w", left + wide, middle + 12, "right");
      say("Δ sin θ + b", cx + 8, middle - high / 2 + 7);
    }
  }

  // What has been carried so far, and where it should end up.
  const from = left + wide + (narrow ? 34 : 64);
  const foot = bottom - (short ? 12 : 16);
  const qs = f.curve.map(([, q]) => q);
  const [most, least] = [max(0.15, m.target + 0.25, max(...qs) + 0.1), min(-0.15, m.target - 0.25, min(...qs) - 0.1)];
  const x = (t) => from + (t / f.end) * (right - from);
  const y = (q) => foot - ((q - least) / (most - least)) * (foot - top);
  c.fillStyle = theme.veil(0.13);
  c.fillRect(from, y(m.target + m.tolerance), right - from, y(m.target - m.tolerance) - y(m.target + m.tolerance));
  polyline(c, [[from, y(0)], [right, y(0)]], theme.rule, 1);
  polyline(c, [[from, y(m.target)], [right, y(m.target)]], theme.soft, 1, [4, 4]);
  say("0", from - 7, y(0), "right");
  say(signed(m.target, 0, "+"), from - 7, y(m.target), "right");
  polyline(c, f.curve.map(([t, q]) => [x(t), y(q)]), theme.strong, 2.5);
  disc(c, x(f.t), y(f.q), narrow || short ? 3 : 4, theme.strong);
  if (!short) say(narrow ? "Particles carried" : "Particles carried past a cell boundary", from, top - 14);
  say(`${f.t.toFixed(1)} of ${f.end.toFixed(1)} ħ/J`, right, foot + (short ? 8 : 11), "right");
}

// --- what it says -----------------------------------------------------------------------------------------------------------------------
const share = (v) => `${(100 * max(v, 0)).toFixed(2)}%`;
const two = (v) => v.toFixed(2);
const whole = (index) => signed(Math.round(index), 0, Math.round(index) > 0 ? "+" : "");
/** What to expect of a loop before it has been driven. */
function advice(p, { index, gap }) {
  if (index === null) return "The loop runs through the point where the gap closes, so nothing protects what is carried.";
  if (abs(index) < 0.5) return "The loop misses the point where the gap closes, so a slow cycle carries nothing.";
  if (!free(p) && index * missionOf(p).target < 0) return "The loop goes round the wrong way for this delivery.";
  return gap < 0.65 ? "The gap gets narrow on the way. Take more time, or make the loop larger." : "The loop goes round the point where the gap closes, and the gap stays open. What is left to find is the time it takes.";
}
function ending(p, f) {
  const m = missionOf(p);
  const carried = `This run carried ${signed(f.q, 3, "+")} and left ${share(f.excitation)} in the upper band.`;
  if (free(p)) return `${carried} Outside the assignment's limits nothing is scored.`;
  if (!counts(p)) return `${carried} It was worked out more coarsely than usual, so it does not count.`;
  const { won, checks, error, score } = f.result ?? evaluate(p, f);
  if (won) return f.result ? `Delivered, for ${score} points. ${Object.keys(f.records).length === MISSIONS.length ? "That is all three. Less time earns more points." : p.mission + 1 < MISSIONS.length ? "The next assignment is open." : "Less time earns more points."}` : `${carried} That is good enough. Press Deliver to make it count.`;
  const why = [
    checks.charge ? null : `it is ${two(error)} off the target, and ${two(m.tolerance)} is allowed`,
    checks.loss ? null : `${share(f.excitation)} is in the upper band, and ${share(m.maxLoss)} is allowed`,
    checks.deadline ? null : "it took too long",
  ].filter(Boolean).join("; ");
  return `${f.result ? "Not delivered" : "Not good enough yet"}: ${why}. Change the loop, its direction or its time, and run it again.`;
}

const now = (key) => (p) => {
  if (free(p)) return WIDE[key];
  const m = missionOf(p);
  return { contrast: [0.1, m.contrast], stagger: [0.2, m.stagger], bias: m.bias, duration: [2, m.deadline / m.cycles] }[key];
};
const WIDE = { contrast: [0.02, 1], stagger: [0.05, 3], bias: [-3, 3], duration: [0.5, 60] };
const slider = (key, label, step, more) => range(label, [...WIDE[key], step], MISSIONS[0].initial[key], { text: two, limits: now(key), ...more });

export default define({
  name: "topological-conveyor",
  title: "Topological conveyor",
  line: "Deliver whole particles by driving a lattice round the point where its gap closes.",
  kind: "games",
  thumb: { params: { contrast: 0.55, stagger: 1, duration: 16 }, from: 0, to: (p, end) => end, seconds: 5, hold: 1 },
  params: {
    mission: choice("Assignment", MISSIONS.map((m, i) => [i, `${i + 1}  ${m.name}`]), 0, { whole: true, brings: (i) => MISSIONS[i].initial }),
    contrast: slider("contrast", "Bond contrast δ", 0.01, { of: "energy", text: (v) => `${two(v)} $J$`, note: "How far the hops rise above $J$ and fall below it. At 0.25 the hops inside a cell go between 1.25 and 0.75 times $J$ in each cycle." }),
    stagger: slider("stagger", "Onsite staggering Δ", 0.01, { of: "energy", text: (v) => `${two(v)} $J$`, note: "How far the two sites of a cell go up and down against each other. At 0.45 one is 0.9 $J$ above the other a quarter of the way round, and as far below it at three quarters." }),
    bias: slider("bias", "Static offset $b$", 0.01, { of: "energy", text: (v) => `${signed(v, 2)} $J$`, fixed: (p) => !free(p) && missionOf(p).bias[0] === missionOf(p).bias[1], note: "A difference between the two sites that stays all the time. It moves the whole loop up or down. With Δ at 0.45 and $b$ at 1, say, the loop misses the point where the gap closes, and next to nothing is carried." }),
    duration: slider("duration", "Time for a cycle", 0.5, { of: "time", text: (v) => `$${v.toFixed(1)}\\,\\hbar/J$` }),
    direction: choice("Way round the loop", [["forward", "Forward"], ["reverse", "Reverse"]], "forward"),
    limits: choice("Limits of the assignment", [["on", "Keep to them"], ["off", "Leave them"]], "on", { advanced: true, note: "Without them the settings have wider ranges and there is no deadline, but nothing is scored." }),
    cycles: range("Cycles", [1, 6, 1], 1, { advanced: true, whole: true, when: free, note: "How many times it goes round the loop." }),
    momenta: choice("Momenta in the band", [20, 40, 80, 160, 320].map((n) => [n, String(n)]), USUAL.momenta, { advanced: true, whole: true, note: "Fewer are quicker and less exact. A delivery counts with 80 or more." }),
    dt: choice("Time step, in $\\hbar/J$", [0.1, 0.05, 0.025, 0.0125].map((v) => [v, String(v)]), USUAL.dt, { advanced: true, whole: true, note: "A delivery counts with 0.025 or less." }),
  },
  shape: "tall",
  units: { ...HOPPING, also: ["rate"] },
  clock: { unit: "$\\hbar/J$", real: { unit: "$\\hbar/J$", of: "time", per: () => 1 }, step: 0.25, most: 5, rest: null, pace: (p, { end }) => end / (cyclesOf(p) === 1 ? 4.2 : 6.5) },
  still: (p) => 0.6 * p.duration * cyclesOf(p),
  print: (p) => p.duration * cyclesOf(p),
  scrub: { label: "Look back at", step: 0.05, text: (t, _, say) => say(t, "time", `$${two(t)}\\,\\hbar/J$`) },
  backends: ["js"], // its matrices are its own
  simulate: (p) => new Conveyor(p),
  again: { label: "Try it", act: "restart", play: true },
  buttons: [
    { label: "Deliver", act: "launch", main: true, play: true },
    { label: "Next assignment", set: (p) => ({ mission: min(p.mission + 1, MISSIONS.length - 1) }), off: (f, p) => !(p.mission in f.records) || p.mission === MISSIONS.length - 1 },
  ],
  readings: ({ q, theta, excitation, subA, current, index, gap, normError, result }) => ({ carried: q, excitation, onA: subA, current, theta, index: index === null ? null : Math.round(index), gap, normError, won: Number(Boolean(result?.won)) }),
  pictures: { stage: canvas(draw, { numbers: true, label: "A row of twelve sites in six cells, with how full each is and how strongly neighbours are linked. Below it the loop that the lattice is driven round, and how much has been carried against time, with the target." }) },
  words: [
    "Drive the lattice once round the point where its gap closes, slowly enough, and a filled band moves along by exactly one particle for each cell. Deliver before the deadline, without lifting the band into the one above.",
    STORY,
    "Each disc shows how much of the band is on that site. A thick line is an easy hop, and a higher site costs more energy.",
  ],
  tell: (f, p, say) => {
    const m = missionOf(p);
    const record = f.records[p.mission];
    return {
      story: f.finished ? ending(p, f) : `${m.brief} ${advice(p, f)}`,
      figure: [signed(f.q, 3, "+"), "carried past each cell boundary"],
      rows: [
        ["To deliver", `${signed(m.target, 0, "+")}, within ${two(m.tolerance)}`],
        ["In the upper band", share(f.excitation)],
        ["Allowed there at the end", free(p) ? "no limit" : share(m.maxLoss)],
        ["Time in all", `${say(f.end, "time", `$${f.end.toFixed(1)}\\,\\hbar/J$`)}${free(p) ? "" : `, at most ${say(m.deadline, "time", `$${m.deadline}\\,\\hbar/J$`)}`}`],
        ["Band index", f.index === null ? "none, as the gap closes" : whole(f.index)],
        ["Smallest gap", say(f.gap, "energy", `${f.gap.toFixed(3)} $J$`)],
        ["On the A sites", share(f.subA)],
        ["Current", say(f.current, "rate", `${signed(f.current, 3, "+")} $J/\\hbar$`)],
        ["Best score", record === undefined ? "not delivered yet" : String(record)],
        ["Assignments done", `${Object.keys(f.records).length} of ${MISSIONS.length}`],
        ["Attempts", String(f.attempts)],
      ],
    };
  },
  notes: [
    ["What is computed", "The Rice–Mele model: two sites in each cell, hops $v = J + \\delta \\cos \\theta$ inside a cell and $w = J - \\delta \\cos \\theta$ between cells, and energies $\\pm(\\Delta \\sin \\theta + b)$ on the sites, while θ goes once round in each cycle. For each momentum the state that starts in the lower band is followed through time. What is carried is the current added up over time, and not the band index."],
    ["The band index", "It is worked out separately, from how the states of the lower band turn over all momenta and one whole loop. It is a whole number as long as the gap stays open, and an infinitely slow cycle would carry just that many particles. A fast one, or one past a narrow gap, does not keep to it."],
    ["What is only drawn", "The row of sites stands for a lattice without ends. It shows averages over the filled band and no single particle on its way."],
    ["What is left out", "Edges, disorder, losses, a band that is only partly filled, and forces between the particles."],
    ["The score", "100 points for a delivery, up to 100 more for time to spare, and up to 50 each for being close to the target and for an empty upper band. It is a rule of this game and nothing that one could measure."],
  ],
});
