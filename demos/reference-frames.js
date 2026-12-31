// Two particles and a laboratory, described from the lab, then from one particle, then from the other. The state is only relabelled.
// Its other part is a clock that lives through two amounts of time at once: parts/clock-schemes.js and parts/clock-picture.js.

import { qm } from "./kit/qm.js";
import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, pixels, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { chart as fringe, draw as drawClock } from "./parts/clock-picture.js";
import { CLOCKS, ClockRun, readings as readClock, tell as tellClock } from "./parts/clock-schemes.js";

const GRID = { n: 160, length: 20 }; // of the state itself, on which every number is worked out
const VIEW = 6; // half the width of the pictures
const APART = 2.4; // from A to B where they keep together, and from the lab to B
const SAMPLES = 3000; // measurements of the distance made in each frame
export const BINS = 60;

/** The lumps of the state as the lab gives it: where A and B are, and with what amplitude. */
export function lumps({ state, separation, phase }) {
  const [half, turn] = [separation / 2, (phase * Math.PI) / 180];
  const other = [Math.cos(turn), Math.sin(turn)];
  if (state === "split") return [{ a: -half, b: APART, z: [1, 0] }, { a: half, b: APART, z: other }];
  if (state === "together") return [{ a: -half, b: APART - half, z: [1, 0] }, { a: half, b: APART + half, z: other }];
  return [-half, half].flatMap((a, i) => [-0.3, 0.9].map((d) => ({ a, b: APART + d, z: i ? other : [1, 0] })));
}
/** Where a point of the lab's plane (x_A, x_B) goes, a share s of the way through the jump that takes it to (x_B − x_A, −x_A). */
export function carry([a, b], s) {
  // The jump is a third of a turn in skewed axes: three of them make a whole one. So a share of it is a share of that turn.
  const angle = (2 * Math.PI * s) / 3;
  const [c, k] = [Math.cos(angle), Math.sin(angle) / (Math.sqrt(3) / 2)];
  return [c * a + k * (-a + b + a / 2), c * b + k * (-a + b / 2)];
}
/** Rests at each frame, and moves between them. */
export const eased = (t) => {
  const whole = Math.floor(t);
  const s = Math.min(Math.max((t - whole - 0.45) / 0.55, 0), 1);
  return whole + s * s * (3 - 2 * s);
};

export class Frames {
  t = 0;
  end = 3;
  constructor(params, { random = Math.random } = {}) {
    const { n, length } = GRID;
    this.grid = qm.Grid.periodic({ n, length });
    this.sharp = [params.sharp, params.wide];
    this.samples = Math.round(params.samples ?? SAMPLES);
    this.lumps = lumps(params);
    const g2 = qm.Grid2D.periodic({ n, length });
    const psi = { re: new Float64Array(n * n), im: new Float64Array(n * n) };
    for (const { a, b, z } of this.lumps) {
      const p = g2.product(qm.packets.freeGaussian({ sigma0: this.sharp[0], x0: a }).psi(this.grid.x), qm.packets.freeGaussian({ sigma0: this.sharp[1], x0: b }).psi(this.grid.x));
      for (let q = 0; q < n * n; q++) {
        psi.re[q] += z[0] * p.re[q];
        psi.im[q] += z[1] * p.re[q];
      }
    }
    // From the lab, from A, from B. Each is the library's change of frame applied to the one before.
    this.states = [g2.normalize(psi)];
    for (let i = 0; i < 2; i++) this.states.push(qm.frames.change(this.states[i]));
    this.terms = this.states.map((s) => 1 / qm.frames.purity(s));
    this.size = 1 / Math.sqrt(this.lumps.reduce((s, { z }) => s + z[0] ** 2 + z[1] ** 2, 0));
    // How far B is from A, measured over and over by the lab, and as often by A for itself.
    this.distance = [0, 1].map((i) => this.#measure(this.states[i], i ? (b) => b : (a, b) => b - a, random));
    const exact = new Float64Array(n);
    const [re, im] = [this.states[0].re, this.states[0].im];
    for (let i = 0, q = 0; i < n; i++) for (let j = 0; j < n; j++, q++) exact[(j - i + n / 2 + n) % n] += (re[q] ** 2 + im[q] ** 2) * g2.dA;
    this.exact = exact;
  }
  #measure({ re, im }, distance, random) {
    const { n } = GRID;
    const sums = new Float64Array(n * n);
    let total = 0;
    for (let q = 0; q < n * n; q++) sums[q] = total += re[q] ** 2 + im[q] ** 2;
    const bins = new Array(BINS).fill(0);
    let [mean, square] = [0, 0];
    for (let k = 0; k < this.samples; k++) {
      const u = random() * total;
      let [lo, hi] = [0, n * n - 1];
      while (lo < hi) {
        const mid = (lo + hi) >> 1;
        if (sums[mid] < u) lo = mid + 1;
        else hi = mid;
      }
      const at = distance(this.grid.x[Math.floor(lo / n)], this.grid.x[lo % n]) + (random() - 0.5) * this.grid.dx;
      mean += at / this.samples;
      square += (at * at) / this.samples;
      const bin = Math.floor(((at + VIEW) / (2 * VIEW)) * BINS);
      if (bin >= 0 && bin < BINS) bins[bin]++;
    }
    return { bins, mean, spread: Math.sqrt(square - mean * mean) };
  }
  seek(t) {
    this.t = Math.min(Math.max(t, 0), this.end);
  }
  advance(by) {
    this.seek(this.t + by);
  }
  frame() {
    const s = eased(this.t);
    const { lumps, sharp, size, terms, distance, exact, grid } = this;
    return { s, at: Math.round(s) % 3, resting: Math.abs(s - Math.round(s)) < 1e-9, lumps, sharp, size, terms, distance, exact: { x: grid.x, dx: grid.dx, p: exact } };
  }
}

const WHO = ["the lab", "A", "B"];
const AXES = [["A", "B"], ["B", "lab"], ["lab", "A"]];
const jump = (p) => p.part !== "clock";
const clock = (p) => p.part === "clock";
const is = (...schemes) => (p) => clock(p) && schemes.includes(p.scheme);
const jumped = ({ at, terms, distance }) => ({ frame: at, schmidtLab: terms[0], schmidtA: terms[1], schmidtB: terms[2], distanceLab: distance[0].mean, distanceA: distance[1].mean });
const metres = (v) => v.toFixed(2).replace("-", "−");

export default define({
  name: "reference-frames",
  title: "Reference frames",
  line: "Seen from a particle in two places, the laboratory is what is in two places.",
  thumb: { from: 0, to: 3, seconds: 8, fade: 0, width: 520 },
  params: {
    part: choice("What to look at", [["jump", "Whose place is zero"], ["clock", "One clock, two times"]], "jump"),
    state: choice("The state, as the lab puts it", [["split", "A in two places"], ["together", "A and B two places, together"], ["both", "Each in two places"]], "split", { when: jump }),
    separation: range("Between the two places", [1, 4, 0.1], 3, { when: jump, text: (v) => v.toFixed(1) }),
    phase: range("Phase between them", [0, 360, 5], 120, { when: jump, text: (v) => `${Math.round(v)}°` }),
    sharp: range("Spread of A round each place", [0.12, 0.5, 0.01], 0.13, { when: jump, text: (v) => v.toFixed(2) }),
    wide: range("Spread of B round each place", [0.12, 0.5, 0.01], 0.3, { when: jump, text: (v) => v.toFixed(2) }),
    samples: range("Measurements of the distance, by each", [100, 100000, 100], SAMPLES, { when: jump, advanced: true, whole: true, log: true, text: count }),
    scheme: choice("How", [["held", "Held at two heights"], ["falling", "Falling"], ["twin", "Twins"], ["three", "In three places"], ["photon", "A photon"], ["ion", "A squeezed ion"]], "held", { when: clock }),
    seen: choice("Seen from", [["lab", "The lab"], ["clock", "The clock"]], "lab", { when: is("held", "falling"), look: true }),
    tick: choice("What ticks", Object.entries(CLOCKS).map(([id, { name }]) => [id, name]), "strontium", { when: is("held", "falling") }),
    height: range("From one height to the other", [0.1, 100, 0.1], 10, { when: is("held"), log: true, exact: true, unit: "m", text: (v) => `${+v.toPrecision(3)} m` }),
    clocks: range("Ticking parts in it", [1, 1000, 1], 1, { when: is("held"), whole: true, log: true, text: count }),
    start: range("The clock is started after", [0, 2, 0.01], 0.4, { when: is("falling"), text: (v) => `${v.toFixed(2)} s` }),
    gap: range("From one path to the other", [0.01, 1, 0.01], 0.1, { when: is("falling"), log: true, text: (v) => (v < 0.995 ? `${Math.round(100 * v)} cm` : "1 m") }),
    route: choice("Who travels", [["one", "One twin"], ["both", "Both, in turn"]], "one", { when: is("twin") }),
    kick: range("Kick, in steps of two photons", [10, 3000, 10], 1200, { when: is("twin"), log: true, whole: true, text: count }),
    leg: range("Time out, and the same back", [0.05, 1, 0.005], 0.325, { when: is("twin"), text: (v) => `${Math.round(1000 * v)} ms` }),
    apart: range("From each place to the next", [0.1, 10, 0.1], 1, { when: is("three"), log: true, text: (v) => `${+v.toPrecision(2)} km` }),
    fibre: range("Length of each fibre", [1000, 40000, 100], 20000, { when: is("photon"), log: true, text: (v) => `${count(Math.round(v))} km` }),
    rise: range("One fibre above the other", [10, 10000, 10], 1000, { when: is("photon"), log: true, text: (v) => `${count(Math.round(v))} m` }),
    pulse: range("Width of the pulse", [2, 20, 0.5], 5, { when: is("photon"), text: (v) => `${+v.toFixed(1)} fs` }),
    squeeze: range("Squeezing", [0, 3, 0.02], 2.26, { when: is("ion"), text: (v) => v.toFixed(2) }),
    trap: range("The trap turns it", [1, 50, 1], 20, { when: is("ion"), text: (v) => `${Math.round(v)} million times a second` }),
    upper: range("Share in the upper level", [0, 100, 1], 50, { when: is("held"), advanced: true, text: (v) => `${Math.round(v)}%`, note: "Half in each level is a hand that is as sharp as two levels allow. All in one level is no clock at all." }),
    gravity: range("Gravity", [0, 25, 0.01], 9.81, { when: is("held"), advanced: true, exact: true, unit: "m/s²", text: (v) => `${v.toFixed(2)} m/s²`, note: "9.81 on Earth, 1.62 on the Moon. A rocket that pushes this hard does the same." }),
  },
  clock: { unit: "jumps or seconds", end: 3, rest: 0, pace: (p, run) => (clock(p) ? run.end / 16 : 0.3) },
  still: 1.2,
  scrub: { label: "How far along", step: 0.001, text: (t, p) => (clock(p) ? `after ${t < 1 ? `${Math.round(1000 * t)} ms` : `${+t.toPrecision(3)} s`}` : `${WHO[Math.round(eased(t)) % 3]}'s view`) },
  simulate: (p, { random }) => (clock(p) ? new ClockRun(p) : new Frames(p, { random })),
  readings: (frame) => (frame.part === "clock" ? readClock(frame) : jumped(frame)),

  pictures: {
    stage: canvas((c, state) => (state.frame.part === "clock" ? drawClock : draw)(c, state), { label: "On the left the joint wavefunction of the two bodies being described. On the right the same three bodies on a line, seen from the lab, from A and from B. Or one clock on two paths through space and time, painted in the colours of its phase, with the fringe that comes out and how strong that is over time." }),
    chart: canvas((c, state) => (state.frame.part === "clock" ? fringe : chart)(c, state), { label: "Distance from A to B, measured in the lab and measured by A. Or the fringe that the one clock on two paths gives" }),
  },

  words: [STORY, "Only distances between bodies mean anything here, so A may call itself the origin just as well as the lab may. If A is in two places for the lab, then the lab is in two places for A.", "A clock is a frame for time. One clock on two paths at once can live through two amounts of time, because gravity slows the lower one, or speed the faster one. Six published ways of doing that are here, each with its numbers."],
  tell: (frame, p) => {
    if (frame.part === "clock") return tellClock(frame, p);
    const { terms, distance, s } = frame;
    const { samples } = p;
    const near = Math.round(s) % 3;
    const k = terms[near];
    const story = {
      split: [
        "The lab finds A in two places at once and B in one. A and B share nothing: the state is one thing for A times another for B.",
        "A is at 0 by its own account, so it is the rest of the world that is in two places. B and the lab moved together, so A finds the two of them entangled.",
        "B finds the lab in one place and A in two. What entangles them now is B's own spread: wherever B really is, the lab and A shift together. Make B sharper and A less sharp, and it fades.",
      ],
      together: [
        "The lab finds A and B in two places, always the same distance apart: entangled.",
        "A finds B in one place, at a fixed distance. Only the lab is in two places, and the entanglement is gone.",
        "B finds A in one place too, and the lab in two. B's own spread shifts them both alike, and that is the entanglement left.",
      ],
      both: [
        "The lab finds A in two places and B in two, each for itself. There are four combinations and no entanglement.",
        "A sees B at up to four distances, each tied to where the lab is. So B and the lab are entangled.",
        "B sees the same from its side: the lab and A are entangled.",
      ],
    }[p.state][near];
    return {
      story,
      figure: [k.toFixed(2), `terms in the entangled state from ${WHO[near]}${near ? "'s side" : ""}, and 1 means none`],
      key: `Distance from A to B. Bars: ${count(samples)} measurements by the lab. Dots: ${count(samples)} by A. Line: the state, which gives one curve for both.`,
      rows: [
        ["Entangled terms, seen by the lab, A and B", terms.map((v) => v.toFixed(2)).join(", ")],
        ["Mean distance A to B, by the lab", `${metres(distance[0].mean)} ± ${metres(distance[0].spread / Math.sqrt(samples))}`],
        ["Mean distance A to B, by A", `${metres(distance[1].mean)} ± ${metres(distance[1].spread / Math.sqrt(samples))}`],
      ],
    };
  },
  notes: [
    ["The jump", "From the lab to A, the state $\\psi(x_A, x_B)$ becomes $\\psi(-q_\\mathrm{lab}, q_B - q_\\mathrm{lab})$, where $q$ is a position as A gives it. This is the transformation of Giacomini, Castro-Ruiz and Brukner, Nature Communications 10, 494 (2019), and it keeps every probability. Three jumps lead back to the start. The slide in between is only there for the eye to follow."],
    ["What the jump assumes", "Only distances matter, along one line and at one moment. Each body can carry a frame without taking up space, and only position is handed over: no velocity, no turning, no clocks. The lab is treated as a quantum body like the others."],
    ["Entangled terms", "This is one over the purity of either body, which counts the products needed to write the state. Entanglement is a statement about a split into two parts, and the lab splits the world into A and B, while A splits it into B and the lab. A frame that is itself a little spread out passes its spread on to all it sees, so the counts are not whole numbers."],
    ["One clock, two times", "A clock that is higher by $\\Delta h$ runs faster by the share $g\\,\\Delta h/c^2$, about $10^{-15}$ for ten metres. If one clock lives through two amounts of time at once, its hand shows two readings, and that tells its paths apart. So the fringe fades, by $|\\cos(\\pi \\times \\text{lead in turns})|$ for a clock of two levels. The six schemes are published ones, by Zych and others (2011 and 2012), Roura (2020), Loriani and others (2019), Covey, Pikovski and Borregaard (2025) and Sorci and others (2026). The guide has their formulas, and the settings start near their numbers."],
    ["How it is painted", "Upwards is place, and time runs to the right. The colours in the back are what clocks at rest there would show, and each thin line joins equal readings. Real hands turn some $10^{14}$ times a second, so far fewer turns are drawn, but how far one hand is ahead is to scale unless the picture says how much larger it is drawn. With three places, the turns that go evenly with height are left out, so that only the bend shows. For the ion, the fast turning that both clouds share is left out."],
    ["Is this quantum gravity?", "No, though it comes close. Gravity here is a fixed, weak field from general relativity, and only the clock is quantum. A lab in a rocket that pushes as hard would find the same, except with three places, where the weakening of gravity with height counts. The twins and the ion need no gravity at all. What such a fringe would show is that one clock can live through two amounts of time at once. Whether gravity itself can be in two states at once is a further question."],
    ["Two phases, one fringe", "The whole atom's phase turns some $10^{10}$ times faster than the hand's lead, because it goes by all of the atom's mass. That only moves the fringe, and a potential without any slowing of time would do the same. The fading comes from the small difference in mass between the two levels, $E/c^2$. Each level by itself keeps a whole fringe, and the two slide out of step."],
    ["The clock as a frame", "In the jump, A calls its own place zero. A clock can do the same with time: by its own account it shows one time, and the lab's clock shows two. As with the jump, that is another description of the same state. The fringe is something the lab measures, so it has to be the same in both. The picture goes by the readings of an ideal clock, and does not work out the state of a whole lab."],
    ["Has anyone done it?", "Not with gravity itself. In 2015 Margalit and others imitated the fading on an atom chip, with magnetic fields in place of gravity (Science 349, 1205). Atoms have been in two places 54 cm apart for about a second, and strontium held at two heights needs height times time to reach 10.7 m × s. The photon would need far more fibre than light gets through today. The ion needs only one trap, and strong squeezing."],
  ],
});

function draw(c, { frame, params, w, h, theme, keep, still, room }) {
  const small = w < 620;
  const stacked = w < 1.2 * h;
  const bottom = h - 30 - room;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const side = stacked ? Math.min((bottom - 30) * 0.56, w - 2 * gutter - 40) : Math.min(bottom - 30, (w - 2 * gutter) * 0.44);
  const map = { x: stacked ? (w - side) / 2 + 10 : gutter + 26, y: 28, size: side };
  const line = stacked ? { x: gutter, y: map.y + side + 40, w: w - 2 * gutter, h: bottom - map.y - side - 40 } : { x: map.x + side + (small ? 24 : 56), y: 28, w: 0, h: bottom - 28 };
  if (!stacked) line.w = w - gutter - line.x;

  // The joint state on a plane, carried along by the jump. Its lumps are known in closed form, so it is worked out point by point.
  const { lumps, sharp, s } = frame;
  const cells = still ? 260 : 150;
  const [sa, sb] = [1 / (4 * sharp[0] ** 2), 1 / (4 * sharp[1] ** 2)];
  // Which lab point a pixel shows: the jump undone, which is linear.
  const [ex, ey] = [carry([1, 0], -s), carry([0, 1], -s)];
  const { light, ground } = theme;
  pixels(c, {
    width: cells, height: cells, at: [map.x, map.y, side, side], keep,
    fill: (out) => {
      for (let j = 0, q = 0; j < cells; j++) {
        const v = VIEW * (1 - (2 * j + 1) / cells);
        for (let i = 0; i < cells; i++, q += 4) {
          const u = VIEW * ((2 * i + 1) / cells - 1);
          const [a, b] = [u * ex[0] + v * ey[0], u * ex[1] + v * ey[1]];
          let [re, im] = [0, 0];
          for (const l of lumps) {
            const g = Math.exp(-sa * (a - l.a) ** 2 - sb * (b - l.b) ** 2);
            re += l.z[0] * g;
            im += l.z[1] * g;
          }
          const glow = Math.min(1.5 * Math.hypot(re, im), 1);
          const rgb = glow > 0.004 ? phaseColour(re, im) : [0, 0, 0];
          for (let k = 0; k < 3; k++) {
            const lit = ground[k] - glow * (ground[k] - rgb[k] * (light ? 0.8 : 1));
            out[q + k] = 255 * (lit <= 0.0031308 ? 12.92 * lit : 1.055 * Math.min(lit, 1) ** (1 / 2.4) - 0.055);
          }
          out[q + 3] = 255;
        }
      }
    },
  });
  const px = (u) => map.x + ((u + VIEW) / (2 * VIEW)) * side;
  const py = (v) => map.y + ((VIEW - v) / (2 * VIEW)) * side;
  polyline(c, [[px(0), map.y], [px(0), map.y + side]], theme.rule, 1);
  polyline(c, [[map.x, py(0)], [map.x + side, py(0)]], theme.rule, 1);
  polyline(c, [[map.x, map.y], [map.x + side, map.y], [map.x + side, map.y + side], [map.x, map.y + side], [map.x, map.y]], theme.line, 1);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  const near = Math.round(s) % 3;
  c.textAlign = "left";
  c.fillText(`Joint state, from ${WHO[near]}${near ? "'s side" : ""}`, map.x, map.y - 10);
  if (frame.resting) {
    c.textAlign = "right";
    c.fillText(`where ${AXES[near][0] === "lab" ? "the lab" : AXES[near][0]} is →`, map.x + side, map.y + side + 16);
    c.save();
    c.translate(map.x - 8, map.y);
    c.rotate(-Math.PI / 2);
    c.fillText(`where ${AXES[near][1] === "lab" ? "the lab" : AXES[near][1]} is →`, 0, 0);
    c.restore();
  }

  // The three bodies on a line, once for each way they can be. Whoever is looking stands at 0.
  const x = (v) => line.x + line.w / 2 + (v / VIEW) * (line.w / 2);
  const ways = lumps.map(({ a, b, z }) => {
    const bodies = [0, a, b];
    const share = s - Math.floor(s);
    const [from, to] = [bodies[Math.floor(s) % 3], bodies[(Math.floor(s) + 1) % 3]];
    const origin = from + (to - from) * share;
    return { z, places: bodies.map((v) => v - origin) };
  });
  const rows = ways.length;
  const strip = Math.min((line.h - 8) / (rows + 1.2), 86);
  const first = line.y + (line.h - strip * (rows + 1)) / 2 + strip * 0.5;
  polyline(c, [[x(0), first - strip * 0.45], [x(0), first + strip * (rows + 0.35)]], theme.rule, 1, [4, 4]);
  const names = ["lab", "A", "B"];
  const token = (at, y, k, alpha, edge) => {
    const r = small ? 10 : 14;
    c.globalAlpha = alpha;
    if (k === 0) {
      c.fillStyle = theme.well;
      c.fillRect(at - r * 1.35, y - r * 0.85, 2.7 * r, 1.7 * r);
      polyline(c, [[at - r * 1.35, y - r * 0.85], [at + r * 1.35, y - r * 0.85], [at + r * 1.35, y + r * 0.85], [at - r * 1.35, y + r * 0.85], [at - r * 1.35, y - r * 0.85]], edge, 2);
    } else disc(c, at, y, r, k === 1 ? theme.strong : theme.paper, edge, 2);
    c.font = `600 ${small ? 11 : 13}px ${SANS}`;
    c.textAlign = "center";
    c.textBaseline = "middle";
    c.fillStyle = k === 1 ? theme.paper : theme.strong;
    c.fillText(names[k], at, y + 0.5);
    c.globalAlpha = 1;
  };
  ways.forEach(({ z, places }, i) => {
    const y = first + i * strip;
    polyline(c, [[line.x, y], [line.x + line.w, y]], css(phaseColour(...z), light ? 0.7 : 1), 2);
    [...places.keys()].sort((p, q) => (p === near) - (q === near)).forEach((k) => token(x(places[k]), y, k, 1, theme.strong));
    if (i) {
      c.font = `13px ${SANS}`;
      c.textBaseline = "middle";
      c.textAlign = "left";
      c.fillStyle = theme.soft;
      c.fillText("and", line.x, y - strip / 2);
    }
  });
  // All of it at once: one place is solid, and two places are two ghosts.
  const y = first + rows * strip;
  polyline(c, [[line.x, y], [line.x + line.w, y]], theme.rule, 1.5);
  for (const k of [0, 1, 2]) {
    const seen = [];
    for (const { places } of ways) {
      const found = seen.find((it) => Math.abs(it.at - places[k]) < 0.05);
      if (found) found.share += 1 / rows;
      else seen.push({ at: places[k], share: 1 / rows });
    }
    for (const { at, share } of seen) token(x(at), y, k, share > 0.99 ? 1 : 0.45, theme.strong);
  }
  c.font = `13px ${SANS}`;
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillStyle = theme.soft;
  c.fillText(rows === 2 ? "Both at once" : "All at once", line.x, y - strip * 0.36);
  c.fillText(`The ${rows === 2 ? "two" : "four"} parts, seen from ${WHO[near]}`, line.x, line.y - 10);
}

function chart(c, { frame, params, w, h, theme }) {
  const [lab, own] = frame.distance;
  const { x, dx, p } = frame.exact;
  const each = (2 * VIEW) / BINS;
  const curve = Array.from(x, (v, i) => [v, (p[i] / dx) * each * params.samples]).filter(([v]) => Math.abs(v) <= VIEW);
  const top = Math.max(...lab.bins, ...own.bins, ...curve.map((q) => q[1])) * 1.06;
  const [px, py] = [(v) => ((v + VIEW) / (2 * VIEW)) * w, (v) => h - 2 - (v / top) * (h - 8)];
  c.fillStyle = theme.bar;
  lab.bins.forEach((n, i) => c.fillRect((i * w) / BINS + 0.5, py(n), w / BINS - 1, h - 2 - py(n)));
  polyline(c, curve.map(([v, n]) => [px(v), py(n)]), theme.strong, 1.5);
  own.bins.forEach((n, i) => n && disc(c, ((i + 0.5) * w) / BINS, py(n), 2.5, theme.paper, theme.strong, 1.5));
  polyline(c, [[0, h - 2], [w, h - 2]], theme.rule, 1);
}
