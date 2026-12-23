// Many atoms as one large spin, twisted until its noise is squeezed, and then too far. The ball shows the spin's Wigner function, or its
// Husimi function; both come from the exact state of the whole ensemble.

import * as qm from "./qmkit.js?v=a605257e84";
import { phaseColour } from "./kit/colour.js?v=a605257e84";
import { STORY, choice, define, range } from "./kit/define.js?v=a605257e84";
import { SANS, disc, polyline, signed } from "./kit/draw.js?v=a605257e84";
import { Globe } from "./kit/globe.js?v=a605257e84";
import { canvas } from "./kit/pictures.js?v=a605257e84";

const ROWS = 65; // from pole to pole
const COLUMNS = 128; // round the equator
export const decibels = (v) => 10 * Math.log10(v);

/** The twist after which an angle can be read best. */
export function bestTwist(n) {
  let [a, b] = [0, 4 * n ** (-2 / 3)];
  const f = (v) => qm.spin.twist({ n, angle: v }).wineland;
  const golden = (Math.sqrt(5) - 1) / 2;
  for (let i = 0; i < 60; i++) {
    const [p, q] = [b - golden * (b - a), a + golden * (b - a)];
    if (f(p) < f(q)) b = q;
    else a = p;
  }
  return (a + b) / 2;
}

/** A picture on the sphere of a spin made of n halves: what does not change while the state does. */
export class SpinMap {
  constructor(n) {
    this.n = n;
    this.size = n + 1;
    const delta = qm.spin.kernel(n / 2);
    this.turns = Array.from({ length: ROWS }, (_, i) => qm.spin.rotation({ j: n / 2, angle: (Math.PI * i) / (ROWS - 1) }));
    // ⟨m|R Δ R†|m′⟩ for a tilt by each θ. The turn by φ goes in as a phase later.
    this.kernels = this.turns.map((d) => {
      const { size } = this;
      const out = new Float64Array(size * size);
      for (let a = 0; a < size; a++) {
        for (let b = 0; b <= a; b++) {
          let sum = 0;
          for (let k = 0; k < size; k++) sum += d[a * size + k] * delta[k] * d[b * size + k];
          out[a * size + b] = out[b * size + a] = sum;
        }
      }
      return out;
    });
    this.waves = Array.from({ length: COLUMNS }, (_, j) => Float64Array.from({ length: 2 * this.size }, (_, q) => (q % 2 ? Math.sin : Math.cos)(((q >> 1) * 2 * Math.PI * j) / COLUMNS)));
  }
  wigner({ re, im }) {
    const { size, waves } = this;
    const out = new Float32Array(ROWS * COLUMNS);
    this.kernels.forEach((kernel, i) => {
      const parts = new Float64Array(2 * size); // the share that turns q times round the axis
      for (let q = 0; q < size; q++) {
        // m runs down the list, so the entry q places earlier has m larger by q.
        for (let b = q; b < size; b++) {
          const k = kernel[(b - q) * size + b];
          parts[2 * q] += k * (re[b - q] * re[b] + im[b - q] * im[b]);
          parts[2 * q + 1] += k * (im[b - q] * re[b] - re[b - q] * im[b]);
        }
      }
      for (let j = 0; j < COLUMNS; j++) {
        let sum = parts[0];
        for (let q = 1; q < size; q++) sum += 2 * (parts[2 * q] * waves[j][2 * q] - parts[2 * q + 1] * waves[j][2 * q + 1]);
        out[i * COLUMNS + j] = sum;
      }
    });
    return out;
  }
  /** The chance to find every atom pointing along each direction. */
  husimi({ re, im }) {
    const { size, waves } = this;
    const out = new Float32Array(ROWS * COLUMNS);
    this.turns.forEach((d, i) => {
      for (let j = 0; j < COLUMNS; j++) {
        let [a, b] = [0, 0];
        for (let k = 0; k < size; k++) {
          const v = d[k * size]; // the turned state with all spins up
          const [c, s] = [waves[j][2 * k], waves[j][2 * k + 1]]; // e^{−iφk}, apart from a phase that all share
          a += v * (re[k] * c + im[k] * s);
          b += v * (im[k] * c - re[k] * s);
        }
        out[i * COLUMNS + j] = a * a + b * b;
      }
    });
    return out;
  }
}

/** How likely each result is when the spin is measured along (0, cos a, sin a), an axis across the way it points. */
export function results({ re, im }, n, a) {
  const d = qm.spin.rotation({ j: n / 2, angle: Math.PI / 2 - a });
  const out = new Float64Array(n + 1);
  for (let k = 0; k <= n; k++) {
    let [x, y] = [0, 0];
    for (let m = 0; m <= n; m++) {
      // e^{iφm} with φ = π/2, apart from a phase that all share: down the list, each step is a factor −i.
      const [c, s] = [[1, 0], [0, -1], [-1, 0], [0, 1]][m % 4];
      const v = d[m * (n + 1) + k];
      x += v * (re[m] * c - im[m] * s);
      y += v * (im[m] * c + re[m] * s);
    }
    out[k] = x * x + y * y;
  }
  return out;
}

export class Twisting {
  t = 0; // χt, for H = ħχJ_z²
  constructor(params) {
    this.params = params;
    this.map = new SpinMap(params.atoms);
    this.best = bestTwist(params.atoms);
    this.end = params.reach === "cat" ? Math.PI / 2 : 3 * this.best;
    const { best, end } = this;
    this.curve = Array.from({ length: 161 }, (_, i) => [(i / 160) * 3 * best, decibels(qm.spin.twist({ n: params.atoms, angle: (i / 160) * 3 * best }).wineland)]);
    this.speed = params.reach === "cat" ? end / 26 : end / 13;
  }
  set(params, changed) {
    if (changed.some((k) => k !== "show" && k !== "along")) return false;
    this.params = params;
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    const { t, params: { atoms: n, show, along }, best, curve, end } = this;
    const state = qm.spin.twisted({ n, angle: t });
    const now = qm.spin.twist({ n, angle: t });
    const axis = now.tilt + (along === "quiet" ? Math.PI / 2 : 0);
    const chances = results(state, n, axis);
    const still = results(qm.spin.twisted({ n, angle: 0 }), n, axis);
    return {
      map: this.map[show](state), n, t, best, end, axis, ...now, wineland: now.wineland < 1e6 ? now.wineland : null, top: decibels(qm.spin.twist({ n, angle: best }).wineland),
      chances: Array.from(chances), still: Array.from(still), curve,
    };
  }
}

export default define({
  name: "squeezing",
  title: "Spin squeezing",
  thumb: { from: 0, to: (p, end) => end, seconds: 7, params: { reach: "cat", atoms: 24 }, hold: 1 },
  line: "Twist the noise of many atoms until they beat the standard quantum limit.",
  params: {
    reach: choice("Twist", [["squeeze", "To the best and past it"], ["cat", "All the way to a cat"]], "squeeze"),
    atoms: range("Atoms", [6, 60, 2], 40),
    show: choice("On the ball", [["wigner", "Wigner function"], ["husimi", "Husimi function"]], "wigner"),
    along: choice("Measure along", [["quiet", "The quiet direction"], ["loud", "The loud one"]], "quiet"),
  },
  clock: { unit: "of twist", rest: 1.5, pace: (_, sim) => sim.speed },
  scrub: { label: "Twist", step: 0.0005, text: (t) => `χt = ${t.toFixed(3)}` },
  still: (p) => (p.reach === "cat" ? Math.PI / 2 : bestTwist(p.atoms)),
  simulate: (p) => new Twisting(p),
  readings: ({ wineland, least, most, mean, best, axis }) => ({ wineland, least, most, mean, best, axis }),

  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: Math.PI / 2 - 0.45, pitch: 0.3 }),
      low: -1.2,
      high: 1.2,
      label: "A ball with the state of many atoms on it: a round spot that is sheared into a thin tilted ellipse, and later into fringes. Beside it, how likely each result of a measurement is. Arrow keys turn the view.",
    }),
    chart: canvas(chart, { label: "Noise of an angle read from the atoms, in decibels against the standard quantum limit, as the twist grows" }),
  },

  words: ["Each atom is a qubit, and together they are one long arrow. Its tip is never sharp: atoms that know nothing of each other leave a round spot of noise, and that is the standard quantum limit.", STORY],
  tell: ({ n, t, best, wineland, least, most, mean, axis, top }) => {
    const db = wineland === null ? null : decibels(wineland);
    return {
      story: t < 0.03 * best
        ? "To begin with every atom points the same way, and no direction across the arrow is quieter than any other."
        : t < 1.25 * best
          ? "The twist turns the top of the spot one way and the bottom the other, because each atom's turn depends on where all the others point. The spot is sheared into a thin ellipse, quieter than independent atoms can be along one direction."
          : t < Math.max(0.32, 2 * best)
            ? "Now the ellipse is so long that it bends round the ball. It is thinner in the middle, but no straight cut through it is, so the gain is lost again. This is twisting too far."
            : t < 1.5
              ? "Wrapped all the way round, the state meets itself and interferes. The two colours are the Wigner function above and below zero, which no cloud of ordinary arrows can give. At simple fractions of a turn it gathers into several spots."
              : "Every atom points one way and every atom points the opposite way, both at once: a cat state. The stripes between the two spots are what tells it from a mere either-or.",
      figure: [db === null ? "–" : `${Math.abs(db).toFixed(1)} dB`, db === null ? "the arrow has no length left to read" : db < -0.05 ? "below the standard quantum limit in noise" : db < 0.05 ? "at the standard quantum limit" : "above the standard quantum limit in noise"],
      key: "Line: closed form, against the twist. Dashed: independent atoms, the standard quantum limit. Lower is better.",
      rows: [
        ["Best that twisting reaches", `${signed(top, 1)} dB at χt = ${best.toFixed(3)}`],
        ["Variance along the quiet direction", `${(100 * least).toFixed(least < 0.1 ? 1 : 0)}% of independent atoms'`],
        ["Along the loud one", `${most.toFixed(1)} times theirs`],
        ["Length of the arrow", `${(100 * mean).toFixed(1)}%`],
        ["As good as this many independent atoms", wineland === null ? "none" : `${(n / wineland).toFixed(0)}`],
        ["Direction measured", `${Math.round((((axis * 180) / Math.PI) % 180 + 180) % 180)}° from the equator`],
      ],
    };
  },
  notes: [
    ["The model", "Atoms of spin one half that only act together, under H = ħχJ_z², which is one-axis twisting. Interactions between atoms do this in a condensate, and light in a cavity does it for cold atoms. Kitagawa and Ueda worked it out in 1993 (Physical Review A 47, 5138). Nothing is lost here, and the state is exact at every moment."],
    ["The number", "What counts is the noise along the quiet direction against the length of the arrow, both squared, and against independent atoms: ξ² = n·(ΔJ)²/⟨J⟩², after Wineland and others. An angle, and so the phase of a clock or an atom interferometer, is read with an error √(ξ²/n). For many atoms the best that this twist can do falls as n to the power −2/3."],
    ["The ball", "The Wigner function of a spin: averaged over the rings round any axis, it gives the chances along that axis. Its colour is that of its sign, one hue above zero and the opposite one below. The Husimi function is the chance to find every atom pointing the same given way. It is never negative, and so it hides the interference."],
    ["The bars", "How likely each result is when the atoms are measured along the dashed line on the ball. The outline is what independent atoms would give."],
  ],
});

function draw(c, state) {
  const { frame, params, angle, theme, w, h, keep, room } = state;
  const { map, chances, still, axis, n, t } = frame;
  const stacked = w < 1.05 * h;
  const gutter = w < 620 ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 14 - room;
  const split = stacked ? 0.66 * bottom : bottom;
  const radius = Math.min(stacked ? w * 0.36 : w * 0.24, (split - 30) * 0.42);
  const ball = new Globe(angle, [stacked ? w / 2 : gutter + 24 + Math.max(radius * 1.15, w * 0.25), 10 + (split - 10) / 2], radius);
  const dark = theme.name === "dark";
  const [plus, minus] = [phaseColour(1, 0), phaseColour(-1, 0)];
  const gain = params.show === "husimi" ? 3.2 : 1.1;
  ball.skin(c, {
    theme, keep, own: true, most: 340, key: `${params.show} ${n} ${t}`,
    colour: (p, lit, d) => {
      const u = (Math.acos(Math.min(Math.max(p[2], -1), 1)) / Math.PI) * (ROWS - 1);
      const v = ((Math.atan2(p[1], p[0]) / (2 * Math.PI) + 1) % 1) * COLUMNS;
      const [i, j] = [Math.min(Math.floor(u), ROWS - 2), Math.floor(v) % COLUMNS];
      const [a, b] = [u - i, v - Math.floor(v)];
      const at = (r, s) => map[r * COLUMNS + (s % COLUMNS)];
      const value = (1 - a) * ((1 - b) * at(i, j) + b * at(i, j + 1)) + a * ((1 - b) * at(i + 1, j) + b * at(i + 1, j + 1));
      const glow = 1 - Math.exp(-gain * Math.abs(value));
      const hue = value > 0 ? plus : minus;
      const glass = dark ? 0.02 + 0.03 * lit + 0.1 * (1 - d) ** 2 : 1 - (0.06 + 0.1 * (1 - lit) + 0.2 * (1 - d) ** 2);
      return hue.map((q) => glass * (1 - glow) + (dark ? q : 0.85 * q) * glow * (0.88 + 0.3 * lit));
    },
  });
  ball.circles(c, theme);
  ball.letters(c, theme, [["x", [1, 0, 0]], ["y", [0, 1, 0]], ["z", [0, 0, 1], 1.12]]);
  const across = [0, Math.cos(axis), Math.sin(axis)];
  polyline(c, [ball.put(across.map((v) => -1.02 * v)), ball.put(across.map((v) => 1.02 * v))], theme.strong, 1.5, [6, 6]);

  // What a measurement along the dashed line finds.
  const left = stacked ? gutter + 6 : ball.x + radius * 1.15 + (w < 620 ? 26 : 70);
  const right = w - gutter;
  const roof = stacked ? split + 24 : Math.max(44, bottom / 2 - 130);
  const base = stacked ? bottom - 20 : Math.min(bottom - 24, bottom / 2 + 130);
  c.font = `13px ${SANS}`;
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.fillStyle = theme.soft;
  c.fillText(right - left > 310 ? "Atoms up less atoms down, along the dashed line" : right - left > 210 ? "Up less down, along the line" : "Atoms up less down", left, roof - 12);
  // Near its middle only every other result can come up once the state is a cat, so the scale follows the tallest bar.
  const top = Math.max(...chances, ...still) * 1.06;
  const cell = (right - left) / (n + 1);
  const x = (k) => left + (n - k) * cell;
  const y = (v) => base - (v / top) * (base - roof);
  c.fillStyle = theme.bar;
  chances.forEach((v, k) => c.fillRect(x(k) + Math.min(0.12 * cell, 1.5), y(v), cell - Math.min(0.24 * cell, 3), base - y(v)));
  polyline(c, still.flatMap((_, i) => [[x(n - i), y(still[n - i])], [x(n - i) + cell, y(still[n - i])]]), theme.strong, 1.5);
  polyline(c, [[left, base], [right, base]], theme.rule, 1);
  c.fillStyle = theme.soft;
  c.textBaseline = "middle";
  c.fillText(signed(-n, 0), left, base + 13);
  c.textAlign = "center";
  c.fillText("0", (left + right) / 2, base + 13);
  c.textAlign = "right";
  c.fillText(String(n), right, base + 13);
}

function chart(c, { frame: { curve, wineland, t, best }, w, h, theme }) {
  const far = 3 * best;
  const low = Math.min(...curve.map((p) => p[1])) - 1.2;
  const x = (v) => 5 + (v / far) * (w - 10);
  const y = (db) => 6 + ((4 - Math.min(db, 4)) / (4 - low)) * (h - 12);
  polyline(c, [[0, y(0)], [w, y(0)]], theme.soft, 1.5, [5, 5]);
  polyline(c, curve.filter((p) => p[1] <= 4).map(([a, b]) => [x(a), y(b)]), theme.strong, 2);
  if (t <= far && wineland !== null && decibels(wineland) <= 4) disc(c, x(t), y(decibels(wineland)), 5, theme.strong);
}
