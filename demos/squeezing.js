// Many atoms as one large spin, twisted or measured until its noise is squeezed, and then too far. The ball shows the spin's Wigner function, its
// Husimi function, or any other of their family up to the P function; all come from the exact state of the whole ensemble.

import { qm } from "./kit/qm.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, polyline, signed } from "./kit/draw.js";
import { Globe } from "./kit/globe.js";
import { canvas } from "./kit/pictures.js";
import { SpinMap, finely, magnified, paint } from "./parts/phase-space.js";

export const decibels = (v) => 10 * Math.log10(v);

/** The twist after which an angle can be read best. */
export const bestTwist = (n) => lowest((angle) => qm.spin.twist({ n, angle }).wineland, 0, 4 * n ** (-2 / 3), 60);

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

/** The same bars where the count is out by `miss` atoms, rms, in the number up less the number down. What would lie past an end is counted at the end. */
function miscounted(chances, miss) {
  if (!miss) return chances;
  const out = new Float64Array(chances.length);
  const parts = Array.from({ length: 81 }, (_, i) => [(i - 40) / 10, Math.exp(-(((i - 40) / 10) ** 2) / 2)]);
  const all = parts.reduce((sum, [, w]) => sum + w, 0);
  // One bar on is one atom fewer up and one more down, so two in the difference.
  chances.forEach((p, k) => parts.forEach(([z, w]) => (out[Math.min(Math.max(Math.round(k + (miss * z) / 2), 0), out.length - 1)] += (p * w) / all)));
  return out;
}
/** A way to squeeze as a detector sees it that is out by `miss` atoms: its error adds to the variance of whatever is measured, so the best comes sooner. */
function seen(way, n, miss) {
  if (!miss) return way;
  const figures = (t) => {
    const now = way.figures(t);
    const least = now.least + miss ** 2 / n; // both against the n/4 of independent atoms
    return { ...now, least, wineland: Number.isFinite(now.wineland) ? least / now.mean ** 2 : Infinity };
  };
  return { ...way, figures, best: lowest((t) => figures(t).wineland, 1e-3 * way.best, way.best) };
}

const ACROSS = [[0, 0, 0], [0, 0, 1], [0, 1, 0]]; // J_yJ_z + J_zJ_y
const ALONE = [[0, 0, 0], [0, 0, 0], [0, 0, 1]]; // J_z²
const SHARP = 8; // where a run of measuring ends: a reading good to an eighth of what one atom's flip changes
const HALF = 2; // and where it stops gaining: a reading good to half of it
const GONE = 0.01; // an arrow shorter than this is none
const STEPS = 1600; // in which the reading's noise is drawn

/** The least of f between a and b, where it has one dip. */
function lowest(f, a, b, rounds = 40) {
  const golden = (Math.sqrt(5) - 1) / 2;
  for (let i = 0; i < rounds; i++) {
    const [p, q] = [b - golden * (b - a), a + golden * (b - a)];
    if (f(p) < f(q)) b = q;
    else a = p;
  }
  return (a + b) / 2;
}

/**
 * The ways to squeeze. Each has a state for every value of its clock, that state's figures, the clock's `best` and `end`, and how far its
 * chart goes. All start with every atom along x.
 */
const WAYS = {
  /** H = ħχJ_z², in closed form. */
  twist({ atoms: n, reach }) {
    const best = bestTwist(n);
    return {
      best, far: 3 * best, end: reach === "cat" ? Math.PI / 2 : 3 * best, seconds: reach === "cat" ? 26 : 13,
      state: (t) => qm.spin.twisted({ n, angle: t }),
      figures: (t) => qm.spin.twist({ n, angle: t }),
    };
  },
  /** H = ħχ(J_yJ_z + J_zJ_y): two twists the opposite way about axes at right angles. */
  twoaxis: ({ atoms: n }) => evolving(n, { twist: ACROSS }, Math.log(2 * Math.PI * n) / (2 * n), 2.4),
  /** H = ħχ(J_z² + (n/2)J_x): the arrow turns about itself at the speed for which the noise grows fastest. */
  turn: ({ atoms: n }) => evolving(n, { twist: ALONE, field: [n / 2, 0, 0] }, Math.log(2 * Math.PI * n) / n, 3),
  measure: ({ atoms: n }, random) => measuring(n, random),
};
function evolving(n, forces, scale, ends) {
  const start = qm.spin.twisted({ n, angle: 0 });
  const state = (t) => qm.spin.evolve(start, { t, ...forces });
  const figures = (t) => qm.spin.squeezing(state(Math.max(t, 1e-6 * scale)));
  const best = lowest((t) => figures(t).wineland, 0.2 * scale, scale);
  return { best, far: ends * best, end: ends * best, seconds: 13, state, figures };
}
/**
 * J_z is read weakly and for ever longer, by light that takes nothing else away. The clock is the sharpness u = 1/error of the reading so
 * far, and the information in it grows as u². With m the result that a perfect reading would give, the record is m·u² + W(u²), W being noise that
 * adds up like a random walk. Drawing m from the state first and then the noise gives every record as often as nature does. The state after it
 * is each amplitude times e^{−u²(m − record/u²)²/4}, and it knows nothing of the m that was drawn but what the record says.
 */
export function measuring(n, random) {
  const { re } = qm.spin.twisted({ n, angle: 0 });
  let left = random();
  let hidden = 0;
  while (hidden < n && (left -= re[hidden] ** 2) > 0) hidden++;
  const walk = new Float64Array(STEPS + 1);
  const at = (i) => ((i * SHARP) / STEPS) ** 2;
  for (let i = 1; i <= STEPS; i++) {
    walk[i] = walk[i - 1] + Math.sqrt(-2 * Math.log(1 - random()) * (at(i) - at(i - 1))) * Math.cos(2 * Math.PI * random());
  }
  const record = (u) => {
    const i = Math.min(Math.floor((u / SHARP) * STEPS), STEPS - 1);
    const share = (u * u - at(i)) / (at(i + 1) - at(i));
    return (n / 2 - hidden) * u * u + walk[i] + share * (walk[i + 1] - walk[i]);
  };
  const state = (u) => {
    const read = record(u);
    const logs = Float64Array.from(re, (v, k) => Math.log(v) - ((u * (n / 2 - k)) ** 2) / 4 + ((n / 2 - k) * read) / 2);
    const most = logs.reduce((a, b) => Math.max(a, b));
    const out = logs.map((v) => Math.exp(v - most));
    const size = Math.sqrt(out.reduce((sum, v) => sum + v * v, 0));
    return { re: out.map((v) => v / size), im: new Float64Array(n + 1) };
  };
  const figures = (u) => {
    const now = state(u);
    const { arrow: [mean, , up], spread } = qm.spin.moments(now);
    return { mean, least: spread[2][2], most: spread[1][1], tilt: 0, wineland: mean > GONE ? spread[2][2] / mean ** 2 : Infinity, fisher: qm.spin.squeezing(now).fisher, found: (up * n) / 2 };
  };
  return { best: HALF, far: SHARP, end: SHARP, seconds: 16, state, figures };
}

const SURE = 1e14; // past this much magnification, the last digits of a double could show in the smoothest state
/** The largest s up to `s` at which rounding cannot show in the picture of any state. */
export const surely = (n, s) => (s > 0 && magnified(n, s) > SURE ? (s * Math.log(SURE)) / Math.log(magnified(n, s)) : s);
const tallest = (map) => map.reduce((a, v) => Math.max(a, Math.abs(v)), 0);

export class Squeezing {
  t = 0; // χt, or how sharp a measurement is
  #maps = new Map();
  constructor(params, { random = () => 0.5 } = {}) {
    this.params = params;
    this.way = seen(WAYS[params.way](params, random), params.atoms, params.miss);
    const { best, end, far, seconds, figures } = this.way;
    Object.assign(this, { best, end, speed: end / seconds });
    this.curve = Array.from({ length: 161 }, (_, i) => [(i / 160) * far, decibels(figures((i / 160) * far).wineland)]);
    this.top = decibels(figures(best).wineland);
  }
  set(params, changed) {
    if (changed.some((k) => !["show", "s", "along"].includes(k))) return false;
    this.params = params;
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  /** The map for one s, kept while it is in use: that of Wigner, that of the slider and the one that stands in for it. */
  #map(s) {
    const { atoms: n, s: asked } = this.params;
    if (!this.#maps.has(s)) {
      for (const old of this.#maps.keys()) if (![0, asked, surely(n, asked)].includes(old)) this.#maps.delete(old);
      this.#maps.set(s, new SpinMap(n, { s, ...(s > 0 ? finely(n) : {}) }));
    }
    return this.#maps.get(s);
  }
  /** What the ball shows of a state: the map, how brightly to draw it, and its s. */
  picture(state) {
    const { atoms: n, show, s: asked } = this.params;
    if (show === "husimi") return { map: this.#map(0).husimi(state), gain: HUSIMI, s: -1 };
    if (show === "wigner") return { map: this.#map(0).wigner(state), gain: WIGNER, s: 0 };
    if (asked <= 0) return { map: this.#map(asked).of(state), gain: WIGNER * (HUSIMI / WIGNER) ** -asked, s: asked };
    // Heights run off to thousands and more, so the brightness is set by the tallest place, which looks as it does at s = 0.
    const usual = tallest(this.#map(0).wigner(state));
    const at = (s) => {
      const map = this.#map(s);
      const seen = map.of(state);
      const height = tallest(seen);
      return { map: seen, rows: map.rows, columns: map.columns, gain: (WIGNER * usual) / height, s, height, usual };
    };
    const seen = at(asked);
    const sure = surely(n, asked);
    // A double's last digit, magnified, against the picture: more than a hundredth of it would be noise that is not in the state.
    return sure < asked && 2e-16 * magnified(n, asked) > 0.01 * seen.height ? at(sure) : seen;
  }
  frame() {
    const { t, params: { atoms: n, along, miss }, best, end, curve, top, way: { state: stateAt, figures, far } } = this;
    const state = stateAt(t);
    const now = figures(t);
    const axis = now.tilt + (along === "quiet" ? Math.PI / 2 : 0);
    const chances = miscounted(results(state, n, axis), miss);
    const still = miscounted(results(qm.spin.twisted({ n, angle: 0 }), n, axis), miss);
    return {
      fisher: qm.spin.squeezing(state).fisher, ...now, ...this.picture(state), n, t, best, end, far, axis, wineland: now.wineland < 1e6 ? now.wineland : null, top,
      chances: Array.from(chances), still: Array.from(still), curve, quiet: miss ? now.least - miss ** 2 / n : now.least,
    };
  }
}
const HUSIMI = 3.2; // how fast colour fills in with height
const WIGNER = 1.1;

/** What happens on the ball, by the way that was picked. */
const STORIES = {
  start: "To begin with every atom points the same way, and no direction across the arrow is quieter than any other.",
  twist: ({ t, best }, { show }) =>
    t < 1.25 * best
      ? "The twist turns the top of the spot one way and the bottom the other, because each atom's turn depends on where all the others point. The spot is sheared into a thin ellipse, quieter than independent atoms can be along one direction."
      : t < Math.max(0.32, 2 * best)
        ? "Now the ellipse is so long that it bends round the ball. It is thinner in the middle, but no straight cut through it is, so the gain is lost again. This is twisting too far."
        : t < 1.5
          ? `Wrapped all the way round, the state meets itself and interferes. ${show === "wigner" ? "The two colours are the Wigner function above and below zero, which no cloud of ordinary arrows can give. " : show === "husimi" ? "The Husimi function hides most of that: it is never below zero. " : ""}At simple fractions of a turn it gathers into several spots.`
          : `Every atom points one way and every atom points the opposite way, both at once: a cat state. ${show === "husimi" ? "What tells it from a mere either-or are stripes between the two spots, which the Wigner function shows and this one hides." : "The stripes between the two spots are what tells it from a mere either-or."}`,
  twoaxis: ({ t, best }) =>
    t < 1.15 * best
      ? "Two twists, the opposite way about two axes, act at once. Together they draw the spot out along the equator and press it in from north and south, and those directions stay put. The noise falls exponentially, and goes on falling where one twist alone would already bend the ellipse."
      : "Past the best the ends of the ellipse have run far round the equator, and the arrow has lost much of its length. An angle is read worse again, although a cleverer measurement than counting could still gain from the state.",
  turn: ({ t, best }) =>
    t < 1.2 * best
      ? "One twist again, but now a field turns the atoms about their own arrow. Turning keeps the ellipse at the slant where the twist stretches it fastest, so it gets thin sooner than it would by the twist alone."
      : "The ends of the ellipse run round the ball and back towards the other side, along a figure of eight. A straight cut no longer finds it thin, so the squeezing is gone, but its fine detail can still tell angles apart.",
  measure: ({ t, found, n }) =>
    t < 2 / Math.sqrt(n)
      ? "Light passes the atoms and comes out with a trace of how many are up and how many are down. So far that says less than was known before."
      : t < 3
        ? `The reading is now good to ±${(1 / t).toFixed(t < 1 ? 1 : 2)} in J_z, and it puts the atoms at ${signed(found, 1)}. The state has to agree with what was read, so the spot has closed in on that height, and it has spread round the axis instead. Nobody chose the height: start again and it is another one.`
        : t < 5.5
          ? "The reading is about to tell one atom from the next, and the ellipse has grown into a band round the ball. The noise still falls, but the arrow shrinks along with it, so an angle is read no better than before, and only by a detector without any noise of its own."
          : `One result is left: ${Math.round(n / 2 + found)} atoms up and ${Math.round(n / 2 - found)} down, though not which. The state is a ring round the ball, called a Dicke state. It has no arrow to turn, and yet it is among the most sensitive states there are.`,
};
const BEST = { twist: "Best that twisting reaches", twoaxis: "Best that two axes reach", turn: "Best on the way", measure: "Where it stops gaining" };
const clockText = (way, t) => (way === "measure" ? (t > 0 ? `J_z to ±${(1 / t).toFixed(t < 1 ? 1 : 2)}` : "nothing read") : `$\\chi t = ${t.toFixed(3)}$`);
const power = (v) => {
  if (v < 1000) return v.toFixed(v < 10 ? 1 : 0);
  const e = Math.floor(Math.log10(v));
  return `${(v / 10 ** e).toFixed(0)} × 10${String(e).replace(/\d/g, (q) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[q])}`;
};
const ordering = (s) => (s === 0 ? "0, Wigner" : s === -1 ? "−1, Husimi" : s === 1 ? "1, $P$" : signed(s, 2));

export default define({
  name: "squeezing",
  title: "Spin squeezing",
  thumb: { from: 0, to: (p, end) => end, seconds: 7, params: { reach: "cat", atoms: 24 }, hold: 1 },
  line: "Twist or measure many atoms until their noise beats the standard quantum limit.",
  params: {
    way: choice("Squeeze by", [["twist", "One twist"], ["twoaxis", "Two twists at right angles"], ["turn", "Twist and turn"], ["measure", "Measuring"]], "twist", { note: "In the first three the atoms act on each other, and in the last they are read with light. With 40 atoms one twist gets 9 dB below the limit at best, two get 11, twist and turn 8, and measuring about 12." }),
    reach: choice("Twist", [["squeeze", "To the best and past it"], ["cat", "All the way to a cat"]], "squeeze", { when: (p) => p.way === "twist" }),
    atoms: range("Atoms", [6, 60, 2], 40, { whole: true }),
    show: choice("On the ball", [["wigner", "Wigner function"], ["husimi", "Husimi function"], ["order", "Any between, up to $P$"]], "wigner"),
    s: range("From Husimi to $P$, $s$", [-1, 1, 0.02], -0.5, { when: (p) => p.show === "order", text: ordering, note: "How sharp the picture is. At −1 each point is the chance to find all atoms pointing there, smooth and never negative. At 0 it is the Wigner function with its ripples, and towards 1 ever finer detail stands out." }),
    along: choice("Measure along", [["quiet", "The quiet direction"], ["loud", "The loud one"]], "quiet"),
    miss: range("The count of atoms is out by", [0, 10, 0.25], 0, {
      advanced: true, exact: true, text: (v) => (v ? `± ${+v.toFixed(2)}` : "nothing"), note: "The error of the detector, rms, in the number up less the number down. It hides the thinnest ellipses first. The ball still shows the state itself.",
    }),
  },
  clock: { unit: "of twist", rest: 1.5, pace: (_, sim) => sim.speed },
  scrub: { label: "How far", step: 0.0005, text: (t, p) => clockText(p.way, t) },
  still: (p) => (p.way === "measure" ? HALF : p.way === "twist" ? (p.reach === "cat" ? Math.PI / 2 : bestTwist(p.atoms)) : WAYS[p.way](p).best),
  simulate: (p, tools) => new Squeezing(p, tools),
  readings: ({ wineland, least, most, mean, best, axis, fisher, s }) => ({ wineland, least, most, mean, best, axis, fisher, s }),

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
  tell: (frame, params) => {
    const { way, show, s: asked } = params;
    const { n, t, best, wineland, least, most, mean, axis, top, fisher, s, height, quiet } = frame;
    const db = wineland === null ? null : decibels(wineland);
    const measured = way === "measure";
    return {
      story: t < (measured ? 0.02 : 0.03 * best) ? STORIES.start : STORIES[way](frame, params),
      figure: [db === null ? "–" : `${Math.abs(db).toFixed(1)} dB`, db === null ? "the arrow has no length left to read" : db < -0.05 ? "below the standard quantum limit in noise" : db < 0.05 ? "at the standard quantum limit" : "above the standard quantum limit in noise"],
      key: measured
        ? "Line: this run, against how sharp the reading is. Dashed: independent atoms, the standard quantum limit. Lower is better."
        : `Line: ${way === "twist" ? "closed form" : "the exact state"}, against the twist. Dashed: independent atoms, the standard quantum limit. Lower is better.`,
      rows: [
        [BEST[way], `${signed(top, 1)} dB at ${clockText(way, best)}`],
        [measured ? "Variance of what is measured" : "Variance along the quiet direction", `${(100 * least).toFixed(least < 0.1 ? 1 : 0)}% of independent atoms'`],
        [measured ? "Round the equator" : "Along the loud one", `${most.toFixed(1)} times theirs`],
        [measured ? "Length of the arrow, along the equator" : "Length of the arrow", `${(100 * mean).toFixed(1)}%`],
        ["As good as this many independent atoms", wineland === null ? "none" : `${(n / wineland).toFixed(n / wineland < 9.95 ? 1 : 0)}`],
        ["With the cleverest measurement", `${(n * fisher).toFixed(0)}`],
        ["Direction measured", `${Math.round((((axis * 180) / Math.PI) % 180 + 180) % 180)}° from the equator`],
        ...(show === "order"
          ? [
              ["Finest detail, against Wigner's", s === 0 ? "the same" : `${s > 0 ? power(magnified(n, s)) : `1/${power(magnified(n, -s))}`} times`],
              ...(s > 0 ? [["Tallest place on the ball", `${power(height)} (as bright as the tallest at $s = 0$)`]] : []),
              ...(quiet < 0.98 ? [["A plain spot up to about", `$s = ${quiet.toFixed(2)}$`]] : []),
              ...(s < asked ? [["Drawn at", `$s = ${s.toFixed(2)}$, because past it rounding would show`]] : []),
            ]
          : []),
      ],
    };
  },
  leavesOut: "Whatever loses or disturbs atoms: the only error here is that of the count, if you set one. In a laboratory, atoms that leave, light that scatters and stray fields stop the squeezing well before the best that is shown.",
  notes: [
    ["The model", "Atoms of spin one half that only act together. One twist is $H = \\hbar\\chi J_z^2$, which interactions between atoms do in a condensate, and light in a cavity does for cold atoms. Two twists at right angles are $H = \\hbar\\chi(J_yJ_z + J_zJ_y)$. Kitagawa and Ueda worked out both in 1993 (Physical Review A 47, 5138). Twist and turn is $H = \\hbar\\chi J_z^2 + \\hbar\\Omega J_x$ with $n\\chi/\\Omega = 2$, the ratio that Sorelli and others found to be the fastest (Physical Review A 99, 022329, 2019). Nothing is lost here, and the state is exact at every moment."],
    ["The number", "What counts is the noise along the quiet direction against the length of the arrow, both squared, and against independent atoms: $\\xi^2 = n\\cdot(\\Delta J)^2/\\langle J\\rangle^2$, after Wineland and others. An angle, and so the phase of a clock or an atom interferometer, is read with an error $\\sqrt{\\xi^2/n}$. For many atoms the best that one twist can do falls as $n$ to the power −2/3, and with two twists as $1/n$, which is as fast as quantum mechanics allows."],
    ["Measuring", "The quiet direction is now J_z itself, whichever result came out, and the arrow counts by its length along the equator: $\\xi^2 = n\\cdot(\\Delta J_z)^2/\\langle J_x\\rangle^2$. Each run is one random record and the state that goes with it; averaged over all records nothing would be squeezed. At first the variance is $1/(1 + \\kappa^2)$ of what it was, with $\\kappa^2 = (n/4)/\\mathrm{error}^2$. The light is taken to be perfect. Then $\\xi^2$ comes down to about $e/n$, once the reading is good to half of what one atom's flip changes (Thomsen, Mancini and Wiseman, Physical Review A 65, 061801, 2002). After that the noise and the arrow vanish together and $\\xi^2$ stays at a few over $n$, so no number is given once the arrow is shorter than a hundredth. In a laboratory, scattered light stops the gain much sooner."],
    ["The cleverest measurement", "The quantum Fisher information says how well an angle could be read if any measurement were allowed. For a pure state it is four times the largest variance that a direction has, so a state can lose its squeezing and still be good for more. A cat of $n$ atoms, or a ring, is worth $n^2$ or about $n^2/2$ independent ones."],
    ["The ball", "The Wigner function of a spin: averaged over the rings round any axis, it gives the chances along that axis. Its colour is that of its sign, one hue above zero and the opposite one below. The Husimi function is the chance to find every atom pointing the same given way. It is never negative, and so it hides the interference."],
    ["From Husimi to $P$", "Both are members of one family with a number $s$: −1 is Husimi, 0 is Wigner, and 1 is the $P$ function of Glauber and Sudarshan, which writes the state as a mixture of sharp arrows with weights that may be negative. Raising $s$ sharpens the picture. A spot whose quiet variance is $v$, against independent atoms, sharpens to a line near $s = v$. Past that there is no smooth picture. For light the function stops existing there. For $n$ atoms it still exists, because their state has no detail finer than $n$ waves round the ball, but it is made of that finest detail: stripes all over, thousands to trillions high. That is a true picture of the state, and one that no experiment could draw, since any error in the state is magnified as much. Finer detail than $n$ waves is no part of the state, and is left at zero."],
    ["The bars", "How likely each result is when the atoms are measured along the dashed line on the ball. The outline is what independent atoms would give."],
  ],
});

function draw(c, state) {
  const { frame, params, angle, theme, w, h, keep, room } = state;
  const { map, rows, columns, gain, s, chances, still, axis, n, t } = frame;
  const stacked = w < 1.05 * h;
  const gutter = w < 620 ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 14 - room;
  const split = stacked ? 0.66 * bottom : bottom;
  const radius = Math.min(stacked ? w * 0.36 : w * 0.24, (split - 30) * 0.42);
  const ball = new Globe(angle, [stacked ? w / 2 : gutter + 24 + Math.max(radius * 1.15, w * 0.25), 10 + (split - 10) / 2], radius);
  // Two measurements can stand at the same time with different records, which `found` tells apart.
  paint(ball, c, { map, rows, columns, theme, keep, gain, key: `${params.way} ${params.show} ${s} ${n} ${t} ${frame.found}` });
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

function chart(c, { frame: { curve, wineland, t, far }, w, h, theme }) {
  const low = Math.min(...curve.map((p) => p[1])) - 1.2;
  const x = (v) => 5 + (v / far) * (w - 10);
  const y = (db) => 6 + ((4 - Math.min(db, 4)) / (4 - low)) * (h - 12);
  polyline(c, [[0, y(0)], [w, y(0)]], theme.soft, 1.5, [5, 5]);
  // Where it leaves the chart at the top, the line stops, and it starts again where it comes back.
  let part = [];
  for (const [a, b] of [...curve, [far, Infinity]]) {
    if (b <= 4) part.push([x(a), y(b)]);
    else {
      if (part.length > 1) polyline(c, part, theme.strong, 2);
      part = [];
    }
  }
  if (t <= far && wineland !== null && decibels(wineland) <= 4) disc(c, x(t), y(decibels(wineland)), 5, theme.strong);
}
