// An oscillator's state in phase space while its surroundings disturb it: its Wigner function as a surface that sinks below the floor where
// it is negative. It starts as a cat state that loses quanta one at a time, for which the library has a closed form. Other states and other
// disturbances are worked out in number states, by decay.js, and drawn from there by phase-space.js.

import { Decay, average, oscillatorJumps, pure, purity } from "./parts/decay.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { lowestOf, percent, polyline, signed } from "./kit/draw.js";
import { canvas, surface } from "./kit/pictures.js";
import { MOST, PlaneMap, levelsAt, oscillator, superpose } from "./parts/phase-space.js";
import { CAT, CatState } from "./parts/sim.js";
import { TRAP } from "./parts/units.js";
import { ring } from "./tunnelling.js";

const RELIEF = 4.2;
const turns = (v) => `${v < 10 ? v.toFixed(2) : Math.round(v)} turns`;
const spread = ["cat", "coherent", "compass"]; // the states that are made of coherent ones
const counted = ["fock", "star"];
/** How far apart the places are, or the one from the middle, in x₀. */
const apart = (v, p) => (p?.state === "coherent" ? 1 : 2) * Math.SQRT2 * v;
/** Which settings of a rate count for each choice of what disturbs it. */
const ACTIVE = { one: ["loss"], warm: ["loss", "warmth"], two: ["pairs"], three: ["triples"], phase: ["jitter"], mix: ["loss", "warmth", "pairs", "triples", "jitter"] };
const acts = (name) => (p) => ACTIVE[p.decay].includes(name);

/** The state that the settings start from, with as many number states as it needs. */
export function startOf({ state, alpha, phase, squeeze, quanta }, most = MOST) {
  const { coherent, fock, squeezed } = oscillator;
  const made = {
    cat: (n) => superpose([[1, 0, coherent(n, alpha)], [Math.cos((phase * Math.PI) / 180), Math.sin((phase * Math.PI) / 180), coherent(n, alpha, Math.PI)]]),
    coherent: (n) => coherent(n, alpha),
    squeezed: (n) => squeezed(n, (squeeze * Math.LN10) / 20),
    fock: (n) => fock(n, quanta),
    star: (n) => superpose([[1, 0, fock(n, 0)], [1, 0, fock(n, Math.max(quanta, 1))]]),
    compass: (n) => superpose([0, 1, 2, 3].map((q) => [1, 0, coherent(n, alpha, (q * Math.PI) / 2)])),
  }[state](most);
  // Up to the last level that holds more than one part in 10¹⁰.
  let n = most;
  while (n > 4 && made.re[n - 1] ** 2 + made.im[n - 1] ** 2 < 1e-10) n--;
  return { re: made.re.slice(0, n), im: made.im.slice(0, n) };
}

/** How far from the middle the state reaches, in x₀, with the room it needs round it. */
function edgeOf({ state, alpha, squeeze, quanta, decay, warmth }) {
  const reach = spread.includes(state) ? Math.SQRT2 * alpha + 2 : state === "squeezed" ? 1.6 * 10 ** (squeeze / 20) + 1.2 : Math.sqrt(2 * quanta + 1) + 1.7;
  const heat = ACTIVE[decay].includes("warmth") ? 1.8 * Math.sqrt(2 * warmth + 1) + 0.6 : 0;
  return Math.min(Math.max(reach, heat, 2.8), CAT.reach);
}

const planes = {}; // by their points: the tables are costly to make, and the same for every run

/** An oscillator that fades, with a clock that counts turns of it. */
class Fading {
  t = 0;
  constructor(params) {
    this.set(params);
  }
  set(params) {
    this.params = params;
    const { state, alpha, phase, loss, decay, watch, detail: points = CAT.n } = params;
    this.riding = watch === "riding";
    this.edge = edgeOf(params);
    this.plain = state === "cat" && decay === "one" ? new CatState({ alpha, phase: (phase * Math.PI) / 180, loss: loss / 100, points }) : null;
    if (this.plain) return true;
    this.plane = planes[points] ??= new PlaneMap({ reach: CAT.reach, points });
    const on = (name) => (ACTIVE[decay].includes(name) ? params[name] : 0);
    const start = startOf(params);
    // Warm surroundings can lift the state above the levels it starts with.
    const warm = on("loss") * on("warmth") > 0;
    const n = warm ? Math.min(MOST, start.re.length + Math.ceil(16 * (1 + on("warmth")))) : start.re.length;
    const grown = (v) => Float64Array.from({ length: n }, (_, i) => v[i] ?? 0);
    this.start = pure({ re: grown(start.re), im: grown(start.im) });
    this.quanta = average(this.start, (i) => i);
    this.decay = new Decay(n, oscillatorJumps({ one: -Math.log(1 - on("loss") / 100), warmth: on("warmth"), two: on("pairs"), three: on("triples"), phase: on("jitter") }));
    this.tall = Math.max(1.16, 1.08 * tallest(start));
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    const { edge } = this;
    if (this.plain) {
      const cat = this.plain.at(this.t, this.riding);
      return { ...cat, grid: this.plain.grid, halves: this.plain.halves(), edge, tall: 1.16 };
    }
    const { plane } = this;
    const rho = this.decay.after(this.start, this.t);
    const W = plane.wigner(rho, this.riding ? 0 : 2 * Math.PI * this.t);
    const { grid } = plane;
    const data = new Float32Array(2 * W.length);
    const density = new Float64Array(grid.nx);
    let [lowest, below] = [0, 0];
    W.forEach((w, q) => {
      data[2 * q] = w;
      density[Math.floor(q / grid.nx)] += (w * grid.dy) / Math.PI;
      lowest = Math.min(lowest, w);
      below -= Math.min(w, 0);
    });
    const quanta = average(rho, (i) => i);
    return {
      data, density, grid, edge, tall: this.tall, lowest, below: (below * grid.dx * grid.dy) / Math.PI, purity: purity(rho), quanta,
      parity: average(rho, (i) => (i % 2 ? -1 : 1)), energy: this.quanta > 0 ? quanta / this.quanta : null, coherence: null,
    };
  }
}
/** The highest that a state's density of position gets in one turn. */
function tallest({ re, im }) {
  const n = re.length;
  let top = 0;
  for (let i = -42; i <= 42; i++) {
    const levels = levelsAt(i / 9, n);
    for (let q = 0; q < 8; q++) {
      let [a, b] = [0, 0];
      for (let k = 0; k < n; k++) {
        const [c, s] = [Math.cos((k * q * Math.PI) / 8), Math.sin((k * q * Math.PI) / 8)];
        a += levels[k] * (re[k] * c + im[k] * s);
        b += levels[k] * (im[k] * c - re[k] * s);
      }
      top = Math.max(top, a * a + b * b);
    }
  }
  return top;
}

const STATES = {
  cat: "The oscillator is in two places at once: two hills for the two places, and ripples between them.",
  coherent: "This is the state nearest to a swinging pendulum: one round hill, as small as the uncertainty principle lets it be, and nowhere negative.",
  squeezed: "The noise in one direction is squeezed below that of the ground state, and pays for it in the other. It is nowhere negative, but no ordinary noise gets this small.",
  fock: "An exact number of quanta has no phase at all, so the map is a set of rings, the same all the way round.",
  star: "Nothing and n quanta at once: the interference between the two makes a star with n points above the floor and n below.",
  compass: "Four coherent states at once. Where their ripples cross, the map has a chequerboard finer than ħ, as Zurek noticed.",
};
const LEAKS = {
  cat: "Leaking a little energy hardly moves the hills, but it wipes out the ripples. The further apart the two places are, the faster they go. What is left is an ordinary either-or.",
  coherent: "It stays exactly a coherent state and glides down to rest. That is why such states are the ones that survive.",
  squeezed: "Each lost quantum lets in vacuum noise, so the thin direction fills up soon and the ground state is what is left.",
  fock: "The number falls step by step, and the rings wash out into a mixture of fewer and fewer quanta.",
  star: "One lost quantum turns $n$ into $n - 1$ and leaves nothing for the empty half to interfere with, so the star goes first.",
  compass: "Every lost quantum flips its parity, so the chequerboard goes first and the four hills stay.",
};
const FADES = {
  one: (p) => LEAKS[p.state],
  warm: () => "Warm surroundings give quanta as well as take them. That blurs the map in every direction, takes the ripples even sooner, and ends in a broad hill, the thermal state.",
  two: ({ state }) => (state === "coherent"
    ? "Pairs leave faster the more quanta there are, so the hill slows as it falls in, and it does not stay round."
    : "Quanta that leave in pairs do not change whether their number is even or odd. The height at the very middle, which is that parity, never moves, and the state ends with none or with one."),
  three: () => "Quanta that leave in threes stop once fewer than three are left. The crowded parts go first, and what remains is made of none, one and two quanta.",
  phase: ({ state }) => (state === "fock"
    ? "Noise in the phase cannot touch it: there is no phase to lose."
    : "The energy stays as it is, but the direction is slowly forgotten. Every point of the map wanders round the middle, until only rings are left."),
  mix: () => "Each disturbance has its own rate, and they act together.",
};
/** What a rate of the phase's walk means: the angle after one turn. */
const angle = (rate) => `±${Math.round((Math.sqrt(rate) * 180) / Math.PI)}°`;

export default define({
  name: "cat",
  title: "A cat state fading",
  tab: "Cat state",
  line: "In two places at once, until a little lost energy makes it one or the other.",
  thumb: { from: 0, to: 5, seconds: 7 },
  params: {
    state: choice("Start as", [["cat", "Cat state"], ["coherent", "Coherent"], ["squeezed", "Squeezed vacuum"], ["fock", "Fock state"], ["star", "$|0\\rangle + |n\\rangle$"], ["compass", "Compass state"]], "cat"),
    alpha: range((p) => (p.state === "coherent" ? "Distance from the middle" : "Distance between the two places"), [0.8, 3, 0.1], 2.4, {
      of: "length", is: apart, text: (v, p) => `${apart(v, p).toFixed(1)} x₀`, when: (p) => spread.includes(p.state),
    }),
    squeeze: range("Squeezed by", [0, 10, 0.5], 6, { text: (v) => `${v.toFixed(1)} dB`, when: (p) => p.state === "squeezed" }),
    quanta: range("Quanta, $n$", [0, 12, 1], 3, { text: (v, p) => String(p?.state === "star" ? Math.max(v, 1) : v), when: (p) => counted.includes(p.state) }),
    decay: choice("What disturbs it", [["one", "One-body loss"], ["warm", "Loss, warm surroundings"], ["two", "Two-body loss"], ["three", "Three-body loss"], ["phase", "Phase diffusion"], ["mix", "Several at once"]], "one"),
    loss: range("Energy lost each turn", [0, 30, 1], 4, { text: (v) => `${Math.round(v)}%`, when: acts("loss") }),
    warmth: range("Quanta in the surroundings, $\\bar n$", [0, 2, 0.1], 0.5, { text: (v) => v.toFixed(1), when: acts("warmth"), note: "How many quanta the surroundings leave in the state on average, once all is over. At 0 they are cold, and energy only leaks out." }),
    pairs: range("Rate of two-body loss, κ₂", [0, 0.1, 0.002], 0.01, { text: (v) => `${v.toFixed(3)} a turn`, when: acts("pairs"), note: "How readily quanta leave two at a time. With $n$ of them a pair goes $n(n - 1)$ times as often as this, so 5 quanta lose a pair about every 5 turns at 0.01. An even number stays even, which is why the ripples last." }),
    triples: range("Rate of three-body loss, κ₃", [0, 0.02, 0.0005], 0.002, { text: (v) => `${v.toFixed(4)} a turn`, when: acts("triples"), note: "How readily quanta leave three at a time. With $n$ of them that is $n(n - 1)(n - 2)$ times as often as this, so 5 quanta lose three about every 8 turns at 0.002. An even number becomes odd, and the ripples fade." }),
    jitter: range("Rate of phase diffusion, γ", [0, 1, 0.01], 0.1, { text: (v) => `${v.toFixed(2)} a turn, ${angle(v)}`, when: acts("jitter"), note: "The state turns by a chance angle that nobody notes, like a clock that runs unevenly. At 0.1 it is out by about 18° after one turn and by twice that after four. No energy is lost." }),
    phase: choice("Phase between them", [[0, "0°"], [90, "90°"], [180, "180°"]], 0, { when: (p) => p.state === "cat" }),
    watch: choice("Watch", [["still", "Standing still"], ["riding", "Riding along"]], "still"),
    detail: choice("Points across the map", [80, 160, 320].map((n) => [n, String(n)]), CAT.n, { advanced: true, whole: true, note: "Too few, and the ripples between the two hills look blunter than they are." }),
  },
  units: TRAP,
  clock: { unit: "turns", real: { unit: "turns", of: "turn", per: () => 1 }, end: CAT.turns, rest: 1.5, step: 0.125, pace: () => 1 / 6.5 },
  still: 0.12,
  scrub: { step: 0.005, text: (t, _, say) => say(t, "turn", `${t.toFixed(2)} turns`) },
  simulate: (params) => new Fading(params),
  readings: ({ coherence, energy, lowest, purity, quanta = null, parity = null, below = null }) => ({ coherence, energy, lowest, purity, quanta, parity, below }),
  pictures: {
    stage: surface(({ frame, params }) => {
      // The state goes round in a disc, so that is what has to fit, with the height of what stands near its edge.
      const { edge } = frame;
      const high = params.state === "coherent" ? ring([0, 0], Math.SQRT2 * params.alpha, 12) : [];
      return {
        field: frame,
        relief: RELIEF,
        gain: 4,
        corners: (up) => [...ring([0, 0], edge, 24).map((p) => [...p, 0]), [0, 0, RELIEF * up], ...high.map((p) => [...p, RELIEF * up])],
        pins: [{ text: "x", at: [edge, 0, 0] }, { text: "p", at: [0, edge, 0] }],
      };
    }, {
      lines: 2,
      signed: true,
      above: true,
      home: () => ({ yaw: -0.5, pitch: 0.72, above: 0 }),
      label: "The Wigner function of an oscillator's state over position and momentum. A cat state has two hills, and between them ripples that dip below zero. Arrow keys turn the view.",
      flatLabel: "The Wigner function of an oscillator's state over position and momentum, seen from above. A cat state has two bright patches, and between them stripes of alternating sign.",
      flatNotice: "No WebGL 2 in this browser, so this is the view from above.",
    }),
    chart: canvas((c, { frame: { density, tall }, theme, w, h }) => {
      const points = Array.from(density, (v, i) => [(i / (density.length - 1)) * w, h - 1 - (v / tall) * (h - 4)]);
      c.beginPath();
      c.moveTo(0, h);
      for (const [x, y] of points) c.lineTo(x, y);
      c.lineTo(w, h);
      c.fillStyle = theme.line;
      c.fill();
      polyline(c, points, theme.strong, 2);
    }, { label: "The probability density of position at this moment" }),
  },
  words: [
    "The Wigner function is the nearest thing to a map of position and momentum together. It can dip below zero, which no ordinary probability can do, and where it does the state is a quantum one without doubt.",
    STORY,
  ],
  tell: (frame, params, say) => {
    const { coherence, energy, lowest, halves, purity: pureness, quanta, parity, below } = frame;
    const lowestRow = ["Lowest point, where −1 is the limit", lowestOf(lowest)];
    const story = `${STATES[params.state]} ${FADES[params.decay](params)}`;
    if (coherence !== null) {
      const last = (v) => (v === Infinity ? "never" : say(v, "turn", turns(v)));
      return {
        story,
        figure: [percent(coherence), "of the interference left"],
        key: "Where the oscillator would be found now: the map added up along $p$. It shows fringes each time the two hills line up.",
        rows: [
          ["Energy above the ground state left", percent(energy)],
          ["Half the interference is gone in", halves ? last(halves.interference) : "never, with no loss"],
          ["Half the energy is gone in", halves ? last(halves.energy) : "never, with no loss"],
          lowestRow,
        ],
      };
    }
    return {
      story,
      figure: [percent(pureness), "pure, as $\\mathrm{Tr} \\rho^2$"],
      key: "Where the oscillator would be found now: the map added up along $p$.",
      rows: [
        ["Quanta on average", quanta.toFixed(2)],
        ["Chance of an even number less an odd one", signed(Math.abs(parity) < 5e-3 ? 0 : parity, 2, "+")],
        lowestRow,
        ["Volume below zero", below < 5e-4 ? "none" : below.toFixed(3)],
      ],
    };
  },
  leavesOut: "Kicks to position or momentum alone, a squeezed bath, and drives that hold a cat alive. The spring never stiffens, and the surroundings forget at once, so each loss goes at a steady rate.",
  notes: [
    ["The model", "A harmonic oscillator under the Lindblad equation $d\\rho/dt = -i\\omega[a^{\\dagger}a, \\rho] + \\sum (L\\rho L^{\\dagger} - \\tfrac12\\{L^{\\dagger}L, \\rho\\})$. One-body loss has $L = \\sqrt{\\kappa_1}\\,a$, as light leaks from a cavity at zero temperature, and the energy lost in a turn $T$ is $1 - \\exp(-\\kappa_1T)$. Warm surroundings with $\\bar n$ quanta in such a mode have $\\sqrt{\\kappa_1(\\bar n+1)}\\,a$ and $\\sqrt{\\kappa_1\\bar n} a^{\\dagger}$. Two-body and three-body loss have $\\sqrt{\\kappa_2}\\,a^2$ and $\\sqrt{\\kappa_3}\\,a^3$, as when atoms of one trapped mode meet and leave together. Phase diffusion has $\\sqrt{\\gamma}\\,a^{\\dagger}a$, so $\\rho_{mn}$ falls as $e^{-\\gamma(m-n)^2t/2}$. Rates are for these operators, so check the factor before comparing them with a rate defined by atoms lost."],
    ["What sets them apart", "One-body loss tells the surroundings the parity, one quantum at a time, and so it is what kills a cat. Two-body loss keeps the parity, and coherent states $\\pm\\alpha$ are the same to it, so a cat shrinks but stays a superposition of an even and an odd part. Three-body loss keeps the number modulo 3. Phase diffusion keeps every chance of a number, and turns any state into rings."],
    ["How it is worked out", "The cat with one-body loss is a closed form. The rest is solved in up to 96 number states. Each of these disturbances keeps the diagonals of ρ apart, so each diagonal is a small problem of its own, solved for any time at once and not in steps."],
    ["The picture", "Height is $\\pi\\hbar W$. $W$ is a real number, so its phase is 0 where it is positive and π where it is negative, and it takes those two colours. At the very middle it is the parity."],
    ["Units", "Lengths are in $x_0 = \\sqrt{\\hbar/m\\omega}$ and momenta in $\\hbar/x_0$, so the ground state is a round hill. Floor lines are 2 units apart. A turn is one period of the oscillator. Squeezing in dB is 10 $\\log_{10}$ of how much smaller the variance is than the ground state's."],
  ],
  slide: {
    words: { x: "$x$", p: "$p$" },
    at: { alpha: 2.4, loss: 4 },
    steps: [
      { time: 0, say: "In two places at once: two hills, and ripples between them that dip below zero." },
      { time: 2, seconds: 5, say: "A little energy leaks out. The hills hardly move, and the ripples fade." },
      { time: 5, seconds: 5, say: "What is left is an ordinary either-or." },
    ],
    controls: { loss: { caption: "Energy lost each turn, in \\%" } },
    notes: "Drag the picture to turn it. With no loss the ripples stay for ever.",
  },
});
