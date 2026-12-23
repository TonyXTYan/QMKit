// A cat state in phase space: its Wigner function as a surface that sinks below the floor where it is negative.

import { choice, define, range } from "./kit/define.js?v=a605257e84";
import { percent, polyline } from "./kit/draw.js?v=a605257e84";
import { canvas, surface } from "./kit/pictures.js?v=a605257e84";
import { CAT, CatRun } from "./sim.js?v=a605257e84";
import { ring } from "./tunnelling.js?v=a605257e84";

const RELIEF = 4.2;
const turns = (v) => (v === Infinity ? "never" : `${v < 10 ? v.toFixed(2) : Math.round(v)} turns`);

export default define({
  name: "cat",
  title: "A cat state fading",
  tab: "Cat state",
  line: "In two places at once, until a little lost energy makes it one or the other.",
  thumb: { from: 0, to: 5, seconds: 7 },
  params: {
    alpha: range("Distance between the two places", [0.8, 3, 0.1], 2.4, { text: (v) => `${(2 * Math.SQRT2 * v).toFixed(1)} x₀` }),
    loss: range("Energy lost each turn", [0, 30, 1], 4, { text: (v) => `${Math.round(v)}%` }),
    phase: choice("Phase between them", [[0, "0°"], [90, "90°"], [180, "180°"]], 0),
    watch: choice("Watch", [["still", "Standing still"], ["riding", "Riding along"]], "still"),
    points: choice("Points across the map", [80, 160, 320].map((n) => [n, String(n)]), CAT.n, { advanced: true, note: "Too few, and the ripples between the two hills look blunter than they are." }),
  },
  clock: { unit: "turns", end: CAT.turns, rest: 1.5, step: 0.125, pace: () => 1 / 6.5 },
  still: 0.12,
  scrub: { step: 0.005, text: (t) => `${t.toFixed(2)} turns` },
  simulate: (params) => new CatRun(params),
  readings: ({ coherence, energy, lowest, purity }) => ({ coherence, energy, lowest, purity }),
  pictures: {
    stage: surface(({ frame, params }) => {
      // The state goes round in a disc, so that is what has to fit.
      const edge = Math.SQRT2 * params.alpha + 2;
      return {
        field: frame,
        relief: RELIEF,
        gain: 4,
        corners: (up) => [...ring([0, 0], edge, 24).map((p) => [...p, 0]), [0, 0, RELIEF * up]],
        pins: [{ text: "x", at: [edge, 0, 0] }, { text: "p", at: [0, edge, 0] }],
      };
    }, {
      lines: 2,
      signed: true,
      above: true,
      home: () => ({ yaw: -0.5, pitch: 0.72, above: 0 }),
      label: "The Wigner function of a cat state over position and momentum: two hills, and between them ripples that dip below zero. Arrow keys turn the view.",
      flatLabel: "The Wigner function of a cat state over position and momentum, seen from above: two bright patches, and between them stripes of alternating sign.",
      flatNotice: "No WebGL 2 in this browser, so this is the view from above.",
    }),
    chart: canvas((c, { frame: { density }, theme, w, h }) => {
      const points = Array.from(density, (v, i) => [(i / (density.length - 1)) * w, h - 1 - (v / 1.16) * (h - 4)]);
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
    "An oscillator is in two places at once. Its Wigner function is the nearest thing to a map of position and momentum together: two hills for the two places, and ripples between them that dip below zero, which no ordinary probability can do.",
    "Leaking a little energy hardly moves the hills, but it wipes out the ripples. The further apart the two places are, the faster they go. What is left is an ordinary either-or.",
  ],
  tell: ({ coherence, energy, lowest, halves }) => ({
    figure: [percent(coherence), "of the interference left"],
    key: "Where the oscillator would be found now: the map added up along p. It shows fringes each time the two hills line up.",
    rows: [
      ["Energy above the ground state left", percent(energy)],
      ["Half the interference is gone in", halves ? turns(halves.interference) : "never, with no loss"],
      ["Half the energy is gone in", halves ? turns(halves.energy) : "never, with no loss"],
      ["Lowest point, where −1 is the limit", lowest > -5e-4 ? "nowhere negative" : `−${Math.abs(lowest).toFixed(2)}`],
    ],
  }),
  notes: [
    ["The model", "A harmonic oscillator that loses quanta one at a time to surroundings at zero temperature, as light leaks from a cavity, solved in closed form. Other surroundings, warm ones for example, would wash the ripples out at other rates."],
    ["The picture", "Height is πħW. W is a real number, so its phase is 0 where it is positive and π where it is negative, and it takes those two colours."],
    ["Units", "Lengths are in x₀ = √(ħ/mω) and momenta in ħ/x₀, so the ground state is a round hill. Floor lines are 2 units apart. A turn is one period of the oscillator."],
  ],
});
