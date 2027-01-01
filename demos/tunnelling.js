// A wavepacket meets a wall, two walls or a pillar.

import { COLOUR } from "./kit/colour.js";
import { STORY, choice, define, onGrid, range } from "./kit/define.js";
import { percent } from "./kit/draw.js";
import { surface } from "./kit/pictures.js";
import { ANY } from "./parts/units.js";
import { Pass, TUNNEL, Tunnelling, electron } from "./parts/sim.js";

const { energy, time } = electron(1);
export const UNITS = ["Units", `$\\hbar$ and the particle's mass are 1. For an electron with lengths in nanometres, one unit of energy is ${energy.toFixed(4)} eV and one unit of time is ${time.toFixed(2)} fs.`];
export const METHOD = ["Method", String.raw`This solves the time-dependent Schrödinger equation in two dimensions, $$i\,\partial_t\psi = -\tfrac12\nabla^2\psi + V\psi,$$ by split-step Fourier evolution on about 65,000 points, or up to a million where a graphics card does it. Waves that reach the edge are absorbed and still counted.`];
export const HEIGHT = ["Height and brightness", "Both follow $|\\psi|$, not $|\\psi|^2$, so that faint waves stay visible. Glass walls are drawn taller for a higher potential, but on their own scale. Floor lines are 10 units apart."];

/** The corners of a box, for what must fit in a picture. */
export const box = (x0, x1, y0, y1, h0, h1 = h0) => [y0, y1].flatMap((y) => [[x0, y, 0], [x0, y, h0], [x1, y, 0], [x1, y, h1]]);
export const slab = (x0, x1, y0, y1, height) => ({ outline: [[x0, y0], [x1, y0], [x1, y1], [x0, y1]], height });

/** The outline of something round. */
export const ring = ([x, y], r, n = 48) => Array.from({ length: n }, (_, i) => [x + r * Math.cos((2 * Math.PI * i) / n), y + r * Math.sin((2 * Math.PI * i) / n)]);

/** What each way to work it out costs, and how far it is off in the share that gets through: against the closed form, for walls and dips at both ends of the settings. tests/js/demos/sim.test.mjs has some of them. */
const calculation = [
  ["Automatic", { grid: "auto", steps: 1 }, (using) => ({ fine: "In our tests with walls and dips the share that gets through is right to 1% of the wave, and mostly to a third of that.", finest: "This graphics card has time for the finest grid." }[using?.grid] ?? "In our tests with walls and dips the share that gets through is right to 1.6% of the wave with the hardest, which are thin high walls and deep dips, and to 0.5% with others.")],
  ["Fastest", { grid: "coarse", steps: 1 }, "A sixteenth of the usual work. In our tests with walls and dips the share that gets through is off by up to 8% of the wave with thin high walls, and by 2% with others."],
  ["Faster", { grid: "usual", steps: 2 }, "Half the usual work: the wave moves in longer steps. In our tests with walls and dips the share that gets through is off by up to 3% of the wave."],
  ["Finer", { grid: "fine", steps: 2 }, "In our tests with walls and dips the share that gets through is right to 1% of the wave, and mostly to a third of that, for eight times the usual work. Without a graphics card the wave then moves slowly."],
];

export default define({
  name: "tunnelling",
  title: "Tunnelling",
  line: "A wave meets a wall too high to climb, and some of it gets through.",
  thumb: { from: 0.05, to: 0.95 },
  params: {
    shape: choice("Obstacle", [["wall", "Wall"], ["double", "Two walls"], ["pillar", "Pillar"], ["well", "A dip"]], "wall"),
    energy: range("Packet energy", [1.5, 9, 0.1], 4.5, { of: "energy", text: (v) => v.toFixed(1) }),
    height: range((p) => (p.shape === "well" ? "Depth of the dip" : "Wall height"), [0, 16, 0.25], 6, { of: "energy", text: (v) => v.toFixed(2) }),
    size: range((p) => ({ pillar: "Pillar radius", well: "Width of the dip" }[p.shape] ?? "Wall thickness"), [0.2, 3, 0.05], 0.5, { of: "length", text: (v) => v.toFixed(2) }),
    angle: range("Angle", [0, 40, 1], 0, { text: (v) => `${Math.round(v)}°` }),
    sigma: range("Spread of the packet", [1, 3, 0.1], TUNNEL.sigma, { of: "length", advanced: true, text: (v) => v.toFixed(1), note: "A narrow packet has a wide spread of energies." }),
    gap: range("Gap between the two walls", [0.5, 5, 0.1], TUNNEL.gap, { of: "length", advanced: true, text: (v) => v.toFixed(1), when: (p) => p.shape === "double" }),
    edge: range("Absorbing edge", [0, 8, 0.5], TUNNEL.edge, { of: "length", advanced: true, text: (v) => (v ? v.toFixed(1) : "none"), note: "With none, what leaves at one side comes back in at the other." }),
    ...onGrid(16),
  },
  // The clock runs from 0 to 1 over one pass, and about the same distance is covered on screen each second, whatever the energy.
  clock: { unit: "passes", real: { unit: "units of time", of: "time", per: (p, run) => run.scene.tEnd }, quick: { grid: "coarse" }, end: 1, rest: 0.8, most: 0.03, pace: (p, run) => 5.2 / Math.sqrt(2 * p.energy) / run.scene.tEnd },
  units: ANY,
  still: 0.38,
  heavy: true,
  calculation,
  simulate: (params, { gpu }) => new Pass(new Tunnelling({ ...params, gpu })),
  backends: ["js", "rust", "webgpu"],
  readings: ({ shares, expected }) => ({ ...shares, expected }),

  pictures: {
    stage: surface(({ frame, params }) => {
      const { edges } = frame;
      const tall = params.shape === "well" ? 0.12 : 0.8 + 0.45 * params.height; // a dip is marked on the floor
      const reach = TUNNEL.length[1] / 2;
      return {
        field: frame,
        relief: 6,
        gain: 2.2,
        corners: (up) => box(-18, 18, -11, 11, 4.5 * up),
        solids: params.height === 0
          ? []
          : params.shape === "pillar"
            ? [{ outline: ring([0, 0], edges[1], 64), height: tall }]
            : edges.flatMap((e, i) => (i % 2 ? [] : [slab(e, edges[i + 1], -reach, reach, tall)])),
      };
    }, {
      label: "A wavepacket meets a wall. Its height is the size of ψ and its colour the phase. Arrow keys turn the view.",
      flatLabel: "A wavepacket meets a wall, seen from above. Its brightness is the size of ψ and its colour the phase.",
      flatNotice: "No WebGL 2 in this browser, so this is the view from above.",
      above: true,
      home: (aspect) => (aspect > 1 ? { yaw: -0.5, pitch: 0.6, above: 0 } : { yaw: -0.95, pitch: 0.72, above: -Math.PI / 2 }),
    }),
  },

  tell: ({ shares, expected }, { shape, energy, height, angle }) => {
    const pillar = shape === "pillar";
    const forward = energy * Math.cos((angle * Math.PI) / 180) ** 2;
    return {
      story: height === 0
        ? "With no wall there is nothing to tunnel through. The packet only spreads as it moves."
        : pillar
          ? "The wave splits round the pillar and the two halves interfere behind it, while rings spread out from the front."
          : shape === "well"
            ? "A classical particle would run through a dip and only be faster there. The wave is partly turned back at both of its edges. When the two echoes cancel, all of it gets through, as slow electrons do through a noble gas. Change the depth to find that."
          : shape === "double"
            ? "Two thin walls make a trap. At the right energy the waves inside build up, and the pair lets through more than you would expect from one wall after another."
            : forward < height
              ? "The packet has too little energy to climb the wall, so a classical particle would always bounce. Part of the wave gets through anyway."
              : "The packet has enough energy to clear the wall, so a classical particle would never bounce. Part of the wave turns back anyway.",
      figure: [percent(shares.beyond), pillar ? "past the pillar" : shape === "double" ? "through both walls" : shape === "well" ? "across the dip" : "through the wall"],
      bar: { value: shares.beyond, mark: expected },
      rows: [
        ["Closed form for this packet", expected === null ? null : percent(expected)],
        ["Still inside", percent(shares.inside)],
        ["In front", percent(shares.before)],
      ],
    };
  },
  words: [STORY, "In front of the wall, the incoming and reflected waves overlap and stand in ridges half a wavelength apart."],
  leavesOut: "One particle without spin, slow against light, in two dimensions. The wall is a fixed hill in the potential and has no atoms of its own, so it takes no energy from the particle and gives it none.",
  notes: [UNITS, METHOD, COLOUR, HEIGHT, ["The closed-form figure", String.raw`It averages the exact transmission of a straight wall over the packet's spread of momentum. For one energy $E$ towards a wall of height $V > E$ and thickness $a$ that is $$T = \left(1 + \frac{V^2\sinh^2\kappa a}{4E(V - E)}\right)^{-1}, \quad \kappa = \sqrt{2(V - E)}.$$ The simulation agrees to half a percentage point, and to 1.6 with thin high walls and deep dips. A finer calculation halves that.`]],
});
