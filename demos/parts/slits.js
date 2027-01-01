// The double slit, built up one detection at a time: on its own, and with a solenoid behind its wall whose field no electron ever enters.

import { COLOUR } from "../kit/colour.js";
import { STORY, choice, define, onGrid, range } from "../kit/define.js";
import { count, percent, polyline } from "../kit/draw.js";
import { canvas, surface } from "../kit/pictures.js";
import { SCREEN, SLITS, SlitRun } from "./sim.js";
import { ANY, ELECTRONS } from "./units.js";
import { HEIGHT, METHOD, UNITS, box, ring, slab } from "../tunnelling.js";

const { reach: REACH, tall: TALL, bins: BINS } = SCREEN;

const two = (v) => v.toFixed(2);
const wave = range("Wavelength", [1.1, 2.4, 0.05], 1.25, { of: "length", text: two });
const fired = (words, rates) => choice(words, rates.map((n) => [n, count(n)]), 1000);

const DETECTIONS = ["Detections", "The screen is an absorbing layer. Each dot's position along it is drawn at random from the probability absorbed there. Its height on the screen means nothing and only keeps dots from overlapping, because the simulation has no third dimension. Most particles hit the wall and leave no dot."];

const more = {
  beam: range("Spread of the packet along the wall", [1.5, 6, 0.1], SLITS.sigma[1], { of: "length", advanced: true, text: (v) => v.toFixed(1), note: "A narrow one lights the slits unevenly, and fewer particles meet the wall." }),
  ...onGrid(8),
};
// How far off each choice is, as the share of the dots that land elsewhere than on a grid four times as fine, over eighteen settings of the two labs: docs/demos.md has the numbers.
const NEAR = "up to 4 dots in 100 land elsewhere than on a much finer grid.";
const narrow = (params, least) => (params?.width < least ? " Slits this narrow let far too few through here." : "");
const calculation = [
  ["Automatic", { grid: "auto", steps: 1 }, (using, params) => ({ fine: "Fewer than 1 dot in 100 lands elsewhere than on a still finer grid.", finest: "This graphics card has time for the finest grid, which the others are measured against." }[using?.grid] ?? `In our tests ${NEAR}${narrow(params, 0.6)}`)],
  ["Fastest", { grid: "coarse", steps: 1 }, (using, params) => `A ninth of the usual work. In our tests up to 15 dots in 100 land elsewhere than on a much finer grid, most of them with a short wave.${narrow(params, 0.9)}`],
  ["Faster", { grid: "usual", steps: 2 }, (using, params) => `Half the usual work, and the dots land just as well: ${NEAR} The wave moves in longer steps.${narrow(params, 0.6)}`],
  ["Finer", { grid: "fine", steps: 2 }, "Fewer than 1 dot in 100 lands elsewhere than on a still finer grid, for five times the usual work. Without a graphics card the wave then moves slowly."],
];
/** What both have in common. `tube` says whether the coil is there. */
const slits = (tube, { settings, ...its }) => define({
  // A pass takes about nine seconds to watch, whatever the wavelength.
  clock: { unit: "passes", real: { unit: "units of time", of: "time", per: (p, run) => run.period * run.beat }, quick: { grid: "coarse" }, step: 0.05, most: 0.03, whole: true, pace: (p, run) => (5.6 * p.wave) / (2 * Math.PI) / (run.period * run.beat) },
  units: tube ? ELECTRONS : ANY,
  still: 0.35,
  print: 3.4, // by then there are dots
  heavy: true,
  calculation,
  backends: ["js", "rust", "webgpu"],
  simulate: (p, { random, gpu }) => {
    const run = new SlitRun({ ...settings(p), gpu }, { rate: p.rate, random });
    run.set = (now, changed) => {
      run.rate = now.rate; // from the next pass on
      return changed.every((k) => k === "rate");
    };
    return run;
  },
  readings: ({ hits, fired, fringe, shift, inTube }) => ({ hits, fired, fringe, ...(tube && { shift, inTube }) }),
  again: { label: "Clear the screen", act: "clear", play: false },
  sound: {
    says: "A drop for each dot, its pitch and its side by where on the screen the dot lands: low at one end, high at the other. Dots come at random, but not at every pitch. The gaps you hear between groups of pitches are the dark fringes.",
    hear: ({ frame, t }, was) => {
      const before = Math.min(was.frame.hits, SCREEN.room);
      const fresh = Math.min(frame.hits, SCREEN.room) - before;
      return Array.from({ length: Math.max(fresh, 0) }, (_, i) => {
        const at = frame.dots[3 * (before + i) + 1] / REACH;
        return { body: "tick", pitch: 700 * 2 ** (1.4 * at), seconds: 0.09, side: 0.8 * at, loud: 0.22, t: was.t + ((t - was.t) * (i + 0.5)) / fresh };
      });
    },
  },
  pictures: {
    stage: surface(({ frame, params }) => {
      const [a, b] = SLITS.wall;
      const solids = [];
      let from = -REACH;
      for (const [lo, hi] of [...frame.slits].sort((p, q) => p[0] - q[0])) {
        solids.push(slab(a, b, from, lo, 5));
        from = hi;
      }
      solids.push(slab(a, b, from, REACH, 5));
      if (tube) {
        const { at, radius, shield } = SLITS.tube;
        solids.push({ outline: ring(at, shield), height: 7.5 });
        solids.push({ outline: ring(at, radius), height: 9, light: 0.12 + 0.3 * Math.min(Math.abs(params.flux), 2) });
      }
      return {
        field: frame, solids, dots: frame.dots,
        screen: { x: SLITS.screen, y0: -REACH, y1: REACH, height: TALL },
        relief: 5,
        gain: 4,
        corners: (up) => [...box(-15, 0, -REACH + 6, REACH - 6, (tube ? 5 : 2) * up), ...box(SLITS.screen, SLITS.screen, -REACH, REACH, TALL * up)],
      };
    }, {
      cut: SLITS.screen,
      above: true,
      home: (aspect) => (aspect > 1 ? { yaw: -0.78, pitch: 0.5, above: 0 } : { yaw: -0.9, pitch: 0.62, above: -Math.PI / 2 }),
      label: `A wavepacket passes two slits${tube ? " on either side of a shielded coil" : ""} and reaches an upright screen, where detections build up as dots. Arrow keys turn the view.`,
      flatLabel: `A wavepacket passes two slits${tube ? " on either side of a shielded coil" : ""}, seen from above, and reaches a screen laid flat, where detections build up as dots.`,
      flatNotice: "No WebGL 2 in this browser, so this is the view from above, with the detector screen laid flat.",
    }),
    chart: canvas(chart, {
      label: `Dots counted along the screen, with the computed probability as a line${tube ? " and the same with no flux as a dashed line" : ""}`,
    }),
  },
  ...its,
});

/** Bars for the dots counted, and as a line the chance they are drawn from, scaled to them. */
function chart(c, { frame, theme, w, h }) {
  const { grid, curve, bins, hits, without, finished } = frame;
  const total = curve.reduce((s, v) => s + v, 0);
  const scale = ((hits || 1) / Math.max(total, 1e-12)) * ((2 * REACH) / BINS / grid.dy);
  const trace = (p) => {
    const out = [];
    for (let j = 0; j < grid.ny; j++) if (Math.abs(grid.y[j]) <= REACH) out.push([((grid.y[j] + REACH) / (2 * REACH)) * w, p[j] * scale]);
    return out;
  };
  const line = trace(curve);
  const other = without && finished ? trace(without) : [];
  const top = Math.max(...bins, ...line.map((p) => p[1]), ...other.map((p) => p[1]), 1e-9) * 1.06;
  const y = (v) => h - 1 - (v / top) * (h - 4);
  const step = w / BINS;
  c.fillStyle = theme.rule;
  c.fillRect(0, h - 1, w, 1);
  c.fillStyle = theme.bar;
  bins.forEach((n, i) => c.fillRect(i * step + 0.5, y(n), step - 1, h - 1 - y(n)));
  if (total < 1e-6) return;
  const place = (points) => points.map(([x, v]) => [x, y(v)]);
  if (other.length) polyline(c, place(other), theme.soft, 1.5, [4, 4]);
  polyline(c, place(line), theme.strong, 2);
}
const dotted = ({ hits, fired, flying }) => [count(hits), `dots from ${count(fired)} fired${flying ? ", the latest still in flight" : ""}`];
const key = ({ finished }) => `Bars count dots along the screen. The line is the probability they are drawn from${finished ? "" : ", still arriving"}.`;

export const doubleSlit = slits(false, {
  name: "double-slit",
  title: "Double slit",
  line: "Particles land one at a time, and fringes build up out of the dots.",
  thumb: { from: 2, to: 4, seconds: 7 },
  settings: ({ open, slits, separation, width, wave, beam, grid, steps }) => ({ open, count: slits, separation, width, k: (2 * Math.PI) / wave, beam, grid, steps }),
  params: {
    open: choice("Slits open", [["both", "Both"], ["upper", "Far one"], ["lower", "Near one"]], "both"),
    rate: fired("Particles fired each pass", [10, 100, 1000, 10000]),
    separation: range("Slit separation", [3, 10, 0.25], 6, { of: "length", text: two }),
    width: range("Slit width", [0.5, 2.5, 0.1], 1.2, { of: "length", text: (v) => v.toFixed(1) }),
    wave,
    slits: range("Slits when all are open", [2, 5, 1], 2, { advanced: true, whole: true, when: (p) => p.open === "both", note: "With more slits this is a grating. The screen is too near for the pattern of a textbook, which needs a far one. This close, a grating draws images of itself. Spread the packet along the wall so that it lights all of them." }),
    ...more,
  },
  words: ["Every dot is one particle, found at a random place with probability $|\\psi|^2$. No dot shows a pattern. The fringes only appear as the dots pile up.", STORY],
  tell: (frame, { open, slits, separation, wave }, say) => ({
    story: open === "both" && slits > 2 ? "This close behind several slits the wave draws them again. Where the screen stands a whole Talbot length behind the wall, there is a bright band behind each slit. At half of it the bands stand between them, and in between they are finer." : "Close one slit and the dark bands fill in.",
    figure: dotted(frame),
    key: key(frame),
    rows: open === "both" && slits > 2
      ? [["From the wall to the screen", say(SLITS.screen - SLITS.wall[1], "length")], ["Talbot length, $2d^2/\\lambda$", say((2 * separation ** 2) / wave, "length")]]
      : [["Fringe spacing, $\\lambda D/d$", open === "both" ? say(frame.fringe, "length") : "one slit, no fringes"]],
  }),
  leavesOut: "One particle without spin, slow against light, in two dimensions. The wall only stops the wave, and nothing on the way, such as gas or stray light, spoils the fringes.",
  notes: [UNITS, METHOD, COLOUR, HEIGHT, DETECTIONS],
});

export const aharonovBohm = slits(true, {
  name: "aharonov-bohm",
  title: "Aharonov–Bohm effect",
  tab: "Aharonov–Bohm",
  line: "A magnetic field that the electron never meets still moves its fringes.",
  thumb: { from: 2, to: 4, seconds: 7 },
  settings: ({ flux, charge, separation, wave, beam, grid, steps }) => ({ flux: flux * charge, separation, k: (2 * Math.PI) / wave, beam, grid, steps }),
  params: {
    flux: range("Flux in the coil", [0, 2, 0.05], 0.5, { text: (v) => `${v.toFixed(2)} $h/e$` }),
    separation: range("Slit separation", [4, 10, 0.25], 6, { of: "length", text: two }),
    wave,
    rate: fired("Electrons fired each pass", [100, 1000, 10000]),
    charge: choice("What is fired", [[1, "Electrons"], [2, "Pairs of electrons, charge $2e$"]], 1, { advanced: true, whole: true, note: "Twice the charge turns twice as far for the same flux, so half a flux quantum already brings the fringes back. That the flux in a superconductor comes in steps of $h/2e$ is how its pairs were found. The wavelength stays as you set it, and times go by the mass of one electron." }),
    ...more,
  },
  words: ["A long coil stands inside the wall, between the slits, in a sleeve the electron cannot enter. All of its magnetic field is inside the coil. Where the electron goes there is none, and yet the flux moves the fringes.", STORY],
  tell: (frame, { flux: coil, charge }, say, flux = coil * charge) => ({
    story: flux === 0
      ? "With no current in the coil this is an ordinary double slit."
      : flux % 1 === 0
        ? "A whole number of flux quanta, for this charge, turns the two paths against each other by full circles, so the fringes are back where they were."
        : flux % 1 === 0.5
          ? "Half a flux quantum, for this charge, puts the two paths exactly out of step. Where the brightest band was, there is now a dark one."
          : "The two paths pick up different phases as they pass the coil on either side, so the fringes slide along under the same envelope.",
    figure: dotted(frame),
    key: `${key(frame)} Dashed: the same with no flux.`,
    rows: [
      [`Phase between the paths, $${charge === 2 ? "4" : "2"}\\pi e\\Phi/h$`, `${Math.round(360 * flux) % 360}°`],
      ["Fringe shift in the simulation", frame.finished ? `${Math.round(frame.shift ?? 0) % 360}°` : "after one pass"],
      ["Chance of being in the field", frame.inTube < 1e-6 ? "less than 1 in a million" : percent(frame.inTube)],
    ],
  }),
  leavesOut: "One particle without spin, slow against light, in two dimensions, so the coil is as long as you like and no field comes out at its ends. Electrons never meet each other, and a pair counts as one particle with twice the charge.",
  notes: [
    UNITS, METHOD, COLOUR, HEIGHT, DETECTIONS,
    ["The coil", "The coil's vector potential $\\mathbf{A}$ is in the equation, where the charge $q$ turns $-i\\nabla$ into $-i\\nabla - q\\mathbf{A}$. The flux is not put into the fringes by hand. The coil's field is uniform out to a radius of 0.5, inside a sleeve of radius 1.1. Both are drawn at the right width and an arbitrary height. Flux is in units of $h/e$, about 4.14 × 10⁻¹⁵ Wb."],
    ["Colour and gauge", "The colour of $\\psi$ depends on the choice of gauge, here the symmetric one. Its brightness and the dots do not."],
  ],
});
