// A cloud of metastable helium-4, cooled until it condenses, or let go to fly. The hill is what a camera beside the cloud would see. Only the
// condensate has a phase, so only the condensate has a colour.

import { qm } from "./kit/qm.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { count, disc, percent, polyline } from "./kit/draw.js";
import { canvas, surface } from "./kit/pictures.js";

const SI = qm.units.SI;
const BOLTZMANN = 1.380649e-23;
export const HELIUM = { m: 6.6464731e-27, a: 7.512e-9 }; // kg, and the scattering length of two atoms with their spins alike, m
export const ATOMS = 5e5;
const RADIAL = 400; // Hz, the trap's pull across its axis
const N = 160;
const SIDE = 20; // of the floor, in the scene's own units
const RELIEF = 11;
export const RAMP = [1.35, 0.12]; // shares of the critical temperature, from the start of the cooling to its end

export const trapOf = ({ shape, push, atoms = ATOMS, across = RADIAL, scattering = 1e9 * HELIUM.a }) => {
  const radial = 2 * Math.PI * across;
  return qm.condensate.trap({ atoms, axial: shape * radial, radial, a: push === "yes" ? 1e-9 * scattering : 0, m: HELIUM.m, hbar: SI.hbar });
};

export class Cooling {
  t = 0;
  constructor(params, { random = Math.random } = {}) {
    this.phase = 2 * Math.PI * random(); // which one a condensate gets is chance, and only differences between two can be seen
    this.#take(params);
  }
  #take(params) {
    this.params = params;
    this.trap = trapOf(params);
    this.wide = this.#window(params.mode === "cool" ? params.flight : 0);
    // While it cools, every picture is on one scale, or the spike would not grow.
    this.peak = this.#peak(RAMP[1], params.flight);
  }
  set(params) {
    this.#take(params);
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  get now() {
    const { mode, temperature, flight } = this.params;
    const s = this.t;
    return mode === "cool" ? { t: RAMP[0] + s * (RAMP[1] - RAMP[0]), flight } : { t: temperature / 100, flight: flight * s };
  }
  /** Half the side of the picture, in metres. */
  #window(flight) {
    const { mode, temperature } = this.params;
    if (mode === "cool") return 3.1 * Math.max(...this.trap.cloud(1, flight / 1000));
    const t = temperature / 100;
    const core = t < 1 ? Math.max(...this.trap.core(t, flight / 1000)) * (this.trap.a ? 1.25 : 3) : 0;
    return Math.max(core, 1.7 * Math.max(...this.trap.cloud(t, flight / 1000)));
  }
  #peak(t, flight) {
    const { thermal, core } = this.trap.column([0], [0], { t, flight: flight / 1000 });
    return thermal[0] + core[0];
  }
  frame() {
    const { trap, params, phase } = this;
    const { t, flight } = this.now;
    const flying = params.mode === "fly";
    const half = flying ? this.#window(flight) : this.wide;
    const axis = Float64Array.from({ length: N }, (_, i) => (2 * (i + 0.5)) / N - 1);
    const metres = axis.map((v) => v * half);
    const { thermal, core } = trap.column(metres, metres, { t, flight: flight / 1000 });
    const peak = flying ? this.#peak(t, flight) : this.peak;
    const data = new Float32Array(2 * N * N);
    for (let i = 0; i < N * N; i++) {
      const all = thermal[i] + core[i];
      data[2 * i] = Math.sqrt(all / peak);
      data[2 * i + 1] = all > 0 ? core[i] / all : 0;
    }
    const share = trap.fraction(t);
    const ratio = ([a, r]) => a / r;
    const places = axis.map((v) => (v * SIDE) / 2);
    const step = SIDE / N;
    return {
      grid: { nx: N, ny: N, dx: step, dy: step, x: [places[0]], y: [places[0]] }, data, phase, t, flight, half, share, kelvin: (trap.kTc * t) / BOLTZMANN,
      core: share > 0 ? ratio(trap.core(t, flight / 1000)) : null, cloud: ratio(trap.cloud(t, flight / 1000)), critical: trap.kTc / BOLTZMANN,
      fractions: flying ? null : Array.from({ length: 71 }, (_, i) => [0.02 * (i + 1), trap.fraction(0.02 * (i + 1))]),
      ratios: flying ? Array.from({ length: 49 }, (_, i) => {
        const at = (params.flight * i) / 48000;
        return [i / 48, share > 0 ? ratio(trap.core(t, at)) : null, ratio(trap.cloud(t, at))];
      }) : null,
    };
  }
}

const long = (metres) => (metres < 1e-3 ? `${Math.round(metres * 1e6)} µm` : `${(metres * 1e3).toFixed(1)} mm`);

export default define({
  name: "condensate",
  title: "Bose–Einstein condensation",
  tab: "Condensation",
  thumb: { from: 0, to: 1, seconds: 6, hold: 1 },
  line: "Cool a cloud of helium and one sharp wave rises out of the hill.",
  params: {
    mode: choice("Watch it", [["cool", "Cool down"], ["fly", "Fly apart"]], "cool"),
    push: choice("The atoms", [["yes", "Push each other away"], ["no", "Ignore each other"]], "yes"),
    temperature: range("Temperature", [10, 140, 1], 45, { text: (v) => `${Math.round(v)}% of critical`, off: (p) => p.mode === "cool" }),
    flight: range("Time of flight", [1, 20, 0.5], 10, { text: (v) => `${v.toFixed(1)} ms` }),
    shape: range("Pull along the axis, against across it", [0.1, 3, 0.05], 0.2, { text: (v) => v.toFixed(2) }),
    atoms: range("Atoms", [1e4, 1e7, 1e4], ATOMS, { advanced: true, whole: true, log: true, text: count }),
    across: range("The trap's frequency across its axis", [50, 2000, 10], RADIAL, { advanced: true, text: (v) => `${Math.round(v)} Hz` }),
    scattering: range("Scattering length, which sets how hard they push", [0.5, 20, 0.001], 1e9 * HELIUM.a, { advanced: true, text: (v) => `${v.toFixed(1)} nm`, off: (p) => p.push === "no", note: "7.5 nm is that of metastable helium-4." }),
  },
  presets: { "The famous picture": { mode: "cool", push: "yes", flight: 10, shape: 0.2 }, "Inside out": { mode: "fly", temperature: 30, shape: 0.2, flight: 12, push: "yes" } },
  clock: { unit: "of the run", end: 1, rest: 2.5, step: 0.05, pace: () => 1 / 11 },
  still: 0.85,
  scrub: { label: "How far along", step: 0.002, text: (t) => `${Math.round(100 * t)}%` },
  simulate: (p, more) => new Cooling(p, more),
  readings: ({ t, flight, share, kelvin, core, cloud }) => ({ temperature: t, flight, fraction: share, kelvin, core, cloud }),

  pictures: {
    stage: surface(({ frame }) => ({
      field: frame,
      hue: frame.phase,
      relief: RELIEF,
      gain: 3.4,
      corners: (up) => [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([x, y]) => [x * SIDE * 0.5, y * SIDE * 0.5, 0]).concat([[0, 0, RELIEF * up], [-0.62 * SIDE, 0, 0], [0, -0.58 * SIDE, 0]]),
      pins: [{ text: "along the axis", at: [0, -0.56 * SIDE, 0] }, { text: "across", at: [-0.56 * SIDE, 0, 0] }],
    }), {
      lines: SIDE / 10,
      part: true,
      above: true,
      home: () => ({ yaw: -0.62, pitch: 0.42, above: 0 }),
      spin: 0.05,
      label: "The density of a cloud of atoms as a landscape: a low grey hill, out of which a sharp coloured peak rises as it cools. Arrow keys turn the view.",
      flatLabel: "The density of a cloud of atoms from straight above, grey where it is thermal and coloured where it has condensed.",
      flatNotice: "No WebGL 2 in this browser, so this is the cloud from straight above.",
    }),
    chart: canvas(chart, { label: "While cooling, the condensed share against temperature. While flying, how long the cloud is along the axis against across it, over time." }),
  },

  words: [STORY, "The colour is the condensate's phase. A thermal cloud has none, so it stays grey. In the trap all the condensed atoms share a single one, and which one is a matter of chance, new in every run."],
  tell: ({ t, flight, half, share, kelvin, core, critical }, p) => {
    const flying = p.mode === "fly";
    return {
      story: flying
        ? share === 0
          ? "Above the critical temperature there is only the thermal cloud. Let go, it flies apart the same way in every direction and ends up round, whatever the shape of the trap."
          : Math.abs(Math.log(p.shape)) < 0.12
            ? "This trap pulls almost equally in every direction, so there is no narrow way out, and the condensate stays round. Give the trap a longer shape to see it turn inside out."
          : Math.log(core) / Math.log(1 / p.shape) > 0.8
            ? "The trap has just been switched off, and the condensate still has the trap's shape."
            : p.push === "yes"
              ? "The atoms push hardest where they were squeezed most. So the condensate shoots out the narrow way, and its shape turns inside out. An ordinary warm cloud ends up round, so this was one of the first signs that atoms had condensed."
              : "Even without any push, a wave that was squeezed more in one direction spreads faster that way, by the uncertainty principle. So the shape still turns inside out."
        : t > 1
          ? "Too warm to condense. The atoms spread over very many states of the trap, and after the flight they make one smooth, round hill."
          : share < 0.12
            ? "Below the critical temperature the atoms crowd into the lowest state of the trap, although each of them could have the energy for many others. A spike starts to grow out of the hill."
            : share < 0.8
              ? `A peak on a hill: two clouds in one place. The peak is a single wave with ${count(Number((share * p.atoms).toPrecision(1)))} atoms or so in it. The hill is the rest, still warm.`
              : "Nearly every atom is in the one wave now. What is left of the hill hardly shows.",
      figure: [percent(share), "of the atoms are condensed"],
      key: flying ? "Length along the axis over length across. Line: condensate. Dashed: thermal cloud. The faint line is a round cloud." : "Condensed share against temperature. Line: these atoms. Dashed: atoms that ignore each other, 1 − (T/Tc)³.",
      rows: [
        ["Temperature", `${(1e6 * kelvin).toFixed(2)} µK, ${Math.round(100 * t)}% of critical`],
        ["Critical temperature", `${(1e6 * critical).toFixed(2)} µK`],
        ["Time of flight", `${flight.toFixed(1)} ms`],
        ["Side of the picture", long(2 * half)],
        ["Condensate, along over across", core === null ? "none yet" : core.toFixed(2)],
      ],
    };
  },
  notes: [
    ["The atoms", "Helium-4 atoms in their metastable state: half a million in a trap of 400 Hz across its axis, unless the advanced settings say otherwise. The thermal cloud is an ideal Bose gas. The condensate has its Thomas–Fermi shape, and grows in flight by the equations of Castin and Dum (Physical Review Letters 77, 5315, 1996)."],
    ["What is left out", "Interactions push some atoms out of the condensate, and that is counted to first order. They also move the critical temperature down a little and dent the thermal cloud, and that is not. Nor is the small effect of having half a million atoms rather than infinitely many, or the loss of atoms that real cooling needs."],
    ["The picture", "Height is the square root of the number of atoms in line with the camera, so that the hill still shows beside the peak. While the cloud cools all pictures share one scale. While it flies each is scaled to its own peak, and the frame grows with the cloud. The flight also winds the condensate's phase up from its middle outwards, in rings far too fine to show, so the colour is that of the middle. Anderson and others made the first such pictures, with rubidium, in 1995 (Science 269, 198)."],
  ],
});

function chart(c, { frame, params, w, h, theme }) {
  const { fractions, ratios, t, share, core, cloud } = frame;
  if (fractions) {
    const [x, y] = [(v) => 5 + (v / 1.4) * (w - 10), (v) => h - 5 - v * (h - 12)];
    polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
    polyline(c, Array.from({ length: 51 }, (_, i) => [x(i / 50), y(1 - (i / 50) ** 3)]), theme.soft, 1.5, [5, 5]);
    polyline(c, fractions.map(([a, b]) => [x(a), y(b)]), theme.strong, 2);
    disc(c, x(t), y(share), 5, theme.strong);
    return;
  }
  const values = ratios.flatMap(([, a, b]) => (a === null ? [b] : [a, b]));
  const [low, high] = [Math.log(Math.min(...values, 0.8)), Math.log(Math.max(...values, 1.25))];
  const [x, y] = [(s) => 5 + s * (w - 10), (v) => h - 7 - ((Math.log(v) - low) / (high - low)) * (h - 14)];
  polyline(c, [[0, y(1)], [w, y(1)]], theme.rule, 1);
  polyline(c, ratios.map(([s, , b]) => [x(s), y(b)]), theme.soft, 1.5, [5, 5]);
  if (core !== null) polyline(c, ratios.map(([s, a]) => [x(s), y(a)]), theme.strong, 2);
  disc(c, x(frame.flight / params.flight), y(core ?? cloud), 5, theme.strong);
}
