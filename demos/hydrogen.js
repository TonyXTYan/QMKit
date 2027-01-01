// Hydrogen's electron in one state or two at once, as a cloud coloured by phase.

import { STORY, choice, define, range } from "./kit/define.js";
import { disc, pixels, polyline } from "./kit/draw.js";
import { canvas, cloud } from "./kit/pictures.js";
import { paint } from "./kit/plain.js";
import { GAIN } from "./kit/volume.js";
import { AtomRun, atomicUnits } from "./parts/sim.js";

const units = atomicUnits();
const NAMES = [["1s", "1s"], ["2s", "2s"], ["2p0", "2p₀"], ["2p1", "2p₁"], ["3p0", "3p₀"], ["3d0", "3d₀"], ["3d1", "3d₁"], ["3d2", "3d₂"], ["4f0", "4f₀"], ["4f2", "4f₂"]];
const single = (p) => p.second === "none" || p.second === p.first;
const swingOf = (atom) => (atom.swing ? Math.max(...atom.swing.map((v) => Math.hypot(v.re, v.im))) : 0);
const femtoseconds = (atom) => atom.period && atom.period * units.time;
const nanometres = (atom) => units.hc / (Math.abs(atom.turn) * units.energy);

export default define({
  name: "hydrogen",
  title: "Hydrogen",
  line: "In a mix of two states the electron's cloud swings from side to side.",
  thumb: { from: 0, to: 1, fade: 0 },
  params: {
    first: choice("One state", NAMES, "2p0", { note: "The number is the level: the higher, the larger the cloud and the looser the electron. The letter says how much it turns round the nucleus: $s$ not at all, then $p$, $d$ and $f$ by one step more each. The small number is how much of that is round $z$. So $1s$ is a round ball, $2p_0$ has one lobe up and one down, and $2p_1$ is a ring round $z$ whose colours run through once." }),
    second: choice("Plus another", [["none", "None"], ...NAMES], "3d0"),
    share: range("Share of the second", [5, 95, 5], 50, { text: (v, p) => (single(p) ? "" : `${Math.round(v)}%`), off: single }),
    gain: range("How soon the cloud turns solid", [2, 80, 1], GAIN, { advanced: true, log: true, look: true, note: "Low values let you see through it, and high ones bring out its faint parts." }),
    cut: range("Leave out what is thin", [0, 60, 1], 0, { advanced: true, look: true, text: (v) => (v ? `below ${v}%` : "nothing") }),
    field: range("Magnetic field along $z$", [0, 100, 1], 0, {
      advanced: true, text: (v) => (v ? `${Math.round(v)} T` : "none"), note: "It shifts each state by $m$ × 58 µeV for every tesla. Two states of one level then beat after all, and the cloud turns about the field: try $2p_0$ with $2p_1$. The strongest steady magnets reach 45 T. Spin is left out.",
    }),
  },
  presets: {
    "The ground state": { first: "1s", second: "none", share: 50 },
    "Swings and shines: 1s and 2p": { first: "1s", second: "2p0", share: 50 },
    "Goes round: 1s and 2p₁": { first: "1s", second: "2p1", share: 50 },
    "Breathes and stays dark: 1s and 2s": { first: "1s", second: "2s", share: 50 },
    "Lopsided and still: 2s and 2p": { first: "2s", second: "2p0", share: 50 },
  },
  // One swing takes 4.5 seconds to watch, whatever its real length. A single energy has nothing to count.
  clock: { unit: "beats", real: { unit: "fs", per: (p, run) => femtoseconds(run.atom) }, step: 0.05, pace: (p, run) => (run.atom.period ? 1 / 4.5 : 0) },
  still: 0.15,
  simulate: (params) => new AtomRun(params),
  readings: ({ atom, mean }) => ({ energies: atom.energies.map((e) => e * units.energy), period: femtoseconds(atom), swing: swingOf(atom), x: mean[0], z: mean[2] }),
  again: { label: "Straighten the view", straighten: true },
  pictures: {
    stage: cloud(({ frame: { atom, beat }, params }) => ({ atom, beat, gain: params.gain, cut: (0.6 * params.cut) / 100, pins: [{ text: "z", at: [0, 0, 0.78] }] }), slice, {
      home: () => ({ yaw: 0.45, pitch: 0.2 }),
      spin: 0.1, // radians a second, while it plays
      label: "The electron of a hydrogen atom as a glowing cloud, coloured by phase. Arrow keys turn the view.",
      flatLabel: "A slice through a hydrogen atom, with the electron's wavefunction coloured by phase.",
      flatNotice: "No WebGL 2 in this browser, so this is a slice through the nucleus, with x across and z up.",
    }),
    chart: canvas(chart, { label: "The electron's mean position along z and x over one beat" }),
  },
  words: [STORY, "The electron is a cloud of possible places. Opposite colours have opposite sign, and where they meet the electron is never found."],
  tell: ({ atom, alone, mean }) => {
    const swing = swingOf(atom);
    const fs = femtoseconds(atom);
    const off = Math.hypot(...mean);
    const nm = fs && nanometres(atom);
    return {
      story: alone
        ? "In a state of one energy only the phase turns, all of it together, so the cloud stands still for ever. Its colour still shows how the phase winds round the atom."
        : !fs
          ? "Both states have the same energy, so they never slip out of step. The cloud stays lopsided and still, which is how an electric field deforms an atom."
          : swing > 1e-9
            ? "Two energies at once, and the cloud swings from side to side. The moving charge is a tiny aerial, and it swings at exactly the frequency of the light the atom gives off when it drops from one level to the other."
            : "The cloud changes shape as the two states slip past each other, but its middle never moves. With no swinging charge, this jump gives off almost no light: it is a forbidden one.",
      figure: fs ? fs < 1e3 ? [fs.toFixed(fs < 1 ? 3 : 2), "femtoseconds for one full beat"] : [(fs / 1e3).toPrecision(3), "picoseconds for one full beat"] : ["still", alone ? "one energy, so nothing beats" : "the two energies are equal"],
      key: "The electron's mean position over one beat. Line: along $z$. Dashed: along $x$.",
      rows: [
        ["Energies", [...new Set(atom.energies.map((e) => `−${Math.abs(e * units.energy).toFixed(2)} eV`))].join(" and ")],
        ["Light of the same frequency", !fs ? "none" : nm < 1e5 ? `${nm.toFixed(nm < 200 ? 1 : 0)} nm` : `${(nm / 1e6).toPrecision(3)} mm`],
        ["Swing of the mean position", fs ? (swing > 1e-9 ? `${swing.toFixed(2)} a₀ either way` : "none") : off > 1e-9 ? `none, it stays ${off.toFixed(2)} a₀ off centre` : "none"],
        ["Width of the cloud shown", `${Math.round(2 * atom.radius)} a₀, or ${(2 * atom.radius * units.length).toFixed(1)} nm`],
      ],
    };
  },
  leavesOut: "The electron's spin, relativity and the motion of the nucleus, which together shift the real levels by less than a tenth of a per cent. So is the part of a magnetic field's effect that grows as its square. Nor does the electron give off light here and fall to a lower state.",
  notes: [
    ["The states", "Exact states of an electron round a fixed nucleus, without spin or relativity. A magnetic field, if there is one, adds only the energy of the orbit in it, which is linear in the field. The small numbers are $m$, the turns of phase round $z$."],
    ["The picture", "Brightness follows |ψ|², counted from its value where the electron is likeliest to be, so the bright centre of an $s$ state is cut short. The phase that both states share is taken out."],
    ["Time", "One beat is slowed down to 4.5 seconds, whatever its real length."],
  ],
});

/** Without WebGL 2: the plane through the nucleus that holds x and z, as a square in the middle. */
function slice(c, { frame: { atom, at }, look, keep }, [width, height]) {
  const n = 180;
  const side = Math.min(width, height) * 0.96;
  const rows = atom.slice(at, n);
  const up = new Float32Array(rows.length); // its rows run up from the bottom, and a picture's run down
  for (let j = 0; j < n; j++) up.set(rows.subarray(2 * n * j, 2 * n * (j + 1)), 2 * n * (n - 1 - j));
  pixels(c, {
    width: n, height: n, at: [(width - side) / 2, (height - side) / 2, side, side], keep,
    fill: (out) => paint(up, out, { gain: 3.2, size: (v) => v, look }),
  });
  return [{ text: "z", at: [0.5, 0.035] }];
}

function chart(c, { frame: { atom, mean }, t, theme, w, h }) {
  const top = Math.max(swingOf(atom) * 1.15, 1e-3 * atom.radius);
  const y = (v) => h / 2 - (v / top) * (h / 2 - 3);
  polyline(c, [[0, h / 2], [w, h / 2]], theme.rule, 1);
  const curve = (axis) => Array.from({ length: 161 }, (_, i) => [(i / 160) * w, y(atom.mean((i / 160) * (atom.period ?? 0))[axis])]);
  polyline(c, curve(0), theme.soft, 2, [5, 5]);
  polyline(c, curve(2), theme.strong, 2);
  if (!atom.period) return;
  const x = (t % 1) * w;
  polyline(c, [[x, 0], [x, h]], theme.veil(0.45), 1);
  disc(c, x, y(mean[0]), 4.5, theme.soft);
  disc(c, x, y(mean[2]), 4.5, theme.strong);
}
