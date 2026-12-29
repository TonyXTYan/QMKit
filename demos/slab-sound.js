// One free sound wave in two slabs, and the stationary energy of one quadrature under noisy feedback.
// Lengths in the reference thickness, ℏ = m = 1. See docs/slab-sound.md for the two experiments.

import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";

/** Project the contact interaction onto the normalised axial wave. The density counts atoms per area. */
export function slabMode({ height, coupling, density, k, profile }) {
  const overlap = (profile === "periodic" ? 1 : 1.5) / height;
  const planar = coupling * overlap;
  const mu = density * planar;
  const epsilon = k * k / 2;
  return { overlap, planar, mu, speed: Math.sqrt(mu), omega: Math.sqrt(epsilon * (epsilon + 2 * mu)) };
}

/** Energy from white position noise of two-sided intensity S alone. The force is −γ times the
 * derivative of the filtered measurement z. The same noise enters both dz and dv. */
export function feedbackMoments(omega, { gain, bandwidth, noise }) {
  const xx = gain * noise / 2;
  const vv = (omega ** 2 + gain * bandwidth) * xx;
  const zz = bandwidth * noise / 2;
  const potential = omega ** 2 * xx / 2;
  const kinetic = vv / 2;
  return { xx, vv, zz, vz: -gain * zz, potential, kinetic, total: kinetic + potential, inferred: 2 * potential };
}

const reference = (p) => slabMode({ ...p, profile: "periodic", height: 1, coupling: 1 });
const fmt = (v) => String(+v.toPrecision(3));
const units = (name, bounds, value, more = {}) => range(name, bounds, value, { text: fmt, ...more });

export default define({
  name: "slab-sound",
  title: "Sound in a flat condensate",
  tab: "Sound",
  line: "Match two travelling waves, then see how much energy a density reading misses.",
  backends: ["js"],
  params: {
    profile: choice("Across the slab", [["periodic", "Uniform"], ["sine", "Frozen sine"]], "periodic"),
    height: units("Thickness, H", [0.25, 3, 0.05], 2),
    coupling: units("Interaction, g", [0.25, 3, 0.05], 1),
    k: units("Wave number, k", [0.25, 2, 0.05], 1),
    bandwidth: units("Filter bandwidth, B", [0.1, 8, 0.1], 3),
    gain: units("Feedback gain, γ", [0.05, 1, 0.05], 0.5),
    density: units("Atoms per area, n", [0.25, 2, 0.05], 1, { advanced: true, note: "Both slabs have the same number of atoms per unit area." }),
    noise: units("Measurement noise, S", [0.01, 1, 0.01], 0.2, { advanced: true, note: "Two-sided white noise in the position of the mode, the only source of energy here." }),
  },
  presets: {
    "Double the thickness": { height: 2, coupling: 1, profile: "periodic" },
    "Match the waves": { height: 2, coupling: 2, profile: "periodic" },
    "Change the profile": { height: 2, coupling: 2, profile: "sine" },
    "Fast filter": { bandwidth: 8, gain: 0.5, k: 1 },
  },
  clock: { unit: "time", step: 0.1, pace: () => 1.5 },
  still: 5,
  thumb: { from: 0, to: 9 },
  simulate(p) {
    const slab = slabMode(p);
    const base = reference(p);
    const moments = feedbackMoments(slab.omega, p);
    return {
      t: 0,
      advance(by) { this.t += by; },
      seek(t) { this.t = t; },
      frame() { return { ...slab, ...moments, base: base.omega, phase: slab.omega * this.t, referencePhase: base.omega * this.t }; },
    };
  },
  readings: (frame) => ({ ...frame }),
  pictures: {
    stage: canvas(waves, { label: "Two free density waves moving right. The upper slab has unit thickness and coupling. The lower one uses the settings. Dots mark crests." }),
    chart: canvas(energies, { label: "Steady energy with feedback. The top bar doubles the potential energy. The lower bar adds the potential and kinetic energies." }),
  },
  words: [
    "The two slabs hold the same number of atoms per area. Set the interaction equal to the thickness to make the waves travel together. Then change the axial profile.",
    STORY,
  ],
  tell({ planar, speed, omega, base, potential, kinetic, inferred, total }) {
    const motion = Math.abs(omega - base) < 1e-10 ? "The crests line up." : `The lower wave travels ${omega > base ? "faster" : "more slowly"}.`;
    return {
      story: `${motion} Now consider a separate experiment on the lower mode. A loop damps it using a noisy measurement. Its motion stores ${fmt(kinetic / potential)} times the energy in its displacement.`,
      figure: [`${fmt(total / inferred)}×`, "the energy inferred from density alone"],
      key: "Mean energy from measurement noise after the loop settles. The first bar assumes equal shares. The second counts both.",
      rows: [
        ["Planar coupling", fmt(planar)],
        ["Long-wave sound speed", fmt(speed)],
        ["Angular frequency", fmt(omega)],
        ["Potential energy", fmt(potential)],
        ["Kinetic energy", fmt(kinetic)],
        ["Total energy", fmt(total)],
      ],
    };
  },
  notes: [
    ["Free propagation", "The ridges exaggerate a tiny density ripple. Each view spans three wavelengths. The speed of a crest is ω/k, which approaches the sound speed at long wavelengths. The upper slab always has H = g = 1."],
    ["Axial confinement", "A uniform wave is exact with periodic boundaries. The frozen sine approximates stiff walls when the axial level spacing is large compared with interaction energy. The lab holds that shape fixed even outside this limit."],
    ["Energy under feedback", "The bars are a stationary calculation for one real mode with unit mass. A faster filter passes more noise into the velocity. The model leaves out other forces, quantum back-action and delays. No feedback acts on the free waves above."],
  ],
});

function waves(c, { w, h, room, theme, frame, params }) {
  const row = Math.max(0.5 * (h - room), h * 0.32);
  const inset = 0.06 * w;
  const size = Math.min(16, row * 0.12, w * 0.035);
  c.font = `500 ${size}px ${SANS}`;
  c.textBaseline = "middle";
  for (const [i, phase, label, omega] of [
    [0, frame.referencePhase, "Reference", frame.base],
    [1, frame.phase, params.profile === "sine" ? "Frozen sine" : "Uniform slab", frame.omega],
  ]) {
    const y = row * (i + 0.16);
    c.fillStyle = theme.ink;
    c.textAlign = "left";
    c.fillText(label, inset, y);
    c.fillStyle = theme.soft;
    c.textAlign = "right";
    c.fillText(`ω = ${fmt(omega)}`, w - inset, y);
    // A moving cross-section, repeated along the transverse direction with a slight perspective.
    const point = (x, f) => [
      inset + w * (0.1 * (1 - f) + 0.78 * x),
      y + row * (0.26 + 0.33 * f - 0.16 * Math.cos(6 * Math.PI * x - phase)),
    ];
    for (let j = 0; j <= 14; j++) {
      const points = Array.from({ length: 151 }, (_, q) => point(q / 150, j / 14));
      polyline(c, points, theme.veil(0.15 + 0.7 * (j / 14) ** 3), j === 14 ? 2 : 1);
    }
    const first = (phase / (2 * Math.PI)) % 1;
    for (let crest = 0; crest < 3; crest++) {
      const at = (first + crest) / 3;
      const front = point(at, 1);
      polyline(c, [point(at, 0), front], theme.soft, 1);
      disc(c, ...front, size * 0.22, theme.strong);
    }
  }
}

function energies(c, { w, h, theme, frame }) {
  const { inferred, total, potential, kinetic } = frame;
  const width = w * 0.92;
  const left = w * 0.04;
  c.font = `${Math.min(14, h * 0.16, w * 0.04)}px ${SANS}`;
  c.textBaseline = "middle";
  for (const [y, label, value] of [[0.15, "Twice potential", inferred], [0.64, "Potential + kinetic", total]]) {
    c.textAlign = "left";
    c.fillStyle = theme.ink;
    c.fillText(label, left, h * y);
    c.textAlign = "right";
    c.fillText(fmt(value), left + width, h * y);
    c.fillStyle = theme.line;
    c.fillRect(left, h * (y + 0.13), width, 0.13 * h);
    c.fillStyle = theme.strong;
    c.fillRect(left, h * (y + 0.13), width * potential / total, 0.13 * h);
    c.fillStyle = theme.bar;
    c.fillRect(left + width * potential / total, h * (y + 0.13), width * (value === total ? kinetic : potential) / total, 0.13 * h);
  }
}
