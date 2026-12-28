import { choice, define, range, STORY } from "./kit/define.js";
import { canvas } from "./kit/pictures.js";
import { qm } from "./kit/qm.js";
import { PlaneMap, SpinMap } from "./parts/phase-space.js";
import {
  atoms,
  light,
  undoShift,
  pulseEstimates,
  currentEstimates,
  pure,
  instrument,
  condition,
  pick,
  mean,
  filter,
  increment,
  noonDistance,
  poleSuccess,
  resolution,
  WINDOW,
  DY,
  EDGE,
  DT,
} from "./parts/probes.js";
import { drawProbes } from "./parts/probe-view.js";

const pulses = (p) => p.runMode !== "continuous";
const diffusive = (p) => !pulses(p);
const views = [
  ["compare", "Compare"],
  ["before", "Before"],
  ["coupled", "Coupled"],
  ["after", "Measured"],
];
const two = (x) => x.toFixed(2);
const bright = (p) => pulses(p) && ["coherent", "cat", "squeezed"].includes(p.probe) && p.amplitude > 2.5;
// Only the count determines the rotation tables. Reuse them across preparations.
let lastSphere;
function simulate(p, { random }) {
  const { count, phase, kappa, efficiency: eta } = p;
  if (lastSphere?.n !== count) lastSphere = new SpinMap(count, resolution(count));
  const sphere = lastSphere;
  const discrete = pulses(p);
  const { pulse, tail, photonsMean } = discrete ? light(p) : {};
  const meter = discrete ? instrument(pulse, count, phase) : null;
  const success = discrete ? poleSuccess(meter, count) : null;
  const plane = discrete ? new PlaneMap({ reach: WINDOW, points: 20 * WINDOW + 1 }) : null;
  const input = discrete ? plane.wigner(pure(pulse)) : null;
  // Keep the random stream so Rewind also works when no seed was typed.
  const prior = atoms(p);
  const tape = [];
  let cursor, state, rho, record, total, snapshot;
  function draw() {
    if (cursor === tape.length) tape.push(random());
    return tape[cursor++];
  }
  function rewind() {
    cursor = total = 0;
    record = [];
    state = prior;
    rho = pure(state);
    snapshot = null;
  }
  rewind();
  // Keep the lab-frame trajectory. Undoing the mean shift after each
  // pulse is equivalent to one accumulated turn because the probes are QND.
  let shift = p.shift, stages;
  function pictures() {
    const turns = Math.max(1, record.length);
    const angle = shift === "remove" ? phase * photonsMean : 0;
    const before = sphere.of(undoShift(stages[0], angle * (turns - 1)));
    const coupled = sphere.of(undoShift(stages[1], angle * turns));
    const after = record.length ? sphere.of(undoShift(stages[2], angle * turns)) : before;
    return [before, coupled, after];
  }
  function shot(sample) {
    const before = rho;
    const { atom, optical } = meter.reduce(state);
    const density = meter.distribution(state);
    const i = sample ? pick(density, draw) : null;
    const estimates = pulseEstimates(state, meter, density, i);
    if (sample) {
      state = condition(state, meter.grid[i]);
      rho = pure(state);
      record.push(i * DY - EDGE);
    }
    stages = [before, atom, rho];
    snapshot = {
      maps: null,
      input,
      output: plane.wigner(optical),
      density,
      estimates,
      success,
      tail,
      record: record.slice(),
      purity: qm.density.purity(atom),
      means: [before, atom, rho].map(mean),
    };
  }
  function step() {
    const dy = increment(rho, kappa, eta, draw);
    rho = filter(rho, kappa, eta, dy);
    total += dy;
    const time = (record.length + 1) * DT;
    // Average only the samples available during the first nine intervals.
    const first = Math.max(0, record.length - 9);
    let sum = dy / DT;
    for (let i = first; i < record.length; i++) sum += record[i].current;
    const average = sum / (record.length + 1 - first);
    record.push({ current: dy / DT, average, mean: mean(rho), estimate: eta * kappa ? total / (2 * Math.sqrt(eta * kappa) * time) : null });
  }
  return {
    t: 0,
    end: discrete ? (p.runMode === "single" ? Infinity : 40) : 600,
    // At fixed κ the reference amplitude affects only the diagnostics.
    // A real pulse or a change in any physical setting must still restart.
    set(next, changed) {
      if (discrete && changed.length === 1 && changed[0] === "shift") {
        shift = next.shift;
        if (snapshot) snapshot = { ...snapshot, maps: null };
        return true;
      }
      return !discrete && changed.every((name) => name === "amplitude");
    },
    sample() {
      shot(true);
    },
    replay() {
      this.t = 0;
      rewind();
    },
    advance(by) {
      this.t += by;
      if (p.runMode === "single") return;
      const steps = Math.floor(this.t + 1e-9);
      while (record.length < steps) discrete ? shot(true) : step();
    },
    frame() {
      if (discrete) {
        if (!snapshot) shot(false);
        snapshot.maps ??= pictures();
        return snapshot;
      }
      const estimates = currentEstimates(prior, kappa * eta, record.length * DT, record.at(-1)?.estimate);
      return { estimates, maps: [sphere.of(rho)], mean: mean(rho), purity: qm.density.purity(rho), record: record.slice() };
    },
  };
}
// The usual Numbers export resimulates a time grid. Manual observations
// cannot be inferred from settings, so export the displayed record directly.
export function recordCSV({ record }, mode) {
  const current = mode === "continuous";
  const heading = current ? "step,time,current,mean_current_10,conditional_Jz,estimated_Jz" : "pulse,y";
  const rows = record.map((r, i) =>
    current ? [i + 1, two((i + 1) * DT), r.current, r.average, r.mean, r.estimate].join(",") : [i + 1, two(r)].join(","),
  );
  return [heading, ...rows, ""].join("\r\n");
}

export function diagnostic(p) {
  const angle = (p.count / 2) * (pulses(p) ? p.phase : Math.sqrt(p.kappa * DT) / p.amplitude);
  const error = angle ? 1 - Math.sin(angle) / angle : 0;
  if (pulses(p) && p.probe !== "coherent") return "No coherent calibration";
  return (angle >= Math.PI / 2 ? "Ambiguous phase" : error > 0.05 ? "Beyond 5%" : "Within 5%") + " · " + (100 * error).toFixed(1) + "%";
}
export default define({
  name: "quantum-measurement",
  title: "Quantum measurement theory",
  tab: "Measurement",
  line: "Read a double well with light, one pulse at a time or as a continuous current.",
  modes: "runMode",
  shape: "desk",
  groups: [
    ["wells", "Prepare atoms"],
    ["beam", "Set light"],
  ],
  compact: true,
  oneRow: true,
  backends: ["js"],
  params: {
    runMode: choice(
      "Readout",
      [
        ["single", "Single pulse"],
        ["train", "Pulse train"],
        ["continuous", "Continuous"],
      ],
      "single",
      { brings: (v) => ({ view: v === "train" ? "compare" : "coupled" }) },
    ),
    count: range("Atoms in both wells", [1, 100, 1], 6, { group: "wells", whole: true }),
    preparation: choice(
      "Atoms",
      [
        ["spin", "Spin coherent"],
        ["number", "Fock"],
        ["noon", "NOON"],
        ["cat", "Cat"],
      ],
      "spin",
      { group: "wells", brings: (v) => (v === "cat" ? { tilt: 35 } : v === "spin" ? { tilt: 90 } : {}) },
    ),
    tilt: range("Polar angle from left", [0, 180, 5], 90, {
      group: "wells",
      when: (p) => ["spin", "cat"].includes(p.preparation),
      text: (x) => x + "°",
    }),
    left: range("In the left well", [0, 100, 1], 4, {
      group: "wells",
      whole: true,
      limits: (p) => [0, p.count],
      when: (p) => p.preparation === "number",
    }),
    shift: choice("Mean light shift", [["keep", "Keep rotation"], ["remove", "Remove rotation"]], "keep", {
      group: "wells",
      when: pulses,
    }),
    probe: choice(
      "Light",
      [
        ["coherent", "Coherent"],
        ["fock", "Fock"],
        ["cat", "Even cat"],
        ["squeezed", "Squeezed coherent"],
      ],
      "coherent",
      { group: "beam", when: pulses },
    ),
    amplitude: range((p) => (diffusive(p) ? "Comparison α · same record" : "Amplitude α"), [0, 6, 0.1], 1.5, {
      group: "beam",
      limits: (p) => [pulses(p) && p.probe === "squeezed" ? 0 : 0.2, 6],
      when: (p) => diffusive(p) || ["coherent", "cat", "squeezed"].includes(p.probe),
      text: two,
    }),
    photons: range("Photons", [0, 8, 1], 1, { group: "beam", when: (p) => pulses(p) && p.probe === "fock", whole: true }),
    squeeze: range("Squeezing r", [-1.2, 1.2, 0.05], 0.7, { group: "beam", when: (p) => pulses(p) && p.probe === "squeezed", text: two }),
    phase: range("Phase φ per unit of Jz · rad", [0, 1.6, 0.01], 0.32, { when: pulses, text: two }),
    kappa: range("Measurement rate κ", [0, 4, 0.05], 0.5, { when: diffusive, text: two }),
    efficiency: range("Efficiency η", [0, 1, 0.05], 1, { when: diffusive, text: (x) => Math.round(x * 100) + "%" }),
    view: choice("Pulse stage", views, "coupled", { when: pulses, look: true }),
    zoom: range("Optical window ±", [2, WINDOW, 0.5], 5, {
      when: pulses,
      look: true,
      advanced: true,
      limits: (p) => [bright(p) ? Math.ceil(2 * Math.SQRT2 * p.amplitude) / 2 + 3 : 2, WINDOW],
      note: "The window widens for bright pulses to include the displaced peak.",
    }),
    levels: range("Optical levels", [12, 96, 2], 32, {
      when: pulses,
      whole: true,
      advanced: true,
      // A coherent pulse has mean photon number α² and standard deviation α.
      limits: (p) => {
        const floor = bright(p) ? 2 * Math.ceil((p.amplitude ** 2 + 7 * p.amplitude + 8) / 2) : 12;
        return [pulses(p) && p.probe === "squeezed" ? Math.max(floor, 64) : floor, 96];
      },
      note: "Raise this until the omitted probability and changes in the readings are small.",
    }),
  },
  presets: {
    "Resolve two wells": {
      runMode: "single",
      preparation: "noon",
      count: 6,
      probe: "coherent",
      amplitude: 2,
      levels: 32,
      phase: 0.4,
      view: "coupled",
    },
    "One photon": { runMode: "single", probe: "fock", photons: 1, shift: "keep", preparation: "spin", tilt: 90, view: "coupled" },
    "Weak monitoring": { runMode: "continuous", preparation: "spin", tilt: 90, count: 6, kappa: 0.5, efficiency: 1, amplitude: 1.5 },
    "Fold the phase": {
      runMode: "single",
      preparation: "noon",
      count: 8,
      probe: "coherent",
      amplitude: 1.5,
      levels: 32,
      phase: 0.79,
      view: "coupled",
    },
  },
  clock: { unit: "steps", pace: (p) => (diffusive(p) ? 20 : 0.5), step: 1 },
  still: 3,
  thumb: { params: { runMode: "train", view: "compare" }, from: 1, to: 7 },
  simulate,
  buttons: [
    { label: "Measure y", act: "sample", main: true, when: (p) => p.runMode === "single", set: () => ({ view: "compare" }) },
    { label: "Rewind", act: "replay", play: true },
  ],
  tools(view, box) {
    // Announce deliberate samples, never every stochastic clock tick.
    box.classList.add("measurement-status");
    box.setAttribute("role", "status");
    const saving = box.closest(".beside")?.querySelector("details.saving");
    const save = document.createElement("button");
    save.type = "button";
    save.textContent = "Save observed record (CSV)";
    save.disabled = !view.readings.observations;
    save.addEventListener("click", () => {
      const { frame, params } = view.shown;
      const csv = recordCSV(frame, params.runMode);
      const link = document.createElement("a");
      link.href = URL.createObjectURL(new Blob([csv], { type: "text/csv;charset=utf-8" }));
      link.download = "measurement-" + params.runMode + ".csv";
      link.click();
      setTimeout(() => URL.revokeObjectURL(link.href), 1000);
    });
    saving?.append(save);
    let previous = 0;
    view.on("frame", () => {
      const { observations, y, mean } = view.readings;
      save.disabled = !observations;
      if (view.params.runMode === "single" && observations && observations !== previous) {
        box.textContent = `Reading ${observations}. Phase quadrature ${two(y)}. Conditional mean J z ${two(mean)}.`;
      } else if (!observations && previous) box.textContent = "";
      previous = observations;
    });
    // The workbench inserts its group button after mounting this panel.
    // Its visible name changes when expanded, so let that text name it.
    const form = box.parentElement.querySelector(".controls");
    if (form && box.closest(".pilot")) {
      const observer = new MutationObserver(() => {
        const toggle = form.querySelector(".group-controls-toggle");
        if (!toggle) return;
        if (toggle.getAttribute("aria-label") === "Show all control groups") toggle.removeAttribute("aria-label");
        observer.disconnect();
      });
      observer.observe(form, { childList: true });
      view.on("gone", () => observer.disconnect());
    }
  },
  pictures: {
    stage: canvas(drawProbes, {
      home: () => ({ yaw: 1.15, pitch: 0.22 }),
      low: -1.4,
      high: 1.4,
      label:
        "Drag or focus the plot and use arrow keys to turn the atomic Wigner spheres together. Compare shows the two light maps and the record above the phase density. Continuous shows the fit and current.",
    }),
  },
  readings: (f, p) => ({
    observations: f.record.length,
    mean: pulses(p) ? f.means[2] : f.mean,
    purity: f.purity,
    ...(pulses(p)
      ? { poleSuccess: f.success, tail: f.tail, y: f.record.at(-1) ?? null }
      : {
          noonDistance: noonDistance(p),
          estimate: f.record.at(-1)?.estimate ?? null,
          current: f.record.at(-1)?.current ?? null,
          average: f.record.at(-1)?.average ?? null,
          time: f.record.length * DT,
        }),
  }),
  words: [
    "Light picks up a phase from the difference in populations. Drag the sphere to see the far side. Red shows positive Wigner values and blue shows negative ones. These values are not probabilities.",
    STORY,
  ],
  tell(f, p) {
    const n = f.record.length,
      last = f.record.at(-1);
    const common = [["Pole mean error", diagnostic(p)]];
    if (diffusive(p))
      return {
        story:
          "Thin shows each step (Δt = 0.02). Solid averages the last 10 steps. The density predicts the record estimate across runs at this time. Red marks this run. Comparison α keeps the record.",
        figure: [two(f.mean), "conditional ⟨Jz⟩"],
        rows: [
          ["Time", two(n * DT)],
          ["Current · 1 step", n ? two(last.current) : "—"],
          ["Mean · up to 10 steps", n ? two(last.average) : "—"],
          ["Record estimate", last?.estimate == null ? "No signal yet" : two(last.estimate)],
          ["Purity", f.purity.toFixed(4)],
          ["NOON trace distance · 1 step", noonDistance(p).toFixed(4)],
          ...common,
        ],
      };
    return {
      story:
        (f.tail > 1e-5 ? (p.levels === 96 ? "Reduce the amplitude or squeezing. " : "Raise the optical cutoff. ") : "") +
        (n
          ? "Choose a stage to enlarge it or Compare for all three. The next pulse starts with the measured atoms."
          : "Use Measure y for one reading. A pulse train repeats the measurement automatically."),
      figure: [n ? two(last) : "—", "last y · " + n + (n === 1 ? " reading" : " readings")],
      rows: [
        ["⟨Jz⟩ before → after", two(f.means[0]) + " → " + two(f.means[2])],
        ["Purity before detection", f.purity.toFixed(4)],
        ["Pole decision · 50/50", (100 * f.success).toFixed(2) + "%"],
        [f.tail > 1e-5 ? "Cutoff warning · omitted" : "Omitted optical weight", f.tail.toExponential(2)],
        ...common,
      ],
    };
  },
  notes: [
    [
      "Keep a record",
      "Save observed record (CSV) writes the actual readings, including manual pulses. Numbers instead simulates a fresh time grid. A settings link starts a new record. Focus the sphere and use arrow keys to rotate it.",
    ],
    [
      "Two estimates",
      "For each possible pulse reading y, infer the conditional mean of Jz. The bars give its probability per bin. Red marks the observed y and its estimate. Continuous mode shows a density for the running record estimate, which ignores the prior and may lie outside the spin range.",
    ],
    [
      "Photocurrent",
      "The thin line shows ΔY/Δt at each step of 0.02. The solid line averages the last ten steps or all available steps at the start. The blue spin trace is the conditional mean. The red dashed trace uses the entire record. Both time axes run from the first sample to the last.",
    ],
    [
      "Two separate checks",
      "Pole decision gives the best chance of identifying left or right from a single y with equal priors. In continuous mode the trace distance compares a NOON reference after one unread coherent pulse with the diffusive prediction at the same rate, removing the mean light shift. Neither depends on the observed trajectory.",
    ],
    [
      "Mean light shift",
      "Under Prepare atoms, Remove rotation undoes the mean light shift for each pulse while keeping the same readings. Try One photon to cancel the entire turn. Photon-number fluctuations can still change the atoms for other probes.",
    ],
    [
      "Squeezed coherent light",
      "Set α to zero for squeezed vacuum or r to zero for coherent light. Positive r narrows x and negative r narrows y. If the cutoff warning persists at 96 levels, reduce the amplitude or squeezing.",
    ],
    ["Double well", "With N fixed, Jz = (nL − nR)/2. A pulse turns through φJz, with φ = λt and ħ = 1. There is no tunnelling or feedback."],
    [
      "Read the light",
      "The curve is the Born density after coupling. The vertical mark is one sample on a grid spaced by 0.05. Detection consumes the light. Rewind restores the random stream. Start again draws a fresh seed unless one is fixed.",
    ],
    [
      "Continuous limit",
      "A coherent reference pulse of amplitude α and duration 0.02 has φ = √(0.02κ)/α. The percentage compares sin(φN/2) with φN/2. Above 5% the linear calibration is poor. The continuous model still runs in the frame with the mean light shift removed.",
    ],
  ],
});
