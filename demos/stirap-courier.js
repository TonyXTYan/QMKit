// Quantum Courier: solve an adiabatic transport problem in a Lambda system.
import { stirap } from "../js/stirap.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, percent, polyline, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { PULSES } from "./parts/units.js";

export const MISSIONS = [
  { name: "01  First delivery", duration: 100, power: 1.5, fidelity: 0.98, middle: 0.08, detuning: 0, twoPhoton: 0,
    clue: "Turn the receiver (Stokes) on before the sender (pump)." },
  { name: "02  Express cargo", duration: 56, power: 2.5, fidelity: 0.995, middle: 0.035, detuning: 0, twoPhoton: 0,
    clue: "The deadline is tight. Increase coupling and find enough pulse overlap." },
  { name: "03  Off-resonance relay", duration: 90, power: 2, fidelity: 0.99, middle: 0.03, detuning: 0.8, twoPhoton: 0.035,
    clue: "This relay is slightly detuned. Balance pulse overlap, speed and power." },
];
const missionOf = (p) => MISSIONS[Math.round(p.mission)];
/** Detunings or a loss of one's own come on top of the contract's. That is for trying things out: it changes the task, so no contract is cleared by it. */
const altered = ({ extra = 0, offset = 0, loss = 0 }) => extra !== 0 || offset !== 0 || loss !== 0;
const detuningsOf = (p) => {
  const { detuning, twoPhoton } = missionOf(p);
  return { detuning: detuning + (p.extra ?? 0), twoPhoton: twoPhoton + (p.offset ?? 0) };
};
const SCRATCH = { duration: 75, amplitude: 1, delay: -0.18, width: 0.12 }; // the pulses that every contract begins with
const fmt = (n) => n.toFixed(1);
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));

/** Game conditions are distinct from the physical evolution. */
export function evaluate(p, result) {
  const m = missionOf(p);
  const tests = [
    ["Destination", result.fidelity >= m.fidelity],
    ["Relay exposure", result.maximumIntermediate <= m.middle],
    ["Deadline", p.duration <= m.duration],
    ["Power cap", p.amplitude <= m.power],
  ];
  return { tests, won: tests.every(([, pass]) => pass), score: Math.round(1000 * Math.min(1, result.fidelity) * Math.max(0, 1 - result.maximumIntermediate)
    * Math.min(1, m.duration / p.duration) * Math.min(1, m.power / Math.max(p.amplitude, 1e-12))
    * (0.65 + 0.35 * clamp(1 - p.duration / m.duration, 0, 1))) };
}

export class Courier {
  constructor(params) {
    this.records = {};
    this.attempts = {};
    this.set(params);
    this.active = true; // the gallery's first run is a demonstration, not a scored attempt
  }
  set(params) {
    this.params = params;
    this.end = params.duration;
    const { detuning, twoPhoton } = detuningsOf(params);
    // Enough samples for every turn between the states to be drawn round: strong pulses in the wrong order make about forty.
    const samples = Math.min(1500, Math.max(240, Math.ceil(4 * params.duration * params.amplitude)));
    this.result = stirap.evolve({ ...params, detuning, twoPhoton, samples });
    this.points = this.result.points.map(({ t, initial, intermediate, target, pump, stokes }) => [t, initial, intermediate, target, pump, stokes]);
    this.t = 0;
    this.active = false;
    this.scored = false;
    this.finished = false;
    return true;
  }
  resetContract() { this.set(this.params); }
  launch() {
    this.t = 0;
    this.finished = false;
    this.scored = true;
    this.active = true;
    const n = Math.round(this.params.mission);
    this.attempts[n] = (this.attempts[n] ?? 0) + 1;
  }
  advance(by) {
    if (!this.active) return;
    this.t = Math.min(this.end, this.t + by);
    if (this.t >= this.end) {
      this.finished = true;
      this.active = false;
      if (this.scored) {
        const m = Math.round(this.params.mission);
        const ans = evaluate(this.params, this.result);
        const old = this.records[m];
        if (ans.won && !altered(this.params)) this.records[m] = old ? Math.max(old, ans.score) : ans.score;
      }
    }
  }
  seek(t) {
    // Seeking is inspection, never an attempt or a scored delivery.
    this.t = clamp(t, 0, this.end);
    this.active = false;
    this.scored = false;
    this.finished = this.t >= this.end;
  }
  frame() {
    const r = this.result, t = this.t;
    let lo = 0, hi = r.points.length - 1;
    while (hi - lo > 1) {
      const mid = (lo + hi) >> 1;
      if (r.points[mid].t > t) hi = mid; else lo = mid;
    }
    const a = r.points[lo], b = r.points[hi], u = clamp((t - a.t) / (b.t - a.t), 0, 1);
    const now = Object.fromEntries(["initial", "intermediate", "target", "pump", "stokes"].map(k => [k, a[k] + u * (b[k] - a[k])]));
    const n = Math.round(this.params.mission);
    return { t, end: this.end, active: this.active, finished: this.finished, scored: this.scored, now,
      peak: u === 1 ? b.maximumIntermediate : Math.max(a.maximumIntermediate, now.intermediate),
      points: this.points,
      outcome: evaluate(this.params, r), fidelity: r.fidelity, maximumIntermediate: r.maximumIntermediate,
      normError: r.normError, lost: r.lost, records: { ...this.records }, attempts: this.attempts[n] ?? 0 };
  }
}

export default define({
  name: "stirap-courier",
  title: "Quantum Courier",
  line: "Move a quantum state past a middle level with two laser pulses, hardly touching it.",
  kind: "games",
  thumb: { params: { duration: 60, amplitude: 1.25, delay: .19, width: .14 }, from: 0, to: (p, end) => end, seconds: 5, hold: 1 },
  params: {
    mission: choice("Contract", MISSIONS.map((m, i) => [i, m.name]), 0),
    duration: range("Transfer time", [20, 125, 1], 75, { of: "time", text: v => fmt(v) + " τ" }),
    amplitude: range("Peak coupling", [0.5, 3, 0.05], 1, { of: "rate", text: v => v.toFixed(2) + " $/\\tau$" }),
    delay: range("Which pulse goes first", [-0.35, 0.35, 0.01], -0.18, { text: v => Math.round(100 * v) ? `${v > 0 ? "Stokes" : "Pump"} ${Math.round(100 * Math.abs(v))}% ahead` : "both together" }),
    width: range("Pulse width σ", [0.065, 0.22, 0.005], 0.12, { text: v => (v * 100).toFixed(1) + "% of time" }),
    extra: range("One-photon detuning Δ, on top of the contract's", [-3, 3, 0.05], 0, { of: "rate", advanced: true, exact: true, unit: "$/\\tau$", text: v => signed(v, 2) + " $/\\tau$", note: "How far both lasers are off the relay's own frequency." }),
    offset: range("Two-photon detuning δ, on top of the contract's", [-0.3, 0.3, 0.005], 0, { of: "rate", advanced: true, exact: true, unit: "$/\\tau$", text: v => signed(v, 3) + " $/\\tau$", note: "How far the two lasers together miss the destination. While either of these is not zero, deliveries do not count." }),
    loss: range("The relay loses its load at a rate Γ", [0, 5, 0.05], 0, { of: "loss", advanced: true, exact: true, unit: "$/\\tau$", text: v => v ? v.toFixed(2) + " $/\\tau$" : "never", note: "A real relay state decays, and what decays there is gone. With Stokes first little is ever in it, and the less the stronger and longer the pulses are. The other way round nearly everything goes that way. Deliveries do not count while this is not zero." }),
  },
  presets: { "Start from scratch": SCRATCH },
  units: PULSES,
  clock: { unit: "τ", real: { unit: "τ", of: "time", per: () => 1 }, step: 1, rest: null, pace: (p) => p.duration / 8, hold: false }, // staying at a time starts the run again, and the scores are in the run
  still: 0,
  backends: ["js"], // none of its work is the library's
  simulate: (p) => new Courier(p),
  again: { label: "Back to the start", act: "resetContract", play: false },
  buttons: [
    { label: "Dispatch courier", act: "launch", main: true, play: true },
    { label: "Next contract", set: p => ({ mission: Math.min(2, Math.round(p.mission) + 1) }), off: (f,p) => !f.records[Math.round(p.mission)] || Math.round(p.mission) === 2 },
    { label: "Reset contract", act: "resetContract", set: () => SCRATCH, off: (f, p) => f.t === 0 && Object.entries(SCRATCH).every(([name, value]) => p[name] === value) },
  ],
  readings: f => ({ time: f.t, target: f.now.target, intermediate: f.now.intermediate, peak: f.peak,
    finalFidelity: f.fidelity, maximumIntermediate: f.maximumIntermediate, normError: f.normError, won: Number(f.finished && f.scored && f.outcome.won) }),
  pictures: { stage: canvas(draw, { numbers: true, label: "Three quantum state stations, real populations during transfer, pulse plan and delivery goals." }) },
  words: [STORY],
  tell: (f, p, say) => {
    const m = missionOf(p);
    const delivered = f.finished && f.scored;
    const { detuning, twoPhoton } = detuningsOf(p);
    const story = delivered ? (f.outcome.won ? altered(p) ? "The state arrived within the limits, but with settings of your own, so the contract stays open." : "Contract cleared. The destination received the state without overloading the relay."
      : "Contract missed. Check the failed conditions and adjust your pulse plan before another dispatch.")
      : f.active ? "Courier in flight: the circles show probability in each state, not a particle's path."
      : "Plan your two pulses, check the limits, and dispatch. " + m.clue;
    return {
      story,
      figure: [delivered ? (f.outcome.won ? "Delivered" : "Retry") : percent(f.now.target), delivered ? "contract result" : "destination now"],
      rows: [
        ["Target at finish", percent(m.fidelity) + " or more"],
        ["Peak relay limit", percent(m.middle) + " or less"],
        ["Time / coupling cap", say(m.duration, "time", m.duration + " τ") + " / " + say(m.power, "rate", m.power + " $/\\tau$")],
        ["Relay detunings Δ, δ", say(detuning, "rate", String(+detuning.toFixed(3))) + ", " + say(twoPhoton, "rate", +twoPhoton.toFixed(3) + " $/\\tau$")],
        ["Peak relay so far", percent(f.peak)],
        ["Lost from the relay", p.loss ? f.finished ? percent(f.lost) : "after dispatch" : null],
        ["Final destination", f.finished ? percent(f.fidelity) : "after dispatch"],
        ["Failed checks", f.finished ? f.outcome.tests.filter(([, pass])=>!pass).map(([label])=>label).join(", ") || "none" : null],
        ["Best score", f.records[Math.round(p.mission)] ? String(f.records[Math.round(p.mission)]) : "not yet cleared"],
        ["Contracts cleared", Object.keys(f.records).length + "/3"],
        ["Attempts", String(f.attempts)],
      ],
    };
  },
  notes: [
    ["Real physics", "The complex state evolves under the three-level rotating-wave Hamiltonian $H/\\hbar = [[0, P/2, 0], [P/2, \\Delta - i\\Gamma/2, S/2], [0, S/2, \\delta]]$, where Γ is 0 unless the advanced settings say otherwise. $P$ and $S$ are real Gaussian Rabi frequencies; Δ is one-photon detuning and δ two-photon detuning. The dark state on $\\delta = 0$ is proportional to $S|1\\rangle - P|3\\rangle$. Stokes first carries it from origin to destination. The game integrates the full equation using fourth-order Runge–Kutta, not the adiabatic approximation. The three colours tell the states apart. They are not phases, as colours are in the other labs."],
    ["Rules and limits", "Your contract succeeds only if numerical final fidelity, peak intermediate population, time and peak coupling meet its specified limits. The score is a game metric, not a measured physical observable. The relay is an internal atomic state; no spatial flight, real hardware, or photon-counting model is included. The dimensionless time τ sets the reciprocal frequency unit; translate to an experiment only with calibrated Rabi frequencies."],
  ],
});

function draw(c, { frame: f, params: p, w, h, theme, room }) {
  const m = missionOf(p), narrow = w < 570, bottom = Math.max(118, h - room - (room ? (narrow ? 58 : 8) : 0)), short = bottom < 235, gap = narrow ? 12 : 25;
  const colors = theme.apart; // no phases, as the notes say
  const [blue, orange, green] = colors;
  const x = [w * 0.19, w * 0.5, w * 0.81], cy = short ? 32 : bottom * 0.28;
  const radius = short ? 11 : Math.max(12, Math.min(32, w * 0.07, bottom * 0.10));
  const values = [f.now.initial, f.now.intermediate, f.now.target];
  c.font = (narrow ? 12 : 14) + "px " + SANS;
  c.textBaseline = "middle"; c.textAlign = "left";
  // In a small frame there is no height for this row, and the panel or the page says the same.
  c.fillStyle = theme.ink; if (!short) c.fillText(m.name, gap, 15);
  c.fillStyle = theme.soft; c.textAlign = "right"; if (!short) c.fillText(f.active ? "IN TRANSIT" : f.finished ? (f.scored ? (f.outcome.won ? "CLEARED" : "MISSED") : "PREVIEW") : "READY", w-gap, 15);
  polyline(c, [[x[0]+radius, cy],[x[1]-radius,cy]], blue, 1.5 + 7*f.now.pump/3);
  polyline(c, [[x[1]+radius, cy],[x[2]-radius,cy]], green, 1.5 + 7*f.now.stokes/3);
  c.textAlign = "center";
  const titles = ["Origin |1⟩","Relay |e⟩","Destination |3⟩"];
  for (let i=0;i<3;i++) {
    disc(c,x[i],cy,radius+3,null,colors[i],1.2);
    disc(c,x[i],cy,Math.max(0.1,radius*Math.sqrt(clamp(values[i],0,1))),colors[i]);
    c.fillStyle=theme.ink;c.font=(narrow?11:14)+"px "+SANS;
    c.fillText(titles[i],x[i],cy-radius-(short?11:15));
    c.font=(narrow?13:17)+"px "+SANS;
    c.fillText(percent(values[i]),x[i],cy+radius+(short?11:15));
  }
  const left=gap+25,right=w-gap,top=short?78:bottom*0.57,base=bottom-22;
  const xt=t=>left+(right-left)*t/f.end, yt=v=>base-(base-top)*clamp(v,0,1);
  c.font="11px "+SANS;c.textAlign="left";c.fillStyle=theme.soft;
  if(!short)c.fillText(narrow ? "Pulses / populations" : "Pulses (dashed) · states (solid)",left,top-14);
  const stokes=short?base+13:top-14, at=short?left+110:right; // beside the pump's name where there is no row above
  c.textAlign="right";c.fillText("Stokes",at,stokes);
  c.fillStyle=green; c.fillRect(at-50,stokes-1,11,2);
  for(const v of short?[0,1]:[0,.5,1]){
    polyline(c,[[left,yt(v)],[right,yt(v)]],theme.line,1);
    c.fillStyle=theme.soft;c.fillText(Math.round(100*v)+"%",left-5,yt(v));
  }
  // Pulse guides normalized to their common peak, population curves are probabilities.
  polyline(c,f.points.map(q=>[xt(q[0]),yt(q[4]/p.amplitude)]),blue,1.5,[5,4]);
  polyline(c,f.points.map(q=>[xt(q[0]),yt(q[5]/p.amplitude)]),green,1.5,[5,4]);
  const passed=f.points.filter(q=>q[0]<f.t);
  for(let i=0;i<3;i++){
    const path=[...passed.map(q=>[xt(q[0]),yt(q[i+1])]),[xt(f.t),yt(values[i])]];
    if(path.length>1)polyline(c,path,colors[i],i===1?1.8:2.6);
  }
  polyline(c,[[left,yt(m.middle)],[right,yt(m.middle)]],orange,1,[2,4]);
  polyline(c,[[xt(f.t),top],[xt(f.t),base]],theme.strong,1.5);
  c.textAlign="left";c.fillStyle=theme.soft;c.fillText("Pump",left,base+13);
  c.fillStyle=blue;c.fillRect(left+34,base+12,10,2);
  c.fillStyle=theme.ink;c.textAlign="right";c.fillText(fmt(f.t)+" / "+fmt(f.end)+" τ",right,base+13);
}
