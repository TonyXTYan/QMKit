// The rounds that are played in a magneto-optical trap: what comes in, what the laser does by itself, how long there is, and what a photograph at the end is worth.
// The physics is in mot.js. A film second is `pace` ms of the trap, and everything goes by steps of a sixtieth of one, so a seed gives the same run however it is cut.

import { Cloud, EDGE, Light, fastest, lineOf } from "./mot.js";

const { PI, exp, floor, log, max, min, round, sin, sqrt } = Math;
const TICK = 60; // steps to a film second

/**
 * What can be played. `stream` atoms a second come in at `speed` ± `spread` m/s, or a bunch of `bunch` every `every` seconds. `wander` is how far the laser drifts by itself, in
 * linewidths, and `stars` the points for one, two and three of them, from what two simple players and a careful one get.
 */
export const ROUNDS = {
  first: { words: "1 First catch", atom: "rubidium", load: 20, cool: 8, stream: 16, speed: 34, spread: 10, stars: [300, 800, 1150] },
  drift: { words: "2 Drifting laser", atom: "sodium", load: 20, cool: 8, stream: 16, speed: 55, spread: 14, wander: 1.8, stars: [250, 650, 950] },
  chase: { words: "3 Too fast", atom: "strontium", load: 30, cool: 6, bunch: 40, every: 6, speed: 190, spread: 4, pace: 0.07, stars: [150, 350, 480] },
  metastable: { words: "4 Helium", atom: "helium", load: 20, cool: 8, stream: 20, speed: 55, spread: 14, weight: 1e5, stars: [80, 250, 480] },
  free: { words: "Free laboratory" },
};
const REST = 5; // how long the photograph of a show round stands

/** What a photograph is worth: a point for each atom, and up to four more the closer they are to the lowest temperature. */
export const worth = (many, kelvin, coldest) => (many > 2 && kelvin ? round(many * (1 + 4 * min(coldest / kelvin, 1))) : 0);
export const starsOf = (id, points) => (ROUNDS[id].stars ?? []).filter((v) => points >= v).length;

/** What a show round does: catch with strong light far to the red, then come closer and turn it down. */
function pilot(id, since, { load }, drift) {
  const late = min(max((since - load) / 3, 0), 1);
  const mix = (a, b) => a + (b - a) * late;
  if (id === "chase") {
    const { every } = ROUNDS.chase;
    const part = (since % every) / every;
    if (since < load) return { detuning: -13.4 + 11 * min(max((part - 0.1) / 0.62, 0), 1), power: 6, gradient: 14 };
    return { detuning: mix(-3, -0.8), power: 6 * (0.03 ** late), gradient: 14 };
  }
  const far = id === "metastable" ? -7 : -4;
  return { detuning: mix(far, -1) - 0.85 * drift, power: 5 * (0.04 ** late), gradient: id === "metastable" ? mix(34, 7) : mix(20, 14) };
}

export class Rounds {
  t = 0;
  constructor(params, { random }) {
    Object.assign(this, { random, params, show: params.game !== "free", ticks: 0, turn: { yaw: 0, pitch: 0.24 }, dark: false, played: 0 });
    this.#start();
  }
  get #plan() {
    const { params } = this;
    if (params.game !== "free") return { weight: 1e4, gas: 0, ...ROUNDS[params.game] };
    return { load: Infinity, cool: 0, stream: params.stream, speed: params.speed, spread: params.spread * params.speed, wander: params.wander, weight: params.weight, gas: 1 / params.lifetime, atom: params.atom };
  }
  #start() {
    const plan = (this.plan = this.#plan);
    const line = lineOf(plan.atom);
    this.phases = Array.from({ length: 3 }, () => 2 * PI * this.random());
    this.pace = (plan.pace ?? line.pace) * this.params.slow;
    Object.assign(this, { phase: "load", since: 0, steps: 0, left: 0, result: null, reach: 0, sought: "", history: [], flux: 0, before: 0 });
    this.light = new Light(line, { detuning: -1, power: 1, gradient: 10, waist: this.params.waist });
    this.cloud = new Cloud(this.light, this.random, { weight: plan.weight, gas: plan.gas });
    this.#tune();
  }
  /** How far the laser has drifted by now, in linewidths. It starts where it was set. */
  #drift() {
    const { since, phases: [a, b, c], plan: { wander = 0 } } = this;
    if (!wander) return 0;
    const at = (s) => 0.6 * sin(0.9 * s + a) + 0.45 * sin(1.53 * s + b) + 0.3 * sin(2.61 * s + c);
    return wander * (at(since) - at(0) * exp(-since / 4));
  }
  #tune() {
    const { params, light, plan, show } = this;
    this.drift = this.#drift();
    const set = show ? pilot(params.game, this.since, plan, this.drift) : { detuning: params.detuning, power: params.power, gradient: params.gradient };
    light.set({ ...set, detuning: set.detuning + this.drift, waist: params.waist });
  }
  /** One number from the bell curve of width 1. */
  #bell() {
    return sqrt(-2 * log(1 - this.random())) * sin(2 * PI * this.random());
  }
  #send() {
    const { plan, random, since } = this;
    let many = 0;
    if (plan.bunch) {
      const n = round((since % plan.every) * TICK); // all of it within a fifth of a second
      if (n < 12) many = floor((plan.bunch * (n + 1)) / 12) - floor((plan.bunch * n) / 12);
    } else {
      const least = exp(-plan.stream / TICK);
      for (let u = random(); u > least && many < 20; u *= random()) many++;
    }
    for (; many > 0; many--) {
      const v = max(plan.speed + plan.spread * this.#bell(), 0.1 * plan.speed);
      this.cloud.add(-EDGE, 1.2 * this.#bell(), 1.2 * this.#bell(), v, 0.008 * v * this.#bell(), 0.008 * v * this.#bell());
    }
  }
  #tick() {
    const { plan, cloud } = this;
    this.ticks++;
    this.since += 1 / TICK;
    this.#tune();
    if (this.phase === "load" && this.since >= plan.load) this.phase = "cool";
    if (this.phase === "load") this.#send();
    // With slow film for fast atoms, the end goes at the usual pace.
    const pace = this.phase === "cool" && plan.pace ? this.light.line.pace * this.params.slow : this.pace;
    this.left += pace / TICK / cloud.dt;
    const go = floor(this.left);
    this.left -= go;
    if (go) cloud.run(go, this.dark);
    if (this.phase === "cool" && this.since >= plan.load + plan.cool) this.#photograph();
    if (this.ticks % 12 === 1) this.#look(pace);
  }
  /** What takes a while to work out, five times a second: the fastest atom that would be stopped, and the curve of the chart. */
  #look(pace) {
    const { light, cloud } = this;
    const { detuning, power, gradient, waist } = light;
    const key = [detuning.toFixed(1), power.toFixed(3), gradient.toFixed(1), waist].join();
    if (key !== this.sought) {
      this.sought = key;
      this.reach = fastest(light);
    }
    const { many } = cloud.read();
    this.history.push(many);
    if (this.history.length > 300) this.history.shift();
    this.flux += 0.15 * ((cloud.caught - this.before) / (0.2 * pace) - this.flux);
    this.before = cloud.caught;
  }
  #photograph() {
    const { cloud, light: { line } } = this;
    const { many, kelvin, size } = cloud.read();
    const points = worth(many, kelvin, line.coldest);
    this.result = { many, kelvin, size, points, stars: starsOf(this.params.game, points) };
    this.phase = "over";
    this.ended = this.since;
    if (!this.show) this.played++;
  }
  advance(by) {
    this.t += by;
    const to = floor(this.t * TICK + 1e-6);
    while (this.ticks < to) {
      if (this.phase === "over") {
        if (!this.show && this.since > this.ended + 0.6) {
          this.ticks = to;
          this.since = max(this.since, this.ended + 0.6);
          break;
        }
        this.ticks++;
        this.since += 1 / TICK;
        if (this.show && this.since > this.ended + REST) this.#start();
      } else this.#tick();
    }
  }

  // --- what a hand can do ---
  /** Starts a round, or the next one. */
  begin() {
    if (this.params.game === "free" || (!this.show && this.phase !== "over")) return;
    this.anew();
  }
  anew() {
    this.show = false;
    this.#start();
  }
  /** Light and field off, for as long as it is held. */
  drop(on) {
    this.dark = on;
  }
  look(yaw, pitch) {
    this.turn = { yaw: this.turn.yaw + yaw, pitch: min(max(this.turn.pitch + pitch, -0.2), 1.45) };
  }
  set(params, changed = Object.keys(params)) {
    const live = ["detuning", "power", "gradient", "waist", "stream", "speed", "spread", "wander", "lifetime", "weight", "slow"];
    if (!changed.every((name) => live.includes(name))) return false;
    this.params = params;
    // Whoever takes hold of the light plays.
    if (this.show && ["detuning", "power", "gradient"].some((name) => changed.includes(name))) this.anew();
    this.plan = this.#plan;
    this.pace = (this.plan.pace ?? this.light.line.pace) * params.slow;
    Object.assign(this.cloud, { weight: this.plan.weight, gas: this.plan.gas });
    this.#tune();
    return true;
  }
  frame() {
    const { cloud, light, plan, phase, since, show, result, reach, turn, dark, drift, history, flux, params, played } = this;
    const { detuning, power, gradient, waist, line } = light;
    const { n, at, glow, held } = cloud;
    const read = cloud.read();
    const places = Float32Array.from(at.subarray(0, 6 * n));
    return {
      n, at: places, glow: Float32Array.from(glow.subarray(0, n)), held: held.slice(0, n), read,
      set: { detuning, power, gradient, waist }, zeeman: light.zeeman, drift, dark, reach, line, weight: plan.weight, pace: this.pace,
      game: params.game, phase, show, since, played, left: phase === "over" ? 0 : (phase === "load" ? plan.load : plan.load + plan.cool) - since, load: plan.load, cool: plan.cool,
      ended: this.ended ?? 0, points: worth(read.many, read.kelvin, line.coldest), result, turn, flux, history: history.slice(),
      caught: cloud.caught, lost: { ...cloud.lost }, spare: [places],
    };
  }
}
