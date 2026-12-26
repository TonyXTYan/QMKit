// Light amplified by stimulated emission, atom by atom: a few dozen atoms between two mirrors, slowed down until each step can be seen. Nothing here draws.
//
// It is a game of chance with the rates of a laser of four levels. The pump lifts atoms. A lifted atom falls by itself after a while and gives a photon in any direction, or a photon that passes by makes
// it fall, and then there are two, alike in direction and in step. The mirrors send the light back through, and the front one lets some of it out. The numbers of atoms and photons are far smaller than in
// any laser, so it flickers more. What it shares with the laser on the bench is how far that is above threshold.

const { abs, cos, exp, floor, log, max, min, PI, sin, tanh } = Math;

export const FIELD = Object.freeze({
  atoms: 72, needed: 12, // lifted at threshold
  lives: 1.5, // s, before an atom falls by itself
  speed: 0.7, // of light, in widths of the picture a second
  back: 0.04, front: 0.88, // where the mirrors stand
  from: 0.09, to: 0.83, // the gain between them
  out: 0.6, // the share that the front mirror lets through
  near: 0.2, // how close a photon has to pass, in heights
  aims: 0.2, // the share of the light by chance that is counted as going along the beam
  most: 140,
});
const { atoms: N, needed, lives, speed, back, front, from, to, out, near, aims, most } = FIELD;
/** The chance that a photon makes a lifted atom fall as it passes: such that `needed` lifted atoms make good what a round trip loses. */
export const CHANCE = -log(1 - out) / (2 * needed * 2 * near);
/** How far above threshold it is drawn, for a laser that is `r` times above. Far above, there would be too many photons to see one. */
export const eased = (r) => (r <= 1 ? max(r, 0) : 1 + 1.6 * tanh((r - 1) / 1.6));

export class Lasing {
  time = 0;
  dt = 0; // the last step
  photons = []; // { x, y, way, chance: whether it came by chance }
  strays = []; // light by chance that leaves sideways: { x, y, dx, dy, age }
  made = [0, 0, 0]; // by a passing photon, by chance, let out
  constructor(random = Math.random) {
    this.random = random;
    // Spread evenly with some disorder, so that none lie on top of each other.
    const [across, down] = [18, N / 18];
    this.atoms = Array.from({ length: N }, (_, i) => ({
      x: from + ((i % across) + 0.5 + 0.7 * (random() - 0.5)) * ((to - from) / across), y: 0.1 + 0.8 * ((floor(i / across) + 0.5 + 0.7 * (random() - 0.5)) / down), up: false, since: -9, fell: -9, by: 0,
    }));
  }
  get lifted() {
    return this.atoms.reduce((n, a) => n + a.up, 0);
  }
  /** `shut`: whether a gate before the front mirror takes all light that comes there. `over`: how far above threshold it is pumped. `mirrors`: whether the back and the front one stand there and keep the light in. */
  step(dt, over, [hasBack, hasFront], shut = false) {
    const { random, atoms } = this;
    this.time += dt;
    this.dt = dt;
    // Pumped so that, with no light around, `over` times what threshold needs are lifted.
    const want = min((eased(over) * needed) / N, 0.9);
    const lifts = 1 - exp((-dt * want) / (1 - want) / lives);
    const falls = 1 - exp(-dt / lives);
    const fresh = [];
    for (const a of atoms) {
      if (!a.up) {
        if (random() < lifts) Object.assign(a, { up: true, since: this.time });
      } else if (random() < falls) {
        Object.assign(a, { up: false, fell: this.time, by: 1 });
        this.made[1]++;
        if (random() < aims) fresh.push({ x: a.x, y: min(max(a.y, 0.14), 0.86), way: random() < 0.5 ? -1 : 1, chance: true });
        else {
          const angle = 2 * PI * random();
          this.strays.push({ x: a.x, y: a.y, dx: cos(angle), dy: sin(angle), age: 0 });
        }
      }
    }
    const kept = [];
    const gate = to + 0.02;
    for (const p of this.photons) {
      const was = p.x;
      Object.assign(p, { was, went: p.way });
      p.x += p.way * speed * dt;
      const [lo, hi] = [min(was, p.x), max(was, p.x)];
      if (!p.gone) for (const a of atoms) {
        if (a.up && a.x > lo && a.x <= hi && abs(a.y - p.y) < near && random() < CHANCE) {
          Object.assign(a, { up: false, fell: this.time, by: 2 });
          this.made[0]++;
          // The new one is like the old one in all but its row, which is only there to tell them apart.
          const y = p.y + (p.y > 0.5 ? -1 : 1) * (0.06 + 0.1 * random());
          if (this.photons.length + fresh.length < most) fresh.push({ x: p.x, y: min(max(y, 0.14), 0.86), way: p.way, chance: false });
        }
      }
      if (shut && !p.gone && was <= gate && p.x > gate) continue;
      if (!p.gone && p.way > 0 && was < front && p.x >= front) {
        if (hasFront && random() >= out) Object.assign(p, { way: -1, x: 2 * front - p.x });
        else { p.gone = true; this.made[2]++; }
      } else if (!p.gone && p.way < 0 && was > back && p.x <= back) {
        if (hasBack) Object.assign(p, { way: 1, x: 2 * back - p.x });
        else p.gone = true;
      }
      if (p.x < 1.06 && p.x > -0.06) kept.push(p);
    }
    this.photons = kept.concat(fresh);
    for (const s of this.strays) s.age += dt;
    this.strays = this.strays.filter((s) => s.age < 0.7);
  }
  /** As it stands, or the share `u` of the way from the step before to this one: the steps are fewer than the frames of a screen. */
  frame(u = 1) {
    const { time } = this;
    const [ago, behind] = [(1 - u) * this.dt, (1 - u) * this.dt * speed];
    const place = (p) => {
      if (u === 1) return [p.x, p.way];
      if (p.was === undefined) return [p.x - p.way * behind, p.way]; // it has only just come
      const x = p.was + p.went * (this.dt * speed - behind);
      if (p.way === p.went) return [x, p.way];
      const at = p.went > 0 ? front : back;
      return (x - at) * p.went > 0 ? [2 * at - x, p.way] : [x, p.went];
    };
    return {
      atoms: this.atoms.map((a) => [a.x, a.y, a.up ? 1 : 0, max(time - (a.up ? a.since : a.fell) - ago, 0), a.up ? 0 : a.by]),
      photons: this.photons.map((p) => {
        const [x, way] = place(p);
        return [x, p.y, way, p.chance ? 1 : 0, p.gone ? 1 : 0];
      }),
      strays: this.strays.map((s) => [s.x, s.y, s.dx, s.dy, max(s.age - ago, 0)]),
      lifted: this.lifted, made: [...this.made],
    };
  }
}
