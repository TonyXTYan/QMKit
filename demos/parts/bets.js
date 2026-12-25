// Agents who do not know the phase between two slits, what they bet on where the next particle lands, and what each dot teaches them. No drawing
// here.
//
// Such an agent takes the particles as alike, one as good as another. By the quantum de Finetti theorem (Caves, Fuchs and Schack, J. Math. Phys.
// 43, 4537 (2002)) what they expect of the whole run can then be written as a mixture: weights over the phase φ, and for each φ the same wave for
// every particle. The weights an agent begins with are their own. A dot at y multiplies them by the chance p(y | φ) of a dot there, for every
// agent alike, which is Bayes's rule.

/** Weights over the phase: how sure an agent is (0 for no idea) that it is near `phase`. */
export const prior = ({ sure = 0, phase = Math.PI }) => (angle) => Math.exp(sure * (Math.cos(angle - phase) - 1));

export class Phases {
  /** For the wave of `parts/slit-paths.js`, and a screen from −reach to reach. Dots beyond it are left out, and the bets take that in. */
  constructor(wave, reach, n = 720) {
    this.wave = wave;
    this.angles = Float64Array.from({ length: n }, (_, j) => (2 * Math.PI * j) / n);
    this.cos = this.angles.map(Math.cos);
    this.sin = this.angles.map(Math.sin);
    // The chance to be on the screen at all depends a little on the phase.
    const steps = 2400;
    const y = Float64Array.from({ length: steps + 1 }, (_, i) => reach * ((2 * i) / steps - 1));
    const [a, b, c] = this.parts(y).map((v) => ((2 * reach) / steps) * (v.reduce((s, x) => s + x, 0) - (v[0] + v[steps]) / 2));
    this.on = this.angles.map((_, j) => a + b * this.cos[j] + c * this.sin[j]);
    // The highest that any bet can get.
    const least = Math.min(...this.on);
    const all = this.parts(y);
    this.most = all[0].reduce((m, v, i) => Math.max(m, v + Math.hypot(all[1][i], all[2][i])), 0) / least;
    this.clear();
  }
  clear() {
    this.seen = 0;
    this.told = new Float64Array(this.angles.length).fill(1); // what the dots say of each phase, up to a factor: the same for all agents
  }
  /** |ψ|² on the screen is a + b cos φ + c sin φ when the wave of the upper slit is turned by φ. */
  parts(y) {
    const [one, two] = this.wave.packets.map((packet) => packet.psi(y, this.wave.end));
    if (!two) return [one.re.map((v, i) => v * v + one.im[i] ** 2), new Float64Array(y.length), new Float64Array(y.length)];
    return [
      one.re.map((v, i) => v * v + one.im[i] ** 2 + two.re[i] ** 2 + two.im[i] ** 2),
      one.re.map((v, i) => 2 * (v * two.re[i] + one.im[i] * two.im[i])),
      one.re.map((v, i) => 2 * (one.im[i] * two.re[i] - v * two.im[i])),
    ];
  }
  /** A dot at y. */
  see(y) {
    const { told, cos, sin, on } = this;
    const [[a], [b], [c]] = this.parts(Float64Array.of(y));
    let most = 0;
    for (let j = 0; j < told.length; j++) most = Math.max(most, (told[j] *= Math.max(a + b * cos[j] + c * sin[j], 0) / on[j]));
    // What has become smaller than any number that matters is 0 from then on. An agent who holds on to such phases alone has no bets any more.
    for (let j = 0; j < told.length; j++) told[j] = told[j] < 1e-280 * most ? 0 : told[j] / most;
    this.seen++;
  }
  /** What an agent with these first weights expects after the dots, as three numbers from which `chances` has the bets for every place. */
  bets(first, told = this.told) {
    const { angles, cos, sin, on } = this;
    let [sum, flat, along, across] = [0, 0, 0, 0];
    for (let j = 0; j < told.length; j++) {
      const w = told[j] * first(angles[j]);
      sum += w;
      flat += w / on[j];
      along += (w * cos[j]) / on[j];
      across += (w * sin[j]) / on[j];
    }
    return [flat / sum, along / sum, across / sum];
  }
  /** The chance per length of a dot at each place, for such bets. The places come as `parts` has them. */
  chances([flat, along, across], [a, b, c]) {
    return a.map((v, i) => v * flat + b[i] * along + c[i] * across);
  }
}
