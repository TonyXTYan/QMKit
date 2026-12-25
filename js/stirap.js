// Stimulated Raman adiabatic passage (STIRAP): a three-level Lambda system, closed unless its middle state loses.
// Units: ħ = 1; all frequencies are angular frequencies; time is in reciprocal frequency units.
// In JavaScript only: it stands beside qmkit.js and is no part of the library that every implementation has. docs/stirap-courier.md says more.
//
//     import { stirap } from "./stirap.js";

export const stirap = Object.freeze({
  /** Instantaneous dark state on two-photon resonance, in basis |1>, |e>, |3>. Null for zero fields. */
  darkState({ pump, stokes }) {
    if (![pump, stokes].every(Number.isFinite)) throw new RangeError("stirap: couplings must be finite");
    const scale = Math.max(Math.abs(pump), Math.abs(stokes));
    if (!scale) return null;
    const p = pump / scale, s = stokes / scale, n = Math.hypot(p, s);
    return [s / n, 0, -p / n];
  },
  /**
   * Integrate i dψ/dt = Hψ, initially |1>. H = [[0,P/2,0],[P/2,Δ,S/2],[0,S/2,δ]].
   * Positive delay means Stokes first. Delay and Gaussian sigma are fractions of total duration.
   * Both pulse envelopes have peak amplitude Ω. No measurement or normalization correction.
   * `loss` is the rate at which |e> decays out of the three states: H then has −i·loss/2 there, and populations are shares of all that started.
   * `lost` is that rate times the time spent in |e>, and `normError` how far that and what is left miss 1.
   * RK4 at fixed steps, sampled uniformly, with a conservative default bound on the angular phase per step.
   */
  evolve({ duration = 60, amplitude = 1, delay = 0.2, width = 0.12, detuning = 0, twoPhoton = 0, loss = 0, steps, samples = 240 } = {}) {
    if (![duration, amplitude, delay, width, detuning, twoPhoton, loss].every(Number.isFinite)
      || loss < 0 || duration <= 0 || amplitude < 0 || Math.abs(delay) > 1 || width <= 0 || width > 0.5) {
      throw new RangeError("stirap: require finite frequencies, loss >= 0, duration > 0, amplitude >= 0, |delay| <= 1 and 0 < width <= 0.5");
    }
    if (!Number.isInteger(samples) || samples < 1 || samples > 10000) throw new RangeError("stirap: samples must be 1..10000");
    const rate = Math.max(amplitude + Math.abs(detuning), amplitude / 2 + Math.abs(twoPhoton), loss, 1 / (duration * width));
    steps ??= Math.max(samples, 240, Math.ceil(24 * duration * rate));
    if (!Number.isInteger(steps) || steps < samples || steps > 1000000) throw new RangeError("stirap: steps must be an integer between samples and 1000000");
    const pulse = (t) => {
      const x = t / duration - 0.5;
      return [amplitude * Math.exp(-0.5 * ((x - delay / 2) / width) ** 2),
        amplitude * Math.exp(-0.5 * ((x + delay / 2) / width) ** 2)];
    };
    const h = duration / steps, y = new Float64Array([1, 0, 0, 0, 0, 0]);
    const k1 = new Float64Array(6), k2 = new Float64Array(6), k3 = new Float64Array(6), k4 = new Float64Array(6), z = new Float64Array(6);
    const deriv = (p, s, v, k) => {
      p *= 0.5; s *= 0.5;
      k[0] = p * v[3]; k[1] = -p * v[2];
      k[2] = p * v[1] + detuning * v[3] + s * v[5] - (loss / 2) * v[2];
      k[3] = -p * v[0] - detuning * v[2] - s * v[4] - (loss / 2) * v[3];
      k[4] = s * v[3] + twoPhoton * v[5]; k[5] = -s * v[2] - twoPhoton * v[4];
    };
    const mix = (k, by) => { for (let j = 0; j < 6; j++) z[j] = y[j] + by * k[j]; };
    const pop = (j) => y[2 * j] ** 2 + y[2 * j + 1] ** 2;
    let maximumIntermediate = 0, normError = 0, next = 1, exposure = 0, before = 0;
    const points = [];
    const record = (t, p, s) => {
      const [initial, intermediate, target] = [pop(0), pop(1), pop(2)];
      points.push({ t, pump: p, stokes: s, initial, intermediate, target,
        re: [y[0], y[2], y[4]], im: [y[1], y[3], y[5]], maximumIntermediate, exposure });
    };
    record(0, ...pulse(0));
    for (let i = 1; i <= steps; i++) {
      const t = (i - 1) * h, a = pulse(t), b = pulse(t + h / 2), c = pulse(i * h);
      deriv(...a, y, k1); mix(k1, h / 2);
      deriv(...b, z, k2); mix(k2, h / 2);
      deriv(...b, z, k3); mix(k3, h);
      deriv(...c, z, k4);
      for (let j = 0; j < 6; j++) y[j] += h * (k1[j] + 2 * k2[j] + 2 * k3[j] + k4[j]) / 6;
      const middle = pop(1);
      maximumIntermediate = Math.max(maximumIntermediate, middle);
      exposure += 0.5 * h * (before + middle); before = middle;
      normError = Math.max(normError, Math.abs(pop(0) + middle + pop(2) + loss * exposure - 1));
      if (i >= Math.ceil(next * steps / samples)) { record(i * h, ...c); next++; }
    }
    return { points, steps, fidelity: pop(2), maximumIntermediate, exposure, lost: loss * exposure, normError };
  },
});
