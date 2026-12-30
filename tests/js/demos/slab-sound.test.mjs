import { test } from "node:test";
import assert from "node:assert/strict";
import lab, { feedbackMoments, slabMode } from "../../../demos/slab-sound.js";
import { defaults } from "../../../demos/kit/define.js";
import { Run } from "../../../demos/kit/run.js";

const base = defaults(lab);
const near = (a, b) => assert.ok(Math.abs(a - b) < 1e-11 * (1 + Math.abs(b)), a + " differs from " + b);

test("the projected coupling uses the fourth power of a normalised axial wave", () => {
  for (const profile of ["periodic", "sine"]) for (const height of [0.25, 1.7, 3]) {
    const dz = height / 256;
    let norm = 0, overlap = 0;
    for (let j = 0; j < 256; j++) {
      const z = (j + 0.5) * dz;
      const chi = profile === "sine" ? Math.sqrt(2 / height) * Math.sin(Math.PI * z / height) : 1 / Math.sqrt(height);
      norm += dz * chi ** 2;
      overlap += dz * chi ** 4;
    }
    near(norm, 1);
    near(slabMode({ ...base, height, profile, coupling: 1.25 }).planar, 1.25 * overlap);
  }
});

test("matching the coupling to the thickness keeps the full dispersion, at fixed areal density", () => {
  for (const k of [1e-6, 0.25, 1, 2]) for (const density of [0.25, 2]) {
    const p = { ...base, density, k, height: 1.4, coupling: 1.4 };
    const result = slabMode(p);
    near(result.speed, Math.sqrt(density));
    near(result.omega, k * Math.sqrt(k * k / 4 + density));
    near(result.omega, slabMode({ ...p, height: 1, coupling: 1 }).omega);
    assert.ok(slabMode({ ...p, profile: "sine" }).omega > result.omega);
  }
});

test("the same detector noise drives the velocity and the filter, with opposite signs", () => {
  // Independent stationarity check for the linear stochastic equations in (x,v,z).
  for (const omega of [0.2, 1, 4]) for (const B of [0.1, 3, 8]) for (const g of [0.05, 1]) {
    const S = 0.37;
    const { xx, vv, zz, vz, inferred, total } = feedbackMoments(omega, { gain: g, bandwidth: B, noise: S });
    const A = [[0, 1, 0], [-omega * omega - g * B, 0, g * B], [B, 0, -B]];
    const C = [[xx, 0, 0], [0, vv, vz], [0, vz, zz]];
    const noise = [0, -g * B, B];
    for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) {
      let residual = S * noise[i] * noise[j];
      for (let k = 0; k < 3; k++) residual += A[i][k] * C[k][j] + C[i][k] * A[j][k];
      near(residual, 0);
    }
    near(total / inferred, 1 + g * B / (2 * omega ** 2));
  }
});

test("the lab separates the free wave from the stationary energy under feedback", () => {
  const run = new Run(lab);
  run.seek(5);
  const f = run.readings;
  near(f.total / f.inferred, 2);
  assert.ok(f.phase < f.referencePhase);
  run.set(lab.presets["Fast filter"]);
  run.seek(5);
  near(run.readings.phase, f.phase);
  near(run.readings.potential, f.potential);
  assert.ok(run.readings.kinetic > f.kinetic);
  run.set(lab.presets["Match the waves"]);
  run.seek(5);
  near(run.readings.phase, f.referencePhase);
});
