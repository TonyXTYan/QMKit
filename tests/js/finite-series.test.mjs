import { test } from "node:test";
import assert from "node:assert/strict";
import { beat, field, finiteSeries, meanSquare } from "../../js/finite-series.js";

const near = (a, b, e = 1e-11) => assert.ok(Math.abs(a - b) <= e, `${a} != ${b}`);
const equalComplex = (a, b) => { near(a[0], b[0]); near(a[1], b[1]); };
const multiply = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c];
const cis = (t) => [Math.cos(t), Math.sin(t)];
const conjugate = ([a, b]) => [a, -b];
const square = ([a, b]) => a * a + b * b;
const tau = 2 * Math.PI;

test("the finite series copies its input, orders integer bins and refuses ambiguous or invalid data", () => {
  const teeth = [[3, 1, 2], [-2, 0, 1]];
  const s = finiteSeries(teeth, 0.25);
  teeth[0][1] = 99;
  assert.deepEqual(s.teeth, [[-2, 0, 1], [3, 1, 2]]);
  assert.ok(Object.isFrozen(s) && Object.isFrozen(s.teeth) && Object.isFrozen(s.teeth[0]));
  for (const offset of [-1, 1, Infinity, NaN]) assert.throws(() => finiteSeries([], offset), /offset/);
  for (const tooth of [[0.5, 1, 0], [Infinity, 1, 1], [0, NaN, 0], [0, 1, Infinity], [0, 1]]) assert.throws(() => finiteSeries([tooth]));
  assert.throws(() => finiteSeries([[1, 1, 0], [1, 0, 1]]), /duplicate/);
  assert.throws(() => finiteSeries(Array(1)), /each tooth/);
  assert.throws(() => field(s, Infinity), /time/);
  assert.throws(() => beat(s, s, 0.5), /shift/);
});

test("Parseval, the empty series and a single complex coefficient use dimensionless time", () => {
  const empty = finiteSeries();
  assert.deepEqual(field(empty, 0), [0, 0]);
  assert.equal(meanSquare(empty), 0);
  const a = finiteSeries([[0, 2, -1]], 0.5);
  equalComplex(field(a, 0.5), [1, 2]);
  assert.equal(meanSquare(a), 5);
  equalComplex(beat(a, a).amplitude, [5, 0]);

  const s = finiteSeries([[-2, 1, -2], [1, -0.5, 0], [3, 3, 4]], 0.125);
  const sum = Array.from({ length: 64 }, (_, k) => square(field(s, k / 64))).reduce((a,b) => a + b, 0) / 64;
  near(sum, meanSquare(s));
});

test("equal powers can reinforce or cancel one beat; another beat can remain", () => {
  const a = finiteSeries([[0, 1, 0], [1, 1, 0]], 0.25);
  const plus = finiteSeries([[0, 1, 0], [1, 1, 0]], 0.125);
  const minus = finiteSeries([[0, 1, 0], [1, -1, 0]], 0.125);
  assert.equal(meanSquare(plus), meanSquare(minus));
  assert.deepEqual(beat(a, plus), { frequency: 0.125, amplitude: [2, 0] });
  assert.deepEqual(beat(a, minus), { frequency: 0.125, amplitude: [0, 0] });
  assert.equal(square(beat(a, minus, 1).amplitude), 1);
  const disjoint = finiteSeries([[9, 1, 0]], 0.125);
  assert.deepEqual(beat(a, disjoint).amplitude, [0, 0]);
  assert.deepEqual(beat(a, finiteSeries()).amplitude, [0, 0]);
  assert.deepEqual(beat(finiteSeries(), a).amplitude, [0, 0]);
});

test("sum over the matching bins agrees with direct integration of the product", () => {
  const a = finiteSeries([[-1, 0.2, -1], [0, 3, 2], [2, 1, -1]], 0.375);
  const b = finiteSeries([[-2, 1, 2], [0, -1, 2], [1, 0.6, 0.8]], 0.125);
  for (const shift of [-4, -1, 0, 1, 2, 4, 6]) {
    const got = beat(a, b, shift);
    let re = 0, im = 0;
    for (let k = 0; k < 128; k++) {
      const t = k / 128;
      const product = multiply(field(a, t), conjugate(field(b, t)));
      const demodulated = multiply(product, cis(-tau * got.frequency * t));
      re += demodulated[0] / 128; im += demodulated[1] / 128;
    }
    equalComplex(got.amplitude, [re, im]);
    const reversed = beat(b, a, -shift);
    near(got.frequency, -reversed.frequency);
    equalComplex(got.amplitude, conjugate(reversed.amplitude));
  }
});

test("common phase reference and time-origin changes preserve the beat magnitude", () => {
  const a = finiteSeries([[0, 1, 2], [1, 3, -1]], 0.375);
  const b = finiteSeries([[0, 1, 0], [1, 0, 1]], 0.125);
  const transform = (s, phase) => finiteSeries(s.teeth.map(([n, re, im]) => [n, ...multiply([re, im], cis(phase(n + s.offset)))]), s.offset);
  for (const m of [-1, 0, 1]) {
    const original = beat(a, b, m);
    equalComplex(beat(transform(a, () => 1.23), transform(b, () => 1.23), m).amplitude, original.amplitude);
    const t0 = 0.27;
    const shifted = beat(transform(a, (n) => tau * n * t0), transform(b, (n) => tau * n * t0), m);
    equalComplex(shifted.amplitude, multiply(original.amplitude, cis(tau * original.frequency * t0)));
    near(square(shifted.amplitude), square(original.amplitude));
  }
});
