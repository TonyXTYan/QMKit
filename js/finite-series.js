// A finite complex Fourier series on a dimensionless grid of unit spacing.
// The offset and the coefficients are prescribed numbers for a mathematical illustration;
// this module does not compute any material response, propagation or experimental spectrum.

const TAU = 2 * Math.PI;

/** E(t) = Σ a_n exp(2πi(n + offset)t), with a_n = re + i im and dimensionless t.
 * Teeth are [integer n, real part, imaginary part]. No normalisation is applied.
 * Repeated indices are rejected (combine their complex amplitudes explicitly).
 */
export function finiteSeries(teeth = [], offset = 0) {
  if (!Number.isFinite(offset) || offset < 0 || offset >= 1) throw new RangeError("finite series: offset must be in [0, 1)");
  if (!Array.isArray(teeth)) throw new TypeError("finite series: teeth must be an array");
  const seen = new Set();
  const made = Array.from(teeth, (tooth) => {
    if (!Array.isArray(tooth) || tooth.length !== 3) throw new TypeError("finite series: each tooth must be [integer index, real, imaginary]");
    const [n, re, im] = tooth;
    if (!Number.isSafeInteger(n) || !Number.isFinite(re) || !Number.isFinite(im)) throw new RangeError("finite series: tooth indices must be safe integers and amplitudes finite");
    if (seen.has(n)) throw new RangeError("finite series: duplicate index");
    seen.add(n);
    return Object.freeze([n, re, im]);
  }).sort((a, b) => a[0] - b[0]);
  return Object.freeze({ offset, teeth: Object.freeze(made) });
}

/** Direct evaluation of the finite sum, returning [real, imaginary]. */
export function field(series, t) {
  if (!Number.isFinite(t)) throw new RangeError("finite series: time must be finite");
  let re = 0, im = 0;
  for (const [n, a, b] of series.teeth) {
    const phase = TAU * (n + series.offset) * t;
    const c = Math.cos(phase), s = Math.sin(phase);
    re += a * c - b * s;
    im += a * s + b * c;
  }
  return [re, im];
}

/** Mean squared modulus over one unit of time (Parseval's identity). */
export function meanSquare(series) {
  return series.teeth.reduce((sum, [, re, im]) => sum + re * re + im * im, 0);
}

/** The complex Fourier coefficient of A(t) conjugate(B(t)) at m + offset_A − offset_B.
 * The result is an amplitude, not an intensity; shift m is an integer. Only common shifted
 * indices contribute, with their phases retained. No normalisation or propagation is implied.
 */
export function beat(A, B, m = 0) {
  if (!Number.isSafeInteger(m)) throw new RangeError("finite series: beat shift must be a safe integer");
  const right = new Map(B.teeth.map(([n, re, im]) => [n, [re, im]]));
  let re = 0, im = 0;
  for (const [n, a, b] of A.teeth) {
    const other = right.get(n - m);
    if (!other) continue;
    const [c, d] = other;
    re += a * c + b * d;
    im += b * c - a * d;
  }
  return { frequency: m + A.offset - B.offset, amplitude: [re, im] };
}
