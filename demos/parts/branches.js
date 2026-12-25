// The branches of many worlds, for a screen cut into stretches: their weights, and what all of them together look like after many dots. No drawing
// here.
//
// A branch is a history: in which stretch each dot has landed. Its weight is the product of the |ψ|² of those stretches. Of N dots, k may be in the
// bright stretches, those with more than their even share of |ψ|². All the branches with the same k together weigh C(N, k) pᵏ (1 − p)ᴺ⁻ᵏ, where p is
// the |ψ|² of the bright stretches. Counted one each they are C(N, k) mᵏ (n − m)ᴺ⁻ᵏ of nᴺ, where m of the n stretches are bright.

/** In which of n even stretches of a screen from −reach to reach a place is, from below. */
export const stretch = (y, reach, n) => Math.min(n - 1, Math.max(0, Math.floor(((y + reach) / (2 * reach)) * n)));

/** The weight of each of n even stretches, from the chance of being below evenly spaced places from the one end of the screen to the other. */
export function weigh(sums, n) {
  const last = sums.length - 1;
  const at = (v) => {
    const i = Math.min(Math.floor(v), last - 1);
    return sums[i] + (sums[i + 1] - sums[i]) * (v - i);
  };
  return Float64Array.from({ length: n }, (_, i) => at((last * (i + 1)) / n) - at((last * i) / n));
}

/** What is known of a branch from how many of its dots are in each stretch. */
export function branch(weights, tally) {
  const n = weights.length;
  const bright = Array.from(weights, (w) => w > 1 / n + 1e-9);
  const over = (values) => values.reduce((s, v, i) => s + (bright[i] ? v : 0), 0);
  return {
    bright, dots: tally.reduce((a, b) => a + b, 0), hits: over(Array.from(tally)),
    born: over(Array.from(weights)), even: over(Array.from(weights, () => 1 / n)),
    // The weight itself soon is smaller than any number that a computer has.
    log10: tally.reduce((s, k, i) => s + (k ? k * Math.log10(weights[i]) : 0), 0),
  };
}

/** The binomial chances of k out of N, each with chance p: `chances[i]` is for k = from + i. Those too small to see are left out. */
export function pile(N, p) {
  if (p <= 0 || p >= 1) return { from: p >= 1 ? N : 0, chances: Float64Array.of(1) };
  const top = Math.min(N, Math.floor((N + 1) * p));
  const odds = p / (1 - p);
  const [down, up] = [[], []];
  // From the likeliest k to both sides, each from its neighbour, and then all of them made to add up to 1.
  for (let k = top, v = 1; k > 0 && v > 1e-16; k--) down.push((v *= k / ((N - k + 1) * odds)));
  for (let k = top, v = 1; k < N && v > 1e-16; k++) up.push((v *= ((N - k) * odds) / (k + 1)));
  const chances = Float64Array.from([...down.reverse(), 1, ...up]);
  const sum = chances.reduce((a, b) => a + b, 0);
  return { from: top - down.length, chances: chances.map((v) => v / sum) };
}

/** How much of a pile has a share k/N within `by` of `at`. */
export const within = ({ from, chances }, N, at, by) => chances.reduce((s, v, i) => s + (Math.abs((from + i) / N - at) <= by + 1e-12 ? v : 0), 0);
