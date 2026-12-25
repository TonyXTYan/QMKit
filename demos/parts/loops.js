// The electron's magnetism, a = (g − 2)/2, loop by loop: all diagrams with a given number of loops, how many there are, and what each of the seven with two loops gives.
// Nothing here draws. Terms are in units of (α/π)ⁿ for n loops.
//
// A diagram is an electron line with vertices 0 to `line` − 1 on it, closed electron loops with the vertices that follow, `rings` of them each, and `to`, the other end of the photon at
// each vertex. The photon of the magnet comes in at the vertex `at`, where `to` is −1.

const { PI, log, log10, max, min } = Math;
const ZETA3 = 1.2020569031595942;

// --- all diagrams ---------------------------------------------------------------------------------------------------------------
/** Ways to write `n` as a sum of even numbers, the largest first. */
function evens(n, most = n) {
  if (!n) return [[]];
  const all = [];
  for (let k = min(n, most); k >= 2; k -= 2) for (const rest of evens(n - k, k)) all.push([k, ...rest]);
  return all;
}
const orders = (list) => (list.length < 2 ? [list] : list.flatMap((v, i) => orders([...list.slice(0, i), ...list.slice(i + 1)]).map((o) => [v, ...o])));
/** Ways to name the vertices of the closed loops that change nothing: turn each round, and swap those of equal size. Not the one with the magnet's photon. */
function namings(line, rings, fixed) {
  const first = rings.map((_, i) => line + rings.slice(0, i).reduce((a, b) => a + b, 0));
  const whole = line + rings.reduce((a, b) => a + b, 0);
  const swaps = orders(rings.map((_, i) => i)).filter((o) => o.every((j, i) => rings[i] === rings[j] && (i !== fixed || j === i)));
  const all = [];
  for (const o of swaps) {
    const turn = (i, name) => {
      if (i === rings.length) return void all.push(name.slice());
      for (let s = 0; s < (i === fixed ? 1 : rings[i]); s++) {
        for (let k = 0; k < rings[i]; k++) name[first[i] + k] = first[o[i]] + ((k + s) % rings[i]);
        turn(i + 1, name);
      }
    };
    turn(0, Array.from({ length: whole }, (_, i) => i));
  }
  return all.slice(1); // the first changes no name
}
/** Whether a diagram stays in one piece whichever single line is cut. Otherwise it is made of smaller ones, or belongs to the electron or photon that comes in. */
function whole(line, rings, to) {
  const n = to.length;
  const ends = [];
  for (let i = 0; i + 1 < line; i++) ends.push([i, i + 1]);
  let from = line;
  for (const k of rings) {
    for (let i = 0; i < k; i++) ends.push([from + i, from + ((i + 1) % k)]);
    from += k;
  }
  for (let i = 0; i < n; i++) if (to[i] > i) ends.push([i, to[i]]);
  const full = (1 << n) - 1;
  for (let cut = 0; cut < ends.length; cut++) {
    let seen = 1;
    for (let before = 0; before !== seen;) {
      before = seen;
      for (let e = 0; e < ends.length; e++) {
        if (e === cut) continue;
        const both = (1 << ends[e][0]) | (1 << ends[e][1]);
        if (seen & both) seen |= both;
      }
    }
    if (seen !== full) return false;
  }
  return true;
}
const kept = new Map();
/**
 * All diagrams of the electron's magnetism with `n` loops, those without a closed electron loop first. Left out are those that fall in two when one line is cut, and those with an odd
 * number of photons on a closed loop: the same loop run the other way takes away what they give (Furry's theorem). Two ways round a closed loop are two diagrams.
 */
export function diagrams(n) {
  if (kept.has(n)) return kept.get(n);
  const all = [];
  for (let line = 2 * n + 1; line >= 3; line -= 2) {
    for (const rings of evens(2 * n + 1 - line)) {
      const places = Array.from({ length: line }, (_, i) => [i, -1]);
      let from = line;
      rings.forEach((k, i) => {
        if (rings.indexOf(k) === i) places.push([from, i]);
        from += k;
      });
      for (const [at, fixed] of places) {
        const others = rings.length ? namings(line, rings, fixed) : [];
        const to = new Int8Array(2 * n + 1).fill(-2);
        to[at] = -1;
        const smallest = () => others.every((name) => {
          for (let i = 0; i < to.length; i++) {
            const it = to[name[i]];
            const d = (it < 0 ? it : name.indexOf(it)) - to[i];
            if (d) return d > 0;
          }
          return true;
        });
        const join = (i) => {
          while (i < to.length && to[i] !== -2) i++;
          if (i === to.length) {
            if (whole(line, rings, to) && smallest()) all.push({ line, rings, at, to: to.slice() });
            return;
          }
          for (let j = i + 1; j < to.length; j++) {
            if (to[j] !== -2) continue;
            [to[i], to[j]] = [j, i];
            join(i + 1);
            [to[i], to[j]] = [-2, -2];
          }
        };
        join(0);
      }
    }
  }
  kept.set(n, all);
  return all;
}
/** A diagram in letters, one for each photon in the order of the electron line, and · for the magnet's: "ab·ab". What is on closed loops follows in brackets. */
export function spelled({ line, rings, at, to }) {
  const names = {};
  let next = 0;
  const text = Array.from(to, (j, i) => (i === at ? "·" : (names[i] ??= names[j] = "abcdefgh"[next++])));
  let from = line;
  return text.slice(0, line).join("") + rings.map((k) => `(${text.slice(from, (from += k)).join("")})`).join("");
}

/**
 * Which diagram of its number of loops this is, whatever its vertices are called: { n, index }, or null if it is none of them. `rings` are lists of vertices, in the way the electron
 * goes round, `along` those on the electron line, and `mate` gives the vertex at the other end of a photon, or null for the magnet's.
 */
export function among({ along, rings, mate }) {
  const magnet = (ring) => ring.findIndex((v) => mate.get(v) === null);
  const sorted = rings.map((r) => (magnet(r) > 0 ? [...r.slice(magnet(r)), ...r.slice(0, magnet(r))] : r)).sort((a, b) => b.length - a.length || magnet(b) - magnet(a));
  const all = [...along, ...sorted.flat()];
  const n = (all.length - 1) / 2;
  if (!Number.isInteger(n) || n < 1 || n > 5 || rings.some((r) => r.length % 2)) return null;
  const place = new Map(all.map((v, i) => [v, i]));
  const to = all.map((v) => (mate.get(v) === null ? -1 : place.get(mate.get(v))));
  const fixed = sorted.findIndex((r) => magnet(r) === 0);
  const same = (d, name) => d.to.every((j, i) => (to[name[i]] < 0 ? j === -1 : j === name.indexOf(to[name[i]])));
  const names = [all.map((_, i) => i), ...(sorted.length ? namings(along.length, sorted.map((r) => r.length), fixed) : [])];
  const index = diagrams(n).findIndex((d) => d.line === along.length && d.rings.join() === sorted.map((r) => r.length).join() && names.some((name) => same(d, name)));
  return index < 0 ? null : { n, index };
}

// --- how many -------------------------------------------------------------------------------------------------------------------
const FAR = 120;
/**
 * How many there are with 1, 2, … loops, without drawing them. In a world without space or time every diagram counts 1, and the sum over all of them is an integral over one number A
 * (Cvitanović, Lautrup and Pearson, 1978): with ⟨·⟩ the mean over a normal A, closed loops bring 1/√(1 − xA²) and the electron line 1/(1 − xA²). What is left of ⟨A²(1 − xA²)^(−3/2)⟩
 * after the lines outside have been taken off, S twice and D once, are the diagrams wanted here.
 */
const COUNTS = (() => {
  const n = FAR + 1;
  // The mean of A^(2k + more) (1 − xA²)^(−half/2), as a series in x
  const mean = (half, more) => {
    const out = [more ? 1 : 1];
    for (let k = 1; k <= n; k++) out.push((out[k - 1] * (half / 2 + k - 1) * (2 * k - 1 + more)) / k);
    return out;
  };
  const times = (a, b) => a.map((_, k) => a.slice(0, k + 1).reduce((s, v, i) => s + v * b[k - i], 0));
  const over = (a, b) => {
    const q = [];
    for (let k = 0; k < a.length; k++) q.push(a[k] - q.reduce((s, v, i) => s + v * b[k - i], 0));
    return q;
  };
  const none = mean(1, 0);
  const S = over(mean(3, 0), none);
  const D = over(mean(1, 2), none);
  return over(over(over(mean(3, 2), none), times(S, S)), D);
})();
/** The number of diagrams with n loops: a whole number, exact up to 13 loops. */
export const count = (n) => Math.round(COUNTS[n]);
const TEND = COUNTS[FAR] / COUNTS[FAR - 1] - 2 * FAR; // each further loop brings 2n + this times as many
/** The logarithm to base 10 of that number, for any n. */
export const digits = (n) => {
  let v = log10(COUNTS[min(n, FAR)]);
  for (let k = FAR + 1; k <= n; k++) v += log10(2 * k + TEND);
  return v;
};
/** From how many loops on there are so many more diagrams with each that a factor α/π for one more loop no longer makes up for it. */
export const turning = (alpha) => {
  const each = PI / alpha;
  for (let n = 1; n < FAR; n++) if (COUNTS[n + 1] / COUNTS[n] >= each) return n;
  return Math.ceil((each - TEND) / 2) - 1;
};

// --- the seven with two loops ---------------------------------------------------------------------------------------------------
/** The kinds among them, with what each gives: in the gauge ξ (1 is Feynman's, 0 Landau's) and with a mass lent to the photon, L = ln(m/λ), once charge and mass are the measured ones. */
export const KINDS = Object.freeze({
  crossed: { name: "crossed", value: (xi) => (6 + 13 * PI ** 2 - 30 * PI ** 2 * log(2) + 45 * ZETA3) / 36 - ((1 - xi) * (12 + PI ** 2)) / 36 - (1 - xi) ** 2 / 16 },
  ladder: { name: "ladder", value: (xi) => (33 + 8 * PI ** 2) / 144 + ((1 - xi) * (12 + PI ** 2)) / 36 + (1 - xi) ** 2 / 16 },
  corner: { name: "corner", value: (xi, L) => (-201 + 4 * PI ** 2 + 24 * PI ** 2 * log(2) - 36 * ZETA3) / 144 - ((1 - xi) * (21 - 2 * PI ** 2)) / 144 + ((3 - xi) * L) / 4 },
  self: { name: "on the line", value: (xi, L) => (33 - 4 * PI ** 2) / 144 + ((1 - xi) * (21 - 2 * PI ** 2)) / 144 - ((3 - xi) * L) / 4 },
  pair: { name: "with a pair", value: () => 119 / 36 - PI ** 2 / 3 },
});
const SPELT = { "ab·ab": "crossed", "ab·ba": "ladder", "aba·b": "corner", "a·bab": "corner", "abb·a": "self", "a·bba": "self", "a·b(ab)": "pair" };
export const kindOfTwo = (diagram) => SPELT[spelled(diagram)];
/** The seven in the order in which the lab shows them. */
export const SEVEN = Object.freeze(["ab·ab", "ab·ba", "aba·b", "a·bab", "abb·a", "a·bba", "a·b(ab)"].map((s) => ({ diagram: diagrams(2).find((d) => spelled(d) === s), kind: SPELT[s] })));
/** What each of the seven gives, times (α/π)². */
export const seven = (xi = 1, lent = 1e-3) => SEVEN.map(({ kind }) => KINDS[kind].value(xi, -log(lent)));
/** What they give together: Petermann's and Sommerfield's number of 1957. */
export const TWO = 197 / 144 + PI ** 2 / 12 + (3 * ZETA3) / 4 - (PI ** 2 * log(2)) / 2;
