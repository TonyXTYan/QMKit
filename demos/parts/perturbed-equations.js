// The equations of the perturbation theory lab with their numbers in them: the Hamiltonian, the state and the energy, as a strip of three lines under a picture or as a
// sheet of its own. `linesOf` says what they are and draws nothing.

import { SANS, polyline, signed } from "../kit/draw.js";
import { formula } from "./diagram-picture.js";

const { abs, max, min } = Math;
const digits = (n, set) => [...String(n)].map((d) => (d === "-" ? set[10] : set[d])).join("");
const UP = "⁰¹²³⁴⁵⁶⁷⁸⁹⁻";
/** A number with three decimals, so that a line keeps its width while it changes, or with a power of ten where it is too large for that. */
export const fixed = (v) => {
  if (!Number.isFinite(v)) return "too large";
  if (abs(v) < 1e4) return signed(v, 3);
  const [m, e] = abs(v).toExponential(1).split("e");
  return `${v < 0 ? "−" : ""}${m} × 10${digits(+e, UP)}`;
};
/** The same behind a sign: "+ 0.200" and "− 0.200". */
const added = (v) => (signed(v, 3).startsWith("−") ? `− ${fixed(abs(v))}` : `+ ${fixed(abs(v))}`);

/** H0 and V in letters, with the places and widths that are set. Lengths are in L, the width of the box, or in a = √(ħ/mω). */
export function hamiltonian({ system, change, change2, place, placeY, width, stretch }) {
  const hill = (x, at, wide, unit) => `(${x}${at < 0 ? " + " : " − "}${abs(at).toFixed(2)}${unit})²/2(${wide.toFixed(2)}${unit})²`;
  if (system === "box") {
    const bump = `exp(−${hill("x", (1 + place) / 2, width / 2, "L")})`;
    return { rest: "p²/2m,  0 < x < L", V: { tilt: "2x/L − 1", bump, dip: `−${bump}`, quartic: "(2x/L − 1)⁴", drawn: "the curve that is drawn" }[change] };
  }
  if (system === "oscillator") {
    const bump = `exp(−${hill("x", 3 * place, 3 * width, "a")})`;
    return { rest: "p²/2m + mω²x²/2", V: { tilt: "x/a", bump, dip: `−${bump}`, quartic: "(x/a)⁴", drawn: "the curve that is drawn" }[change] };
  }
  if (system === "square") {
    const long = stretch === 1 ? "L" : "L′";
    const bump = `exp(−${hill("x", (1 + place) / 2, width / 2, "L")} − ${hill("y", (1 + placeY) / 2, width / 2, long)})`;
    return { rest: `(p_x² + p_y²)/2m,  0 < x < L,  0 < y < ${stretch === 1 ? "L" : `${stretch.toFixed(2)}L = L′`}`, V: { bump, dip: `−${bump}`, tilt: "2x/L − 1", saddle: `(2x/L − 1)(2y/${long} − 1)` }[change2] };
  }
  return null; // the matrices themselves say it
}

/** A state as pieces: its largest parts, at most `most` of them, in the order of the levels. `names` are those of the old states. */
export function ket(shares, names, most = 4) {
  const parts = Array.from(shares, (v, i) => ({ v, i })).sort((a, b) => abs(b.v) - abs(a.v)).slice(0, most).filter(({ v }) => abs(v) >= 5e-4).sort((a, b) => a.i - b.i);
  const whole = parts.reduce((s, { v }) => s + v * v, 0) > 1 - 1e-6;
  return parts.map(({ v, i }, k) => `${k ? ` ${added(v)}` : fixed(v)} |${names[i]}⟩`).join("") + (whole ? "" : " + …");
}

/**
 * What stands in the lines: `name` of the level, `strength` with its unit, `hamiltonian`, `state` for each of exact, first and last, and for one level `terms`: what each order
 * adds at this strength, with `sums`. For levels taken together there is `matrix` instead, whose eigenvalues their energies are.
 */
export function linesOf(f, params, name) {
  const names = Array.from(f.shares.exact, (_, i) => name(i));
  const state = Object.fromEntries(["exact", "first", "last"].map((k) => [k, ket(f.shares[k], names)]));
  return { name: names[f.at], names, state, hamiltonian: hamiltonian(params), terms: f.terms, matrix: f.effective };
}

/** How wide plain words are. A still cannot measure, so there each letter is half as wide as it is high. */
const wordsWide = (c, words, size) => (c.measureText("i").width === c.measureText("W").width ? 0.52 * size * words.length : c.measureText(words).width);

/** The first of some words for the same thing, longest first, that is no wider than `most`, or the last of them. The font has 12 pixels. */
export const fitting = (c, words, most) => words.find((it) => wordsWide(c, it, 12) <= most) ?? words.at(-1);

// --- setting them -----------------------------------------------------------------------------------------------------------------------
/** Pieces [words, colour] one after the other on one line, all of them smaller if they are wider than `most`. A piece whose third entry is true is no formula but plain words. */
function line(c, pieces, x, y, most, size) {
  const wide = (s) => pieces.reduce((sum, [words, , plain]) => {
    if (!plain) return sum + formula(c, words, 0, 0, { size: s, align: "left", quiet: true });
    c.font = `${0.8 * s}px ${SANS}`;
    return sum + wordsWide(c, words, 0.8 * s);
  }, 0);
  const s = size * min(1, most / wide(size));
  let at = x;
  for (const [words, colour, plain] of pieces) {
    if (plain) {
      c.font = `${0.8 * s}px ${SANS}`;
      c.textAlign = "left";
      c.fillStyle = colour;
      c.fillText(words, at, y);
      at += wordsWide(c, words, 0.8 * s);
    } else at += formula(c, words, at, y, { size: s, colour, align: "left" });
  }
  return at - x;
}
/** A square matrix with a bracket on each side, in cells of `wide` by `tall`: `m` is flat. `mark(i, j)` gives an entry's colour. Returns its width. */
function matrix(c, theme, m, n, x, y, wide, tall, mark, places = 2) {
  const w = n * wide + 8;
  const h = n * tall;
  for (const [at, turn] of [[x, 1], [x + w, -1]]) polyline(c, [[at + 5 * turn, y], [at, y], [at, y + h], [at + 5 * turn, y + h]], theme.soft, 1.2);
  const size = min(13, 0.68 * tall, 0.3 * wide);
  c.font = `${size}px ${SANS}`;
  c.textAlign = "right";
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      c.fillStyle = mark(i, j);
      c.fillText(abs(m[i * n + j]) < 999.5 ? signed(m[i * n + j], places) : fixed(m[i * n + j]), x + 3 + (j + 0.92) * wide, y + (i + 0.5) * tall + 0.35 * size);
    }
  }
  c.textAlign = "left";
  return w;
}

/** The energy as a sum with its numbers: the orders in their hues, those above the second as one. */
function energyLine(f, theme, hues, unit) {
  const { terms } = f;
  const order = f.orders.at(-1);
  const pieces = [["E ≈ ", theme.ink], [fixed(terms[0]), theme.ink]];
  if (order >= 1) pieces.push([` ${added(terms[1])}`, hues[0]]);
  if (order >= 2) pieces.push([` ${added(terms[2])}`, hues[f.orders.indexOf(2)]]);
  if (order >= 3) pieces.push([` ${added(terms.slice(3, order + 1).reduce((s, v) => s + v, 0))}`, hues.at(-1)]);
  pieces.push([` = ${fixed(f.now.at(-1))}`, hues.at(-1)], [`${unit}   exact: `, theme.soft, true], [fixed(f.energy), theme.strong]);
  return pieces;
}

/** Whether three lines have room under a picture of this size, and how high they are. */
export const stripHeight = (w, h) => (w >= 560 && h >= 420 ? 82 : 0);

/** The strip: [x, y, w, h] is its place. `hues` are those of the orders shown, `unit` the unit of energy, and `strength` the strength in words. */
export function drawStrip(c, theme, f, params, { name, hues, unit, strength }, [x, y, w, h]) {
  const told = linesOf(f, params, name);
  const row = h / 3;
  const size = min(17, 0.68 * row);
  polyline(c, [[x, y - 2], [x + w, y - 2]], theme.line, 1);
  const at = (k) => y + (k + 0.72) * row;
  const space = unit ? ` ${unit}` : "";
  const H = told.hamiltonian;
  line(c, H
    ? [["H = H_0 + λV = ", theme.ink], [`${H.rest.split(",")[0]} + `, theme.ink], [strength, theme.strong], [` [${H.V}]`, theme.ink]]
    : [["H = H_0 + λV,   λ = ", theme.ink], [strength, theme.strong]], x, at(0), w, size);
  line(c, [[`|ψ⟩ = `, theme.ink], [told.state.exact, theme.strong], ["   exact", theme.soft, true]], x, at(1), w, size);
  if (told.terms) line(c, energyLine(f, theme, hues, space), x, at(2), w, size);
  else line(c, [["E ≈ ", theme.ink], [fixed(f.now.at(-1)), hues.at(-1)], [`${space}, an eigenvalue of the levels' own matrix   exact: `, theme.soft, true], [fixed(f.energy), theme.strong]], x, at(2), w, size);
}

/** The sheet: the Hamiltonian in letters and as a table of numbers, the state and the energy in each of the orders shown. `titles` are what the orders are called. */
export function drawSheet(c, theme, f, params, { name, hues, unit, strength, titles }, [x, y, w, h]) {
  const told = linesOf(f, params, name);
  const { block } = f;
  const n = block.rows.length;
  const small = matrixSystem(params);
  const orders = f.orders.length;
  const space = unit ? ` ${unit}` : "";
  // Rows of text, and what is left of the height for the tables.
  const rows = 3 + (small ? 1 : 3) + (1 + 1 + (orders > 1 ? 2 : 1)) + (told.terms ? 3 : 2);
  const group = told.matrix ? told.matrix.size : 0;
  const tall = min(24, max(11, (h - rows * 19) / (n + group + 0.6)));
  const row = min(25, max(14, (h - (n + group) * tall - 6) / rows));
  const size = min(17, 0.74 * row);
  let at = y;
  const head = (words) => {
    at += row;
    c.font = `12px ${SANS}`;
    c.textAlign = "left";
    c.fillStyle = theme.soft;
    c.fillText(fitting(c, [words].flat(), w), x, at - 0.28 * row);
  };
  const say = (pieces) => {
    at += row;
    line(c, pieces, x, at - 0.28 * row, w, size);
  };

  head("The Hamiltonian");
  say([["H = H_0 + λV,   λ = ", theme.ink], [strength, theme.strong]]);
  if (small) {
    const wide = min(56, (w - 90) / (2 * n));
    const mid = at + (n * tall) / 2 + 0.3 * size;
    let from = x + formula(c, "H = ", x, mid, { size, colour: theme.ink, align: "left" });
    from += matrix(c, theme, block.h0, n, from, at + 2, wide, tall, (i, j) => (i === j ? theme.strong : theme.soft)) + 6;
    from += formula(c, "+ λ ", from, mid, { size, colour: theme.ink, align: "left" });
    matrix(c, theme, block.V, n, from, at + 2, wide, tall, (i, j) => (block.V[i * n + j] ? theme.ink : theme.soft));
    at += n * tall + 6;
  } else {
    say([["H_0 = ", theme.ink], [told.hamiltonian.rest, theme.ink]]);
    say([["V = ", theme.ink], [told.hamiltonian.V, theme.ink]]);
    head([`Between the old states, ⟨i|H|j⟩ in ${unit}: ${n} of ${f.count} rows, live`, `⟨i|H|j⟩ in ${unit}, ${n} of ${f.count} rows`]);
    const side = min(44, 0.14 * w);
    const wide = min(66, (w - side - 14) / n);
    c.font = `${min(12, 0.66 * tall)}px ${SANS}`;
    c.fillStyle = theme.soft;
    block.rows.forEach((i, k) => c.fillText(`|${name(i)}⟩`, x, at + (k + 0.5) * tall + 6));
    matrix(c, theme, block.h, n, x + side, at + 2, wide, tall, (i, j) => (i === j ? theme.strong : theme.ink), 3);
    at += n * tall + 6;
  }

  head(`The state that grows out of |${told.name}⟩`);
  if (told.terms) say([["|ψ⟩ = |n⟩ + λ Σ_k V_kn/(E_n − E_k) |k⟩ + …", theme.soft]]);
  else say([["|ψ⟩ = Σ_j c_j (|j⟩ + λ Σ_k V_kj/(E_j − E_k) |k⟩) + …", theme.soft], [`   j: ${f.group.map((i) => name(i)).join(" and ")}`, theme.soft, true]]);
  say([["|ψ⟩ = ", theme.ink], [told.state.exact, theme.strong], ["   exact", theme.soft, true]]);
  say([["|ψ⟩ ≈ ", theme.ink], [told.state.first, hues[0]], [`   ${titles[0]}`, theme.soft, true]]);
  if (orders > 1) say([["|ψ⟩ ≈ ", theme.ink], [told.state.last, hues.at(-1)], [`   ${titles.at(-1)}`, theme.soft, true]]);

  head(`Its energy${unit ? ` in ${unit}` : ""}`);
  if (told.terms) {
    say([["E = E_n + λV_nn + λ² Σ_k |V_kn|²/(E_n − E_k) + …", theme.soft]]);
    say(energyLine(f, theme, hues, ""));
  } else {
    const { size: m, values } = told.matrix;
    const mid = at + (m * tall) / 2 + 0.3 * size;
    const from = x + formula(c, "h = h_0 + λh_1 + … = ", x, mid, { size, colour: theme.ink, align: "left" });
    matrix(c, theme, values, m, from, at + 2, min(66, (x + w - from - 10) / m), tall, () => hues.at(-1), 3);
    at += m * tall + 6;
    say([["its eigenvalue ", theme.soft, true], [fixed(f.now.at(-1)), hues.at(-1)], ["   exact: ", theme.soft, true], [fixed(f.energy), theme.strong]]);
  }
  return at;
}
const matrixSystem = ({ system }) => system === "two" || system === "matrix";
