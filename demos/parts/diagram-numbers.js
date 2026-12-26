// The amplitude of each diagram as a number, for an energy, an angle and spins that somebody picks, and what the diagrams come to together. The amplitudes themselves are
// worked out in feynman.js. Nothing here draws, so a slide or a table can use it too.

import { PB, kindOf, nameOf } from "./standard-model.js";
import { fitting, helicities, momentum, picked, placed, reactionOf, squared, total } from "./feynman.js";
import { running } from "./rates.js";
import { namesIn } from "./collisions.js";

const { PI, abs, hypot, max } = Math;

// --- spins ----------------------------------------------------------------------------------------------------------------------
/** The letters for a spin against the flight, none along it, and with it, and what each is in ħ for a fermion and for a boson. */
export const HANDS = { L: -1, 0: 0, R: 1 };
const letterOf = (h) => (h < 0 ? "L" : h > 0 ? "R" : "0");
export const spinWords = (code, h) => (h === 0 ? "0" : `${h < 0 ? "−" : "+"}${kindOf(code).spin === 1 / 2 ? "½" : "1"}`);
/** What an outer line can be set to: [[letter, words], …]. */
export const handsOf = (code) => helicities(code).map((h) => [letterOf(h), spinWords(code, h)]);
/** "LRLR" as helicities for the outer lines of a reaction, and null for each that the text leaves open or that cannot have what it says. "auto" leaves all open. */
export const spinsOf = (text, codes) => codes.map((code, i) => {
  const h = text === "auto" ? undefined : HANDS[text[i]];
  return helicities(code).includes(h) ? h : null;
});

// --- numbers --------------------------------------------------------------------------------------------------------------------
const kept = new Map();
/** With five gluons outside there are 32,768 choices of colour, too many to go through while somebody waits. */
const tooMany = (codes) => codes.filter((c) => c === "g").length > 4;
/**
 * What the diagrams of a reaction give at an energy in GeV (its own mass for a decay), an angle in radians and `spins` as above, or null if it cannot happen there:
 *   list, sum     ℳ of each diagram and of all, as [re, im], turned together so that the first is real and positive
 *   alone         Σ|ℳᵢ|², what there would be if the diagrams did not know of each other
 *   mean          |ℳ|² with all of them, averaged over the spins and colours that come in and added up over those that go out
 *   area          dσ/dΩ in pb, for two into two. If both that come out are `alike`, it counts either of them, so over the whole sphere it adds up to twice the rate
 *   spins, colours   the choice that `list` is for. `colours` is null where there are none
 *   power         ℳ is in GeV to this power
 */
export function numbersOf(ins, outs, { E = null, angle = PI / 3, spins = "auto" } = {}) {
  const name = `${ins}>${outs} ${ins.length > 1 ? E : ""} ${angle} ${spins}`;
  if (!kept.has(name)) {
    if (kept.size > 300) kept.clear(); // a slider leaves many behind
    kept.set(name, work(ins, outs, E, angle, spins));
  }
  return kept.get(name);
}
function work(ins, outs, E, angle, spins) {
  const codes = [...ins, ...outs];
  if (tooMany(codes)) return null;
  const reaction = reactionOf(ins, outs);
  const energy = ins.length === 1 ? kindOf(ins[0]).mass : E;
  const momenta = reaction.diagrams.length ? placed(reaction, energy, angle) : null;
  if (!momenta) return null;
  const k = fitting(reaction, energy, running);
  const it = picked(reaction, momenta, k, spinsOf(spins, codes));
  const most = max(...it.list.map(([a, b]) => hypot(a, b)));
  if (!Number.isFinite(most)) return null;
  const table = squared(reaction, momenta, k);
  const mean = total(table);
  // What rounding leaves of a 0 is no number to show. A diagram is small only against what it gives for other spins, however large the rest are.
  const clean = ([a, b], than) => [abs(a) < 1e-12 * than ? 0 : a, abs(b) < 1e-12 * than ? 0 : b];
  const list = it.list.map((v, i) => clean(clean(v, hypot(...v)), 0.1 * Math.sqrt(table[i * (it.list.length + 1)])));
  const two = ins.length === 2 && outs.length === 2;
  const masses = codes.map((c) => kindOf(c).mass);
  return {
    list, sum: clean(list.reduce((s, v) => [s[0] + v[0], s[1] + v[1]], [0, 0]), most), alone: list.reduce((s, [a, b]) => s + a * a + b * b, 0), mean,
    area: two ? (mean * PB * momentum(E, masses[2], masses[3])) / (64 * PI * PI * E * E * momentum(E, masses[0], masses[1])) : null,
    alike: two && outs[0] === outs[1], spins: it.helicities, colours: reaction.which, codes, power: 4 - codes.length, names: namesIn(reaction), E: energy, angle,
  };
}

// --- in words -------------------------------------------------------------------------------------------------------------------
const raised = (n) => [...String(n)].map((d) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d] ?? "⁻").join("");
/** A number with four digits, and powers of ten where it is very large or small. The sign is a real minus. */
export function digits(v, n = 4) {
  if (!v) return "0";
  const at = Math.floor(Math.log10(abs(v)));
  const text = at < -3 || at > 5 ? `${+(v / 10 ** at).toPrecision(n)} × 10${raised(at)}` : String(+v.toPrecision(n));
  return text.replace("-", "−");
}
/** a + b i, both with as many digits as the larger one has, so that neither says more than the other. */
export function complex([a, b], n = 4) {
  const size = max(abs(a), abs(b));
  if (!size) return "0";
  const at = Math.floor(Math.log10(size));
  const far = at < -3 || at > 5;
  const by = far ? 10 ** at : 1;
  const places = max(n - 1 - (far ? 0 : at), 0);
  const text = (v) => (abs(v) / by).toFixed(places);
  const none = (v) => !Number(text(v));
  const minus = (v) => (v < 0 ? "−" : "");
  const inside = none(b) ? `${minus(a)}${text(a)}` : none(a) ? `${minus(b)}${text(b)} i` : `${minus(a)}${text(a)} ${b < 0 ? "−" : "+"} ${text(b)} i`;
  return far ? `${none(a) || none(b) ? inside : `(${inside})`} × 10${raised(at)}` : inside;
}
const GEV = (power) => (power ? ` GeV${power === 1 ? "" : raised(power)}` : "");
/** With its unit, but for a plain 0. */
const inUnits = (text, power) => (text === "0" ? text : `${text}${GEV(power)}`);
const down = (n) => [...String(n)].map((d) => "₀₁₂₃₄₅₆₇₈₉"[d]).join("");
/** How a diagram's amplitude is called: ℳ₂ as in the equation beside the board. */
export const called = (i, n) => (n > 1 ? `ℳ${down(i + 1)}` : "ℳ");
export const valueOf = (it, i) => inUnits(complex(it.list[i]), it.power);
const COLOURS = ["red", "green", "blue"];
/** "u red, ū antigreen, gluons 4 and 5", for the one choice of colours that the numbers are for. */
export function coloursIn(it, codes) {
  if (!it.colours) return null;
  const gluons = codes.flatMap((c, i) => (c === "g" ? [it.colours[i] + 1] : []));
  const quarks = codes.flatMap((c, i) => (kindOf(c).colours === 3 ? [`${nameOf(c)} ${c.endsWith("~") ? "anti" : ""}${COLOURS[it.colours[i]]}`] : []));
  return [...quarks, ...(gluons.length ? [`${gluons.length > 1 ? "gluons" : "gluon"} ${gluons.length > 1 ? `${gluons.slice(0, -1).join(", ")} and ${gluons.at(-1)}` : gluons[0]}`] : [])].join(", ");
}
/** How much the diagrams together are more or less than each by itself, in words. */
function shareOf(it) {
  const size = it.sum[0] ** 2 + it.sum[1] ** 2;
  const gain = it.alone ? size / it.alone - 1 : 0;
  if (!it.alone || it.list.length < 2) return null;
  if (!size) return "takes away everything";
  return gain < -0.9995 ? "takes away nearly all" : abs(gain) < 5e-5 ? "next to none" : `${gain > 0 ? "adds" : "takes away"} ${+(100 * abs(gain)).toPrecision(3)}%`;
}
/** The same for a picture: { title, rows }, each row a name, what tells it apart, and a number, with ? for a diagram that is not `on`. */
export function numberLines(it, on, first) {
  const n = it.list.length;
  const hands = it.spins.map((h, i) => spinWords(it.codes[i], h));
  const at = it.E < 0.1 ? `${+(1e3 * it.E).toPrecision(4)} MeV` : `${+it.E.toPrecision(4)} GeV`;
  return {
    title: `${first > 1 ? `At ${at} and` : "At"} ${Math.round((180 * it.angle) / PI)}°, spins ${hands.slice(0, first).join(" ")} → ${hands.slice(first).join(" ")}`,
    rows: [
      ...it.list.map((_, i) => [called(i, n), on[i] ? it.names[i] : "", on[i] ? valueOf(it, i) : "?", on[i]]),
      ...(n > 1 ? [["Sum", "", inUnits(complex(it.sum), it.power), true, true], ["Interference", "", shareOf(it) ?? "none", true]] : []),
    ],
  };
}
/** Rows for a table: the diagrams that are `on`, all together, and what their phases do. `amount` writes picobarns. */
export function numberRows(it, codes, { on = it.list.map(() => true), here = null, amount }) {
  const n = it.list.length;
  const size = it.sum[0] ** 2 + it.sum[1] ** 2;
  const each = it.list.map((_, i) => [`${called(i, n)}, ${it.names[i]}${here === i ? ", on the board" : ""}`, on[i] ? valueOf(it, i) : null]);
  return [
    ...each,
    [n === 2 ? "Both added" : `All ${n} added`, n > 1 ? inUnits(complex(it.sum), it.power) : null],
    ["|ℳ|² for these spins", inUnits(digits(size), 2 * it.power)],
    ["Interference, in this gauge", shareOf(it)],
    ["|ℳ|² over all spins", inUnits(digits(it.mean), 2 * it.power)],
    [it.alike ? "dσ/dΩ for either of the two" : "dσ/dΩ at this angle", it.area === null ? null : amount(it.area)],
    ["Colours", coloursIn(it, codes)],
  ];
}
