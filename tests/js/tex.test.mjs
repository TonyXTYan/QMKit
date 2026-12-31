// Numbers, units and formulas in the words of the labs: demos/kit/tex.js.

import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import test from "node:test";
import { $, parse } from "./page.mjs";
import { demos, find } from "../../demos/all.js";
import { defaults } from "../../demos/kit/define.js";
import { controls } from "../../demos/kit/controls.js";
import { mount } from "../../demos/kit/mount.js";
import { html, plain, write } from "../../demos/kit/tex.js";
import { Units } from "../../demos/kit/units.js";
import { qm } from "../../demos/kit/qm.js";

/** The words with [brackets] round each number, and with {braces} round each formula. */
const marked = (text) => html(text).replace(/<bdi class="held">(.*?)<\/bdi>/g, "$1").replace(/<sup>(.*?)<\/sup>/g, "^$1").replace(/<bdi class="tex">(.*?)<\/bdi>/g, "[$1]").replace(/<math[^>]*>(.*?)<\/math>/g, (_, it) => `{${it.replace(/<[^>]*>/g, "")}}`);

test("numbers and their units are picked out of the words, and names with a number in them are not", () => {
  for (const [text, want] of [
    ["0.3429 eV", "[0.3429 eV]"],
    ["−3.2%, 45° and 12 µm/s", "[−3.2%], [45°] and [12 µm/s]"],
    ["about 4.14 × 10⁻¹⁵ Wb.", "about [4.14 × 10^−15 Wb]."],
    ["10⁻³ of 65,000 points", "[10^−3] of [65,000] points"],
    ["for helium-4, a 2s state and WebGL 2", "for helium-4, a 2s state and WebGL 2"],
    ["10 as many, 2 A longer, 5 metres", "[10] as many, [2] A longer, [5] metres"],
    ["between 2–5 and 1-3", "between [2]–[5] and [1]-[3]"],
    ["3.00 a₀ or 0.5 E_h", "[3.00] {a0} or [0.5] {Eh}"],
    ["|ψ|² is not |ψ|, and ħ is 1", "{|ψ|2} is not {|ψ|}, and {ℏ} is [1]"],
    ["It costs $5", "It costs $5"],
    ["dρ/dt = −(i/ħ)[H, ρ] and x = 1, 1/α", "dρ/dt = −(i/ħ)[H, ρ] and x = 1, 1/α"],
    ["at 1/3 of the way, (12 nm)", "at [1/3] of the way, ([12 nm])"],
    ["0.25π, a rest of 135 MeV/c² and 1.6·10⁻²⁰ a second", "[0.25π], a rest of [135 MeV/c^2] and [1.6·10^−20] a second"],
    ["5 T, 12.5 W and 160 G", "[5 T], [12.5 W] and [160 G]"], ["2 ħω", "[2] {ℏω}"],
    ["nothing here", "nothing here"],
    ["$50", "$50"], ["$12 eV", "$12 eV"], ["$$x", "$$x"], ["$50 and $E$", "$50 and {E}"], ["$5 to $6", "$5 to $6"], ["for $E$ or $5", "for {E} or $5"],
    ["", ""],
    ["a < b & c", "a &#60; b &#38; c"],
  ]) assert.equal(marked(text), want, text);
});

test("a formula becomes MathML, and a line of text where only letters can stand", () => {
  assert.equal(html("$\\frac{a}{2}$"), "<math><mfrac><mi>a</mi><mn>2</mn></mfrac></math>");
  assert.equal(html("$\\tfrac12$"), '<math><mstyle displaystyle="false" scriptlevel="0"><mfrac><mn>1</mn><mn>2</mn></mfrac></mstyle></math>');
  assert.equal(html("$x_0^2$"), "<math><msubsup><mi>x</mi><mn>0</mn><mn>2</mn></msubsup></math>");
  assert.match(html("so $$a = b,$$ and"), /^so <math display="block">.*<\/math> and$/);
  assert.equal(html("$-a - b$"), '<math><mo form="prefix">−</mo><mi>a</mi><mo>−</mo><mi>b</mi></math>', "the first is a sign, and the second takes away");
  const thin = '<mspace width="0.1667em"></mspace>';
  for (const [tex, want] of [["2\\sin x", 2], ["\\sin\\cos x", 2], ["(a)\\sin x", 2], ["(\\sin x)", 1], ["-\\sin x", 1]]) assert.equal(html(`$${tex}$`).split(thin).length - 1, want, tex);
  for (const [tex, want] of [
    ["i\\,\\partial_t\\psi = -\\tfrac12\\nabla^2\\psi + V\\psi", "i ∂_tψ = −1/2∇²ψ + Vψ"], ["2d^2/\\lambda", "2d²/λ"], ["\\hbar/E_\\mathrm{h}", "ħ/E_h"], ["\\times\\,k_\\mathrm{B}", "× k_B"],
    ["\\sqrt{2(V - E)}", "√(2(V − E))"], ["\\mathbf{A} \\cdot \\hat{x}", "A·x\u0302"], ["\\sin 2x \\le \\langle n \\rangle", "sin 2x ≤ ⟨n⟩"], ["e^{-x}", "e^(−x)"], ["\\sum_{n}^{3} n", "∑_n³n"],
    ["\\{L^{\\dagger}L, \\rho\\}", "{L†L, ρ}"], ["\\mathcal{D}[J]", "𝒟[J]"], ["|\\uparrow z\\rangle", "|↑z⟩"], ["x \\mp \\ddot h", "x ∓ h\u0308"], ["\\psi_n^*", "ψ_n*"], ["1, \\ldots, n", "1, …, n"],
  ]) assert.equal(plain(`$${tex}$`), want);
  for (const wrong of ["\\nosuch", "\\frac{a}", "{a", "a}", "\\left(a", "#", "\\mathrm x", "\\mathcal{A}"]) assert.throws(() => html(`$${wrong}$`), RangeError, wrong);
});

test("a long formula can go on in the next line where LaTeX would break it, and keeps its full stop", () => {
  const long = "d\\rho/dt = -(i/\\hbar)[H, \\rho] + \\sum (L\\rho L^{\\dagger} - \\tfrac12\\{L^{\\dagger}L, \\rho\\})";
  const parts = marked(`It is $${long}$. Next`).split("\u200b");
  assert.deepEqual(parts, ["It is {dρ/dt=}", "{−(i/ℏ)[H,ρ]+}", "{∑(LρL†−12{L†L,ρ})}. Next"]);
  assert.equal(plain(`$${long}$`), "dρ/dt = −(i/ħ)[H, ρ] + ∑(LρL† − 1/2{L†L, ρ})");
  assert.match(html("so $a = b$, and"), /^so <bdi class="held"><math>.*<\/math>,<\/bdi> and$/);
  assert.match(html(`$$${long}$$`), /^<math display="block">(?:(?!<math).)*$/, "on a line of its own it stays whole, and can be scrolled");
  const width = (it) => it.replace(/<m(sup|sub|subsup)>.*?<\/m\1>/g, "xx").replace(/<[^>]*>/g, "").length;
  const widest = demos.flatMap(({ notes, words }) => [words, notes].flat(2)).flatMap((text) => (typeof text === "string" ? [...html(text).matchAll(/<math>.*?<\/math>/g)].map(([it]) => it) : [])).sort((a, b) => width(b) - width(a))[0];
  assert.ok(width(widest) < 34, `${width(widest)}: ${widest.replace(/<[^>]*>/g, "")}`);
});

test("a list that opens has letters alone, so that a screen reader finds them", async () => {
  parse('<body><div id="s"></div><div id="controls"></div></body>');
  const view = mount($("s"), find("tunnelling"), { seed: 1, time: 0, worker: false, system: "usual" });
  controls(view, $("controls"));
  const options = $("controls").querySelector(".pick").querySelectorAll("option");
  assert.deepEqual(options.map((it) => [it.textContent, it.children.length]), ["1 nm, for an electron", "1 µm, for a helium-4 atom", "1 µm, for a rubidium-87 atom"].map((it) => [it, 0]));
  view.destroy();
});

test("the page is changed only where the text is another", () => {
  parse('<body><p id="p"></p></body>');
  const p = $("p");
  write(p, "It is 5.0 nm, or $a_0$.");
  assert.equal(p.textContent, "It is 5.0 nm, or a0.");
  assert.deepEqual([p.querySelector(".tex").textContent, p.querySelectorAll("msub").length], ["5.0 nm", 1]);
  assert.equal(p.children.length, 1, "in one piece, also where p lays out its children in a grid, as a button of a choice does");
  const was = p.querySelector(".tex");
  write(p, "It is 5.0 nm, or $a_0$.");
  assert.equal(p.querySelector(".tex"), was);
  write(p, "none");
  assert.deepEqual([p.textContent, p.children.length], ["none", 0]);
});

test("every lab's words can be set, with all of its settings and units", () => {
  const all = (it) => (typeof it === "string" ? [it] : Array.isArray(it) ? it.flatMap(all) : []);
  for (const demo of demos) {
    const params = defaults(demo);
    const texts = all([demo.words, demo.line, demo.notes]);
    for (const p of Object.values(demo.params)) {
      texts.push(...all([p.note, p.options, typeof p.label === "function" ? p.label(params) : p.label]));
      if (p.kind !== "range") continue;
      for (const { id: scale } of demo.units?.scales ?? [{}]) for (const system of new Units(demo).systems) texts.push(...[p.min, p.value, p.max].map((v) => new Units(demo, { system, scale }).text(p, v, params)));
    }
    for (const text of texts) {
      assert.doesNotThrow(() => html(text), `${demo.name}: ${text}`);
      assert.doesNotMatch(plain(text), /\$|\\/, `${demo.name}: ${text}`);
    }
  }
});

test("formulas in what the labs say are LaTeX, and none is half set", () => {
  const all = (it) => (typeof it === "string" ? [it] : Array.isArray(it) ? it.flatMap(all) : []);
  for (const demo of demos) {
    const params = defaults(demo);
    const texts = all([demo.words, demo.notes, Object.keys(demo.presets ?? {})]);
    for (const p of Object.values(demo.params)) texts.push(...all([p.note, typeof p.label === "function" ? p.label(params) : p.label]));
    for (const text of texts) {
      const rest = html(text).replace(/<math.*?<\/math>|<bdi.*?<\/bdi>/gs, "▪").replace(/[eW][⁻⁺]/g, "particle"); // these stay letters, upright as books have them
      assert.doesNotMatch(rest, /[√∂∇∫∑∝†⟨⟩ħℏ⁻]|[a-zA-Z)][²³]|(?:^|[\s(])[b-z] ?[=<>+−] ?|▪ ?[=+] ?|[=+] ?▪/, `${demo.name}: ${text}`);
    }
  }
});

test("a unit of a setting stays upright where it is one, and is a symbol where it stands for a quantity of the lab", () => {
  const at = (name, param, value) => { const demo = find(name); return html(demo.params[param].text(value, defaults(demo))); };
  for (const [name, param, value, want] of [["hydrogen", "field", 50, "50 T"], ["laser", "pump", 5, "5"], ["collapse", "mass", 5000, "u"]]) assert.doesNotMatch(at(name, param, value), /<math/, `${name}: ${want}`);
  assert.match(at("topological-conveyor", "contrast", 0.25), /<mi>J<\/mi>/, "the hopping, which the lab's energies are counted in");
});

test("the typeface has every sign that the labs' formulas ask for", () => {
  const listed = /map\(ord, "(.*)"\)/.exec(readFileSync(new URL("../../tools/font.py", import.meta.url), "utf8"))[1].replace(/\\u([\da-f]{4})/g, (_, code) => String.fromCharCode(parseInt(code, 16)));
  const has = (ch) => (ch >= " " && ch <= "~") || (ch >= "Α" && ch <= "ω") || (ch.codePointAt(0) >= 0x1d400 && ch.codePointAt(0) < 0x1d468) || listed.includes(ch);
  const all = (it) => (typeof it === "string" ? [it] : Array.isArray(it) ? it.flatMap(all) : []);
  for (const demo of demos) for (const text of all([demo.words, demo.notes, ...Object.values(demo.params).map((p) => [p.note, p.options, typeof p.label === "string" ? p.label : ""])])) {
    for (const [, inside] of html(text).matchAll(/<math[^>]*>(.*?)<\/math>/gs)) for (const ch of inside.replace(/<[^>]*>|&#\d+;/g, "")) assert.ok(has(ch), `${ch} in ${demo.name}: ${text}`);
  }
});

test("LaTeX itself takes every formula of the labs, by the renderer of the documentation where it is installed", async (t) => {
  const at = new URL("../../tools/docs/node_modules/temml/dist/temml.mjs", import.meta.url);
  if (!existsSync(at)) return t.skip("tools/docs has no packages here");
  const { default: temml } = await import(at);
  const said = [];
  const gather = (it) => (typeof it === "string" ? said.push(it) : it && typeof it === "object" && Object.values(it).forEach(gather));
  for (const { words, notes, units } of demos) gather([words, notes, units]);
  const formulas = new Set(said.flatMap((text) => [...text.matchAll(/\$\$?([^$]+)\$\$?/g)].map((m) => m[1])));
  assert.ok(formulas.size > 10);
  for (const tex of formulas) assert.doesNotThrow(() => temml.renderToString(tex, { throwOnError: true, strict: true }), tex);
});

test("the closed form in the notes of the tunnelling lab is what the library works out", () => {
  const [E, V, a] = [4.5, 6, 0.5];
  const kappa = Math.sqrt(2 * (V - E));
  const T = 1 / (1 + (V * Math.sinh(kappa * a)) ** 2 / (4 * E * (V - E)));
  const got = qm.scatter.piecewise({ edges: [0, a], V: [0, V, 0] }).solve(E).T;
  assert.ok(Math.abs(got - T) < 1e-9, `${got} and ${T}`);
  assert.ok(find("tunnelling").notes.some(([, text]) => text.includes("\\sinh^2\\kappa a")));
});
