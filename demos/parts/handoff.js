// A reaction as input for programs that others use to work out Feynman diagrams, with the lab's masses and strengths, and the number that the lab has for just that. Nothing here
// draws. docs/standard-model.md says how far they agree.

import { ALPHA, CKM, GF, MW, MZ, PARTICLES, kindOf, particle, strengths } from "./standard-model.js";
import { CUT, crossSection, endless, fitting, peaked, placed, reactionOf, squared, threshold, total, width } from "./feynman.js";

const { PI, atanh, max, sqrt } = Math;
const short = (v, n = 10) => String(+v.toPrecision(n));
const PLAIN = { m: "mu", l: "tau" };
const plain = (id) => PLAIN[id] ?? id; // μ and τ in letters that any program can read

/** What each program is called, the file it takes, and how to start it. */
export const PROGRAMS = Object.freeze({
  madgraph: { name: "MadGraph5_aMC@NLO", kind: "mg5", page: "https://launchpad.net/mg5amcnlo", run: "Run it with  bin/mg5_aMC  and the name of the file." },
  feyncalc: { name: "FeynCalc with FeynArts", kind: "wl", page: "https://feyncalc.github.io", run: "Open it in Mathematica, with FeynCalc and FeynArts installed." },
});

/**
 * The strengths for a comparison. These programs have one set for all vertices, so that they fit together, where the lab takes the measured angle for fermions alone and lets the
 * charge run. Light and electrons by themselves have the slow charge in both.
 */
export function plainly(reaction, E) {
  const k = fitting(reaction, E, null);
  return k.scheme === "pole" ? { ...strengths("weak", max(E, 1)), gs: k.gs, run: null, widths: k.widths } : k;
}
/** What the lab has for it with those strengths: { mean } = |ℳ|² at an angle, or null, { sigma, cut } for two into two, or { width } for a decay into two or three. */
export function expected(ins, outs, { E = null, angle = PI / 3 } = {}) {
  const reaction = reactionOf(ins, outs);
  const energy = ins.length === 1 ? kindOf(ins[0]).mass : E;
  const k = plainly(reaction, energy);
  const momenta = placed(reaction, energy, angle);
  const cut = ins.length === 2 && outs.length === 2 && peaked(reaction, E) ? CUT : 1;
  return {
    k, energy, momenta, cut,
    mean: momenta ? total(squared(reaction, momenta, k)) : null,
    sigma: ins.length === 2 && outs.length === 2 && momenta ? total(crossSection(reaction, E, k, { cut, points: 24 })) : null,
    width: ins.length === 1 && outs.length < 4 && momenta && !endless(reaction) ? total(width(reaction, k)) : null,
  };
}
/** Whether a reaction is one that can be handed on: it can happen, and has diagrams without loops. */
export function fits(ins, outs, E) {
  if (!ins?.length || !outs?.length || ins.length > 2) return false;
  const reaction = reactionOf(ins, outs);
  return reaction.diagrams.length > 0 && outs.length > 1 && (ins.length === 1 ? kindOf(ins[0]).mass > outs.reduce((s, c) => s + kindOf(c).mass, 0) : E > threshold(reaction));
}

// --- MadGraph -------------------------------------------------------------------------------------------------------------------
const MG = { A: "a", H: "h", "W+": "w+", "W-": "w-", Z: "z", g: "g", e: "e-", "e~": "e+", m: "mu-", "m~": "mu+", l: "ta-", "l~": "ta+" };
export const madName = (code) => MG[code] ?? code;
const PDG = { d: 1, u: 2, s: 3, c: 4, b: 5, t: 6, e: 11, ve: 12, m: 13, vm: 14, l: 15, vt: 16, g: 21, A: 22, Z: 23, W: 24, H: 25 };
const [S12, S23, UB] = [Math.hypot(...CKM.us), Math.hypot(...CKM.cb), CKM.ub];
/** What MadGraph's own file of numbers has to be set to: [[block, number, value, words], …]. Its W mass follows from the charge, so the charge is what gives the lab's W mass. */
export function madCard(k, alphaS) {
  const slow = k.scheme === "slow";
  const alpha = slow ? ALPHA : (Math.SQRT2 * GF * MW * MW * (1 - (MW / MZ) ** 2)) / PI;
  const A = S23 / S12 ** 2;
  const bar = [UB[0] / (A * S12 ** 3), -UB[1] / (A * S12 ** 3)];
  const weighed = PARTICLES.filter((p) => p.mass && !["W", "u", "d", "s"].includes(p.id)); // MadGraph's three light quarks weigh nothing
  return [
    ["sminputs", 1, 1 / alpha, slow ? "1/α of slow charges, as only light and electrons take part" : "1/α that gives the W its mass"],
    ["sminputs", 2, GF, "G_F"], ["sminputs", 3, alphaS, "αs at this energy"],
    ...weighed.map((p) => ["mass", PDG[p.id], p.mass, `mass of ${plain(p.id)}`]),
    ...weighed.filter((p) => p.spin === 1 / 2).map((p) => ["yukawa", PDG[p.id], p.mass, `what the Higgs goes by for ${plain(p.id)}`]),
    ...["t", "Z", "W", "H"].map((id) => ["decay", PDG[id], k.widths ? particle(id).width : 0, `width of ${id}`]),
    ["wolfenstein", 1, S12, "λ"], ["wolfenstein", 2, A, "A"], ["wolfenstein", 3, bar[0], "ρ"], ["wolfenstein", 4, bar[1], "η"],
  ];
}
export const madProcess = (ins, outs) => `${ins.map(madName).join(" ")} > ${outs.map(madName).join(" ")} QCD<=99 QED<=99`;
const list = (rows, gap = 40) => rows.map(([line, words]) => `${line.padEnd(gap)} ${words}`);
const written = (ins, outs) => `${ins.map(madName).join(" ")} > ${outs.map(madName).join(" ")}`;
const fileOf = (ins, outs) => `qmkit_${[...ins, "to", ...outs].map((c) => plain(c.replace("~", "")) + (c.endsWith("~") ? "bar" : "")).join("_").replaceAll("+", "plus").replaceAll("-", "minus")}`;
/** What the lab has, in a line that can stand in a file. */
function said(it, ins, outs) {
  if (it.width !== null) return `Γ = ${short(it.width, 5)} GeV`;
  if (it.sigma !== null) return `σ = ${short(it.sigma, 5)} pb${it.cut < 1 ? `, for |cos θ| below ${it.cut}` : ""}`;
  return outs.length > 1 && ins.length ? "no rate here, only |ℳ|²" : "";
}
function madgraph(ins, outs, { E, k, ...it }) {
  const alphaS = (k.gs * k.gs) / (4 * PI);
  const card = madCard(k, alphaS);
  const beams = ins.length === 2 ? it.momenta.slice(0, 2).map((p) => p[0]) : null;
  const rapid = it.cut < 1 ? atanh(it.cut) : 0;
  // MadGraph names what weighs nothing by kind, and the rest by number.
  const seen = [...new Set(outs.map((c) => kindOf(c)))];
  const jets = seen.some((p) => p.kind === "gluon" || ["u", "d", "s"].includes(p.id));
  const others = seen.filter((p) => p.mass && !["u", "d", "s"].includes(p.id));
  return [
    `# ${written(ins, outs)}${E ? ` at ${short(E)} GeV` : ""}, from the Standard Model lab of QMKit.`,
    `# The lab, with these numbers: ${said(it, ins, outs)}`,
    ...(k.scheme === "slow" ? [] : ["# Its own page has the measured angle of the weak force for fermions alone, and so a rate that is some percent off this one."]),
    "import model sm-full", `generate ${madProcess(ins, outs)}`, `output ${fileOf(ins, outs)}`, "launch",
    ...(beams ? list([
      ["set lpp1 0", "# no protons around what comes in"], ["set lpp2 0", ""], ["set pdlabel none", "# and so no αs of theirs"], [`set ebeam1 ${short(beams[0], 12)}`, ""], [`set ebeam2 ${short(beams[1], 12)}`, ""], ["set no_parton_cut", "# nothing is left out"],
      ...(rapid ? [
        ...(jets ? [`set etaj ${short(rapid, 8)}`] : []), ...(outs.includes("A") ? [`set etaa ${short(rapid, 8)}`] : []),
        ...(others.length ? [`set eta_max_pdg {${others.map((p) => `${PDG[p.id]}: ${short(rapid, 8)}`).join(", ")}}`] : []),
      ].map((line) => [line, `# but what has |cos θ| above ${it.cut}`]) : []),
      ["set fixed_ren_scale True", "# αs stays as it is below"], [`set scale ${MZ}`, ""],
    ]) : []),
    ...list(card.map(([block, n, v, words]) => [`set param_card ${block} ${n} ${short(v)}`, `# ${words}`])),
  ].map((line) => line.trimEnd()).join("\n") + "\n";
}

// --- FeynCalc -------------------------------------------------------------------------------------------------------------------
const KIND = { neutrino: 1, lepton: 2 };
/** A line as FeynArts has it. Its W without a sign is the W⁻. */
export function artName(code) {
  const it = kindOf(code);
  if (it.kind === "W") return code === "W-" ? "V[3]" : "-V[3]";
  const named = { photon: "V[1]", Z: "V[2]", gluon: "V[5]", higgs: "S[1]" }[it.kind] ?? `F[${KIND[it.kind] ?? (it.T3 > 0 ? 3 : 4)}, {${it.gen}}]`;
  return `${code.endsWith("~") ? "-" : ""}${named}`;
}
const massIn = (id) => (particle(id).mass ? `SMP["m_${plain(id)}"]` : "0");
const wl = (v, n = 17) => String(+v.toPrecision(n)).replace("e", "*^").replace("+", "");
const pairOf = ([re, im]) => `${wl(re)}${im ? ` ${im < 0 ? "-" : "+"} ${wl(Math.abs(im))} I` : ""}`;
function feyncalc(ins, outs, { E, angle, k, ...it }) {
  const codes = [...ins, ...outs];
  const names = [...ins.map((_, i) => `p${i + 1}`), ...outs.map((_, i) => `k${i + 1}`)];
  const [first, second] = [names.slice(0, ins.length), names.slice(ins.length)];
  const reaction = reactionOf(ins, outs);
  const { momenta } = it;
  const dot = (p, q) => p[0] * q[0] - p[1] * q[1] - p[2] * q[2] - p[3] * q[3];
  const light = names.filter((_, i) => ["photon", "gluon"].includes(kindOf(codes[i]).kind));
  const heavy = names.filter((_, i) => ["W", "Z"].includes(kindOf(codes[i]).kind));
  // One light boson can have −g for its sum over polarisations. Of two, each has the other's momentum for a gauge without ghosts.
  const sums = [...heavy.map((n) => `DoPolarizationSums[#, ${n}]&`), ...light.map((n, i) => `DoPolarizationSums[#, ${n}, ${light.length > 1 ? light[i ? 0 : 1] : 0}]&`)];
  const share = ins.reduce((s, c) => s * (kindOf(c).kind === "neutrino" ? 1 : ["photon", "gluon"].includes(kindOf(c).kind) ? 2 : kindOf(c).kind === "higgs" ? 1 : kindOf(c).spin === 1 ? 3 : 2) * kindOf(c).colours, 1);
  const inner = [...new Set(reaction.diagrams.flatMap((d) => d.inner.map((c) => kindOf(c).id)))];
  const real = k.widths ? inner.filter((id) => particle(id).width) : [];
  const weights = [...new Set([...codes.map((c) => kindOf(c).id), ...inner, "W"])].filter((id) => particle(id).mass);
  const turns = Object.entries(CKM).filter(([name]) => [...name].every((q) => codes.concat(inner).some((c) => kindOf(c).id === q)));
  const products = names.flatMap((a, i) => names.slice(i + 1).map((b, j) => [`SP[${a}, ${b}]`, dot(momenta[i], momenta[i + 1 + j])]));
  return `(* ${written(ins, outs)}${E ? ` at ${short(E)} GeV` : ""}, from the Standard Model lab of QMKit. It needs FeynCalc and FeynArts. *)
$LoadAddOns = {"FeynArts"};
<< FeynCalc\`
$FAVerbose = 0;
$CKM = True;

(* All diagrams without loops. FeynArts draws the parts of the Higgs field that W and Z have taken up as lines of their own. *)
diagrams = InsertFields[CreateTopologies[0, ${ins.length} -> ${outs.length}],
  {${ins.map(artName).join(", ")}} -> {${outs.map(artName).join(", ")}},
  InsertionLevel -> {Particles}, Model -> "SMQCD"];
Paint[diagrams, Numbering -> Simple, SheetHeader -> None];

amplitudes = FCFAConvert[CreateFeynAmp[diagrams],
  IncomingMomenta -> {${first.join(", ")}}, OutgoingMomenta -> {${second.join(", ")}},
  TransversePolarizationVectors -> {${light.join(", ")}},
  UndoChiralSplittings -> True, ChangeDimension -> 4, List -> True, SMP -> True, Contract -> True, DropSumOver -> True];

(* Every line outside has its mass. *)
FCClearScalarProducts[];
${names.map((n, i) => `SP[${n}, ${n}] = ${massIn(kindOf(codes[i]).id)}^2;`.replace("0^2", "0")).join("\n")}

(* The lab's numbers${ins.length === 2 && outs.length === 2 ? `, at an angle of ${short((180 * angle) / PI, 6)} degrees` : ""}. *)
numbers = {
  SUNN -> 3, SMP["e"] -> ${wl(k.e)}, SMP["g_s"] -> ${wl(k.gs)}, SMP["sin_W"] -> ${wl(sqrt(k.s2))}, SMP["cos_W"] -> ${wl(sqrt(1 - k.s2))},
  ${weights.map((id) => `${massIn(id)} -> ${wl(particle(id).mass)}`).join(", ")}${turns.length ? `,\n  ${turns.map(([name, v]) => `SMP["V_${name}", -I] -> ${pairOf(v)}, SMP["V_${name}", I] -> ${pairOf([v[0], -v[1]])}`).join(",\n  ")}` : ""},
  ${products.map(([n, v]) => `${n} -> ${wl(v)}`).join(",\n  ")}${codes.length === 4 ? ",\n  LC[][__] -> 0 (* four momenta that add up span no volume *)" : ""}};
${real.length ? `
(* A line inside that could be real has a width. In the square it stands as line[m, q^2], and back[m, q^2] is its conjugate. *)
width = <|${real.map((id) => `${massIn(id)} -> ${particle(id).width}`).join(", ")}|>;
inside[PropagatorDenominator[q_, m_:0]] := With[{q2 = ExpandScalarProduct[Pair[q, q]]}, With[{v = FCE[q2] /. numbers},
  If[KeyExistsQ[width, m] && v > 0, line[m, v], 1/(q2 - m^2)]]];
amplitudes = amplitudes /. FeynAmpDenominator[lines__] :> Times @@ inside /@ {lines};
numbers = Join[numbers, {line[m_, v_] :> 1/(v - m^2 + I m width[m]), back[m_, v_] :> 1/(v - m^2 - I m width[m])}];
` : ""}
${codes.length > 4 ? "(* The square of these may take very long, so it is left to you. *)\namplitudes" : `(* |M|^2, added up over all spins and colours that go out, and averaged over those that come in. *)
together = Total[amplitudes] // FeynAmpDenominatorExplicit // SUNSimplify // DiracSimplify;
squared = together ${real.length ? "(ComplexConjugate[together] /. line -> back)" : "ComplexConjugate[together]"} // FermionSpinSum[#, ExtraFactor -> 1/${share}]& //
  SUNSimplify[#, Explicit -> True, SUNNToCACF -> False]& // DiracSimplify${sums.map((x) => ` //\n  ${x}`).join("")};
FCE[squared] //. numbers

(* The lab: ${wl(it.mean)}${codes.length === 4 ? "" : ` GeV^${2 * (4 - codes.length)}`} *)`}
`;
}

/** The input for a program: { text, file }, or null if the reaction can't be handed on. */
export function handoff(program, ins, outs, { E = null, angle = PI / 3 } = {}) {
  if (!Object.hasOwn(PROGRAMS, program) || !fits(ins, outs, E)) return null;
  const it = { ...expected(ins, outs, { E, angle }), E: ins.length === 1 ? null : E, angle };
  return { text: { madgraph, feyncalc }[program](ins, outs, it), file: `${fileOf(ins, outs)}.${PROGRAMS[program].kind}` };
}
