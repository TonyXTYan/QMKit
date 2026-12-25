// The Standard Model as a list: its particles, the few numbers it needs, and every vertex that its Lagrangian has. No amplitude is worked out here, that is feynman.js.
// ħ = c = 1, energies in GeV. Measured values are those of the Particle Data Group, 2026.
//
// A line is named by the particle that runs along it into a vertex: "e" for an electron, "e~" for a positron, "W+", "A" for a photon. An electron that leaves a vertex
// counts as a positron that enters, so everything that a vertex must keep adds up to 0 over its lines, and two ends join if one is the other's antiparticle.

const { PI, log, sqrt } = Math;

// --- what is measured -----------------------------------------------------------------------------------------------------------
export const ALPHA = 1 / 137.035999177;
export const GF = 1.1663788e-5; // GeV⁻²
export const ALPHA_S = 0.118; // at the mass of the Z
export const MZ = 91.1879;
export const MW = 80.3625;
export const MH = 125.13;
export const PB = 0.3893793721e9; // GeV⁻² in picobarns
/** The weak angle as the Z's couplings to leptons have it, with the loops that matter most in it. */
export const S2_EFF = 0.23154;

// --- particles ------------------------------------------------------------------------------------------------------------------
const quark = (id, gen, mass, up) => ({ id, name: id, gen, mass, kind: "quark", Q: up ? 2 / 3 : -1 / 3, T3: up ? 1 / 2 : -1 / 2, YL: 1 / 3, YR: up ? 4 / 3 : -2 / 3, B: 1 / 3, L: 0, spin: 1 / 2, colours: 3 });
const lepton = (id, name, gen, mass) => ({ id, name, gen, mass, kind: "lepton", Q: -1, T3: -1 / 2, YL: -1, YR: -2, B: 0, L: 1, spin: 1 / 2, colours: 1 });
const neutrino = (id, name, gen) => ({ id, name, gen, mass: 0, kind: "neutrino", Q: 0, T3: 1 / 2, YL: -1, YR: null, B: 0, L: 1, spin: 1 / 2, colours: 1 });
const boson = (id, name, kind, mass, more = {}) => ({ id, name, gen: 0, mass, kind, Q: 0, T3: 0, B: 0, L: 0, spin: 1, colours: 1, ...more });

/** The seventeen, column by column as they are usually drawn. Light quarks have their MS-bar mass at 2 GeV, c and b theirs at their own mass, and t what is measured directly. */
export const PARTICLES = Object.freeze([
  quark("u", 1, 0.00216, true), quark("d", 1, 0.0047, false), neutrino("ve", "νₑ", 1), lepton("e", "e", 1, 0.00051099895),
  quark("c", 2, 1.2729, true), quark("s", 2, 0.0929, false), neutrino("vm", "νμ", 2), lepton("m", "μ", 2, 0.1056583755),
  { ...quark("t", 3, 172.6, true), width: 1.42 }, quark("b", 3, 4.186, false), neutrino("vt", "ντ", 3), lepton("l", "τ", 3, 1.77693),
  boson("g", "g", "gluon", 0, { colours: 8 }), boson("A", "γ", "photon", 0), boson("Z", "Z", "Z", MZ, { width: 2.4955 }),
  boson("W", "W", "W", MW, { width: 2.085, Q: 1, T3: 1 }), boson("H", "H", "higgs", MH, { width: 0.0041, spin: 0, T3: -1 / 2 }),
].map(Object.freeze));
const BY = Object.fromEntries(PARTICLES.map((p) => [p.id, p]));
export const particle = (id) => BY[id];
export const FERMIONS = PARTICLES.filter((p) => p.spin === 1 / 2).map((p) => p.id);

const OWN = new Set(["A", "Z", "g", "H"]); // their own antiparticles
/** The antiparticle of a line's name. */
export const anti = (code) => (OWN.has(code) ? code : code === "W+" ? "W-" : code === "W-" ? "W+" : code.endsWith("~") ? code.slice(0, -1) : `${code}~`);
const signOf = (code) => (code.endsWith("~") || code === "W-" ? -1 : 1);
/** Which of the seventeen a line is. */
export const kindOf = (code) => BY[code === "W+" || code === "W-" ? "W" : code.endsWith("~") ? code.slice(0, -1) : code];
/** What a line carries, by name, and what kind of colour: 3, −3 for an anticolour, 8 or 1. */
export function charges(code) {
  const p = kindOf(code);
  const s = signOf(code);
  return { Q: s * p.Q, B: s * p.B, L: s * p.L, gen: p.kind === "quark" ? 0 : s * p.L * p.gen, colour: p.colours === 3 ? 3 * s : p.colours };
}
const PLAIN = { "W+": "W⁺", "W-": "W⁻", e: "e⁻", "e~": "e⁺", m: "μ⁻", "m~": "μ⁺", l: "τ⁻", "l~": "τ⁺" };
/** A line's name as people write it. */
export const nameOf = (code) => PLAIN[code] ?? (code.endsWith("~") ? kindOf(code).name.replace(/^./u, (ch) => `${ch}̄`) : kindOf(code).name);
export const reaction = (ins, outs) => `${ins.map(nameOf).join(" ")} → ${outs.map(nameOf).join(" ")}`;

// --- how quarks mix -------------------------------------------------------------------------------------------------------------
/**
 * The CKM matrix as [re, im], from its three angles and its one phase in the usual form (Particle Data Group, 2026). Its rows and its columns stand at right angles to each
 * other, and only so do diagrams with different quarks in the middle cancel where they have to.
 */
const SINES = [0.22501, 0.04183, 0.003732];
const PHASE = 1.147;
export const CKM = Object.freeze((() => {
  const [s12, s23, s13] = SINES;
  const [c12, c23, c13] = SINES.map((v) => Math.sqrt(1 - v * v));
  const [re, im] = [Math.cos(PHASE), Math.sin(PHASE)];
  return {
    ud: [c12 * c13, 0], us: [s12 * c13, 0], ub: [s13 * re, -s13 * im],
    cd: [-s12 * c23 - c12 * s23 * s13 * re, -c12 * s23 * s13 * im], cs: [c12 * c23 - s12 * s23 * s13 * re, -s12 * s23 * s13 * im], cb: [s23 * c13, 0],
    td: [s12 * s23 - c12 * c23 * s13 * re, -c12 * c23 * s13 * im], ts: [-c12 * s23 - s12 * c23 * s13 * re, -s12 * c23 * s13 * im], tb: [c23 * c13, 0],
  };
})());
/** What a W asks for turning `down` into `up`, as [re, im]. The other way round it is the conjugate. */
export const mixing = (up, down) => (kindOf(up).kind === "quark" ? CKM[`${up}${down}`] : [1, 0]);

// --- the vertices ---------------------------------------------------------------------------------------------------------------
const pair = (list) => (boson) => list.map((f) => [f, `${f}~`, boson]);
const charged = FERMIONS.filter((f) => BY[f].Q !== 0);
const quarks = FERMIONS.filter((f) => BY[f].kind === "quark");
const heavy = FERMIONS.filter((f) => BY[f].mass > 0);
const ups = ["u", "c", "t"];
const downs = ["d", "s", "b"];
const turns = [["ve", "e"], ["vm", "m"], ["vt", "l"], ...ups.flatMap((u) => downs.map((d) => [u, d]))]; // a W turns one into the other
/**
 * Every vertex of the Standard Model, in unitary gauge, where the parts of the Higgs field that the W and the Z have taken up have no lines of their own.
 *   legs     what each line is: "in" and "out" for a fermion whose arrow enters or leaves, or a boson
 *   lines    all the ways to fill the legs, as particles that enter
 *   rule     the factor it stands for
 *   term     the piece of the Lagrangian that it comes from
 */
export const VERTICES = Object.freeze([
  { id: "ffA", name: "f f γ", sector: "qed", legs: ["in", "out", "A"], lines: pair(charged)("A"), rule: "−i e Q γ^μ", term: "−e Q ψ̄ γ^μ ψ A_μ", words: "The photon meets whatever has electric charge, and leaves it what it was." },
  { id: "ffg", name: "q q g", sector: "qcd", legs: ["in", "out", "g"], lines: pair(quarks)("g"), rule: "+i g_s γ^μ T^a", term: "g_s q̄ γ^μ T^a q G^a_μ", words: "The gluon meets whatever has colour. It changes the colour of the quark and nothing else." },
  { id: "ffZ", name: "f f Z", sector: "weak", legs: ["in", "out", "Z"], lines: pair(FERMIONS)("Z"), rule: "−i (g/cos θ) γ^μ (T₃ P_L − Q sin²θ)", term: "−(g/cos θ) ψ̄ γ^μ (T₃ P_L − Q sin²θ) ψ Z_μ", words: "The Z meets every fermion, neutrinos too, and never changes which one it is. It feels left- and right-handed ones differently." },
  { id: "ffW", name: "f f′ W", sector: "weak", legs: ["in", "out", "W"], lines: turns.flatMap(([u, d]) => [[u, `${d}~`, "W-"], [d, `${u}~`, "W+"]]), rule: "−i (g/√2) V γ^μ P_L", term: "−(g/√2) V ū γ^μ P_L d W⁺_μ + h.c.", words: "The only vertex that turns one fermion into another: a lepton into its neutrino, an up-type quark into a down-type one. It takes left-handed ones only." },
  { id: "ffH", name: "f f H", sector: "higgs", legs: ["in", "out", "H"], lines: pair(heavy)("H"), rule: "−i m/v", term: "−(m/v) ψ̄ ψ H", words: "The Higgs meets a fermion as strongly as the fermion is heavy, so mostly the top and hardly ever an electron." },
  { id: "WWA", name: "W W γ", sector: "gauge", legs: ["W+", "W-", "A"], lines: [["W+", "W-", "A"]], rule: "+i e Γ^μνρ", term: "i e [(W⁺_μν W⁻^ν − W⁻_μν W⁺^ν) A^μ − W⁺_μ W⁻_ν F^μν]", words: "The W has electric charge, so it meets the photon." },
  { id: "WWZ", name: "W W Z", sector: "gauge", legs: ["W+", "W-", "Z"], lines: [["W+", "W-", "Z"]], rule: "+i g cos θ Γ^μνρ", term: "i g cos θ [(W⁺_μν W⁻^ν − W⁻_μν W⁺^ν) Z^μ − W⁺_μ W⁻_ν Z^μν]", words: "The bosons of the weak force carry weak charge themselves, so they meet each other." },
  { id: "ggg", name: "g g g", sector: "qcd", legs: ["g", "g", "g"], lines: [["g", "g", "g"]], rule: "g_s f^abc Γ^μνρ", term: "−g_s f^abc (∂_μ G^a_ν) G^bμ G^cν", words: "Gluons have colour, so they meet each other. That is why the strong force grows with distance." },
  { id: "WWH", name: "W W H", sector: "higgs", legs: ["W+", "W-", "H"], lines: [["W+", "W-", "H"]], rule: "2i (m_W²/v) g^μν", term: "(2m_W²/v) W⁺_μ W⁻^μ H", words: "The W has its mass from the Higgs field, and this is the other side of that." },
  { id: "ZZH", name: "Z Z H", sector: "higgs", legs: ["Z", "Z", "H"], lines: [["Z", "Z", "H"]], rule: "2i (m_Z²/v) g^μν", term: "(m_Z²/v) Z_μ Z^μ H", words: "As for the W. The photon and the gluon have no mass, so the Higgs meets neither, except by way of a loop." },
  { id: "HHH", name: "H H H", sector: "higgs", legs: ["H", "H", "H"], lines: [["H", "H", "H"]], rule: "−3i m_H²/v", term: "−(m_H²/2v) H³", words: "The Higgs meets itself. How strongly has not been measured yet: this is what the shape of its potential says." },
  { id: "gggg", name: "g g g g", sector: "qcd", legs: ["g", "g", "g", "g"], lines: [["g", "g", "g", "g"]], rule: "−i g_s² [f^abe f^cde (g^μρ g^νσ − g^μσ g^νρ) + …]", term: "−¼ g_s² f^abe f^cde G^a_μ G^b_ν G^cμ G^dν", words: "Four gluons at one point. Without it the three-gluon vertex alone would not respect the symmetry they both come from." },
  { id: "WWWW", name: "W W W W", sector: "gauge", legs: ["W+", "W+", "W-", "W-"], lines: [["W+", "W+", "W-", "W-"]], rule: "i g² (2 g^μν g^ρσ − g^μρ g^νσ − g^μσ g^νρ)", term: "½ g² [(W⁺·W⁺)(W⁻·W⁻) − (W⁺·W⁻)²]", words: "Two W⁺ and two W⁻ at one point." },
  { id: "WWZZ", name: "W W Z Z", sector: "gauge", legs: ["W+", "W-", "Z", "Z"], lines: [["W+", "W-", "Z", "Z"]], rule: "−i g² cos²θ (2 g^μν g^ρσ − g^μρ g^νσ − g^μσ g^νρ)", term: "−g² cos²θ [(W⁺·W⁻)(Z·Z) − (W⁺·Z)(W⁻·Z)]", words: "Its strength is the square of that of W W Z. Were it anything else, W bosons would scatter ever more strongly with energy." },
  { id: "WWAA", name: "W W γ γ", sector: "gauge", legs: ["W+", "W-", "A", "A"], lines: [["W+", "W-", "A", "A"]], rule: "−i e² (2 g^μν g^ρσ − g^μρ g^νσ − g^μσ g^νρ)", term: "−e² [(W⁺·W⁻)(A·A) − (W⁺·A)(W⁻·A)]", words: "Two photons on a W at one point." },
  { id: "WWAZ", name: "W W γ Z", sector: "gauge", legs: ["W+", "W-", "A", "Z"], lines: [["W+", "W-", "A", "Z"]], rule: "−i e g cos θ (2 g^μν g^ρσ − g^μρ g^νσ − g^μσ g^νρ)", term: "−e g cos θ [2 (W⁺·W⁻)(A·Z) − (W⁺·A)(W⁻·Z) − (W⁺·Z)(W⁻·A)]", words: "A photon and a Z on a W at one point." },
  { id: "WWHH", name: "W W H H", sector: "higgs", legs: ["W+", "W-", "H", "H"], lines: [["W+", "W-", "H", "H"]], rule: "2i (m_W²/v²) g^μν", term: "(m_W²/v²) W⁺_μ W⁻^μ H²", words: "From the same square of the Higgs field as W W H." },
  { id: "ZZHH", name: "Z Z H H", sector: "higgs", legs: ["Z", "Z", "H", "H"], lines: [["Z", "Z", "H", "H"]], rule: "2i (m_Z²/v²) g^μν", term: "(m_Z²/2v²) Z_μ Z^μ H²", words: "From the same square of the Higgs field as Z Z H." },
  { id: "HHHH", name: "H H H H", sector: "higgs", legs: ["H", "H", "H", "H"], lines: [["H", "H", "H", "H"]], rule: "−3i m_H²/v²", term: "−(m_H²/8v²) H⁴", words: "Four Higgs at one point, the last term of the potential." },
].map(Object.freeze));
export const vertexOf = (id) => VERTICES.find((v) => v.id === id);
export const SECTORS = Object.freeze({
  qed: "Electromagnetism", qcd: "The strong force", weak: "The weak force on matter", gauge: "The weak bosons among themselves", higgs: "The Higgs field",
});

/** What enters a vertex, added up. All of it has to be 0; `gen` is the lepton number of each generation, as a sum that only a W inside one generation keeps. */
export function balance(codes) {
  const sum = { Q: 0, B: 0, L: 0, gen: 0 };
  for (const code of codes) {
    const it = charges(code);
    for (const k of Object.keys(sum)) sum[k] += it[k];
  }
  for (const k of Object.keys(sum)) if (Math.abs(sum[k]) < 1e-12) sum[k] = 0;
  return sum;
}
/** Whether these colours can come to none together: as many colours as anticolours, and gluons not alone. */
export function colourless(codes) {
  const all = codes.map((code) => charges(code).colour);
  const [up, down, eight] = [3, -3, 8].map((k) => all.filter((v) => v === k).length);
  return up === down && !(eight === 1 && up === 0);
}

// --- strengths ------------------------------------------------------------------------------------------------------------------
/** The value of the Higgs field in empty space, GeV. */
export const VEV = 1 / sqrt(Math.SQRT2 * GF);
/** The strong coupling at a scale, from its value at the mass of the Z: two loops, with each heavy quark coming in at its mass. */
export function strong(mu) {
  const q = Math.max(mu, 1);
  const [mc, mb, mt] = [BY.c.mass, BY.b.mass, BY.t.mass];
  // dα/d ln μ² = −b α² (1 + c α), which gives 1/α + c ln(cα/(1 + cα)) = b ln μ² + a constant.
  const run = (from, ratio, nf) => {
    const b = (33 - 2 * nf) / (12 * PI);
    const c = (153 - 19 * nf) / (2 * PI * (33 - 2 * nf));
    const f = (a) => 1 / a + c * log((c * a) / (1 + c * a));
    const goal = f(from) + 2 * b * log(ratio);
    let a = from / (1 + 2 * b * from * log(ratio));
    for (let i = 0; i < 20; i++) a += ((f(a) - goal) * a * a) * (1 + c * a); // Newton: f′ = −1/(a²(1 + c a))
    return a;
  };
  if (q > mt) return run(run(ALPHA_S, mt / MZ, 5), q / mt, 6);
  if (q >= mb) return run(ALPHA_S, q / MZ, 5);
  const atB = run(ALPHA_S, mb / MZ, 5);
  return q >= mc ? run(atB, q / mb, 4) : run(run(atB, mc / mb, 4), q / mc, 3);
}

/**
 * The strengths of all vertices, from three measured numbers each time.
 *   "weak"   from G_F and the masses of W and Z, with sin²θ = 1 − m_W²/m_Z². All vertices then fit together exactly, as sums with W bosons need
 *   "pole"   the same G_F and m_Z, but the angle that the Z's couplings are measured to have, and an electric charge that runs. For fermions only
 *   "slow"   the electric charge of slow things, for light and electrons
 */
export function strengths(scheme, mu = MZ) {
  const s2 = scheme === "pole" ? S2_EFF : 1 - (MW / MZ) ** 2;
  const g = (2 * MW) / VEV;
  const e = scheme === "weak" ? g * sqrt(s2) : sqrt(4 * PI * ALPHA);
  return { scheme, s2, g, e, gz: (2 * MZ) / VEV, cos: MW / MZ, gs: sqrt(4 * PI * strong(mu)), v: VEV };
}
/** How strong one vertex is, as a number: what stands in front of its γ matrix or metric. In GeV for those of the Higgs with two bosons or three Higgs. */
export function strengthOf(id, codes = vertexOf(id).lines[0], k = strengths("weak")) {
  const f = kindOf(codes[0]);
  switch (id) {
    case "ffA": return k.e * Math.abs(f.Q);
    case "ffg": case "ggg": return k.gs;
    case "ffZ": return k.gz * Math.max(Math.abs(f.T3 - f.Q * k.s2), Math.abs(f.Q * k.s2));
    case "ffW": return (k.g / Math.SQRT2) * Math.hypot(...(f.T3 > 0 ? mixing(codes[0], anti(codes[1])) : mixing(anti(codes[1]), codes[0])));
    case "ffH": return f.mass / k.v;
    case "WWA": return k.e;
    case "WWZ": return k.g * k.cos;
    case "WWH": return (2 * MW ** 2) / k.v;
    case "ZZH": return (2 * MZ ** 2) / k.v;
    case "HHH": return (3 * MH ** 2) / k.v;
    case "gggg": return k.gs ** 2;
    case "WWWW": return k.g ** 2;
    case "WWZZ": return (k.g * k.cos) ** 2;
    case "WWAA": return k.e ** 2;
    case "WWAZ": return k.e * k.g * k.cos;
    case "WWHH": return (2 * MW ** 2) / k.v ** 2;
    case "ZZHH": return (2 * MZ ** 2) / k.v ** 2;
    default: return (3 * MH ** 2) / k.v ** 2;
  }
}
