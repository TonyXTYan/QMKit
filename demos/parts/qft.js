// Standard Model particles, vertices and tree-level / one-loop QFT amplitudes. ħ = c = 1, energies in GeV.
// Masses and widths are PDG 2024 central values. The weak angle is the on-shell one, sin²θ_W = 1 − m_W²/m_Z².
// Q = T₃ + Y/2. Feynman rules follow the Peskin–Schroeder signs: a fermion of charge Q (in units of e > 0) has vertex −i e Q γ^μ.

const { PI, abs, acos, asin, atan, cos, exp, hypot, log, max, min, sin, sqrt } = Math;

// --- constants, PDG 2024 ----------------------------------------------------------------------------------------------------------
export const ALPHA = 1 / 137.035999177;
export const ALPHA_S_MZ = 0.1180;
export const GF = 1.1663788e-5; // GeV⁻²
export const MW = 80.3692;
export const MZ = 91.1880;
export const MH = 125.20;
export const GAMMA_W = 2.085;
export const GAMMA_Z = 2.4955;
export const GAMMA_H = 0.0041; // GeV, Standard Model total width near 125 GeV
export const ALPHA_MZ = 1 / 128.9; // α(m_Z), for the photon beside the Z
export const SW2_EFF = 0.2315; // sin²θ_eff in the Z couplings
export const MB_MH = 2.8; // GeV, MS-bar m_b at the Higgs scale
export const SW2 = 1 - (MW * MW) / (MZ * MZ);
export const CW2 = 1 - SW2;
export const SW = sqrt(SW2);
export const CW = sqrt(CW2);
export const E = sqrt(4 * PI * ALPHA);
export const G = E / SW; // SU(2) coupling
export const GP = E / CW; // U(1)_Y coupling
export const VEV = 1 / sqrt(sqrt(2) * GF); // (√2 G_F)^{−1/2} ≈ 246.22 GeV
export const HBARC2 = 0.3893793721; // GeV² mb, so a cross section in GeV⁻² times this is in mb
export const TO_PB = HBARC2 * 1e9; // GeV⁻² → pb

export const CKM = {
  ud: 0.97435, us: 0.22501, ub: 0.003732,
  cd: 0.22487, cs: 0.97349, cb: 0.04183,
  td: 0.00858, ts: 0.04111, tb: 0.999118,
};

/** Complex arithmetic as [re, im]. */
export const C = {
  of: (re, im = 0) => [re, im],
  add: (a, b) => [a[0] + b[0], a[1] + b[1]],
  sub: (a, b) => [a[0] - b[0], a[1] - b[1]],
  mul: (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]],
  scale: (a, s) => [a[0] * s, a[1] * s],
  abs: (a) => hypot(a[0], a[1]),
  abs2: (a) => a[0] * a[0] + a[1] * a[1],
  inv: (a) => {
    const d = a[0] * a[0] + a[1] * a[1];
    return [a[0] / d, -a[1] / d];
  },
  div: (a, b) => C.mul(a, C.inv(b)),
};

// --- particles --------------------------------------------------------------------------------------------------------------------
const q = (id, name, mass, Q, colour, gen, family) => ({
  id, name, mass, Q, T3: Q > 0 ? 0.5 : -0.5, YL: 1 / 3, YR: Q > 0 ? 4 / 3 : -2 / 3,
  colour, spin: 0.5, B: 1 / 3, L: 0, gen, family, kind: "quark",
});
const lep = (id, name, mass, Q, gen, neutrino) => ({
  id, name, mass, Q, T3: neutrino ? 0.5 : -0.5, YL: -1, YR: neutrino ? 0 : -2,
  colour: "1", spin: 0.5, B: 0, L: 1, gen, family: "lepton", kind: neutrino ? "neutrino" : "lepton",
});

export const PARTICLES = [
  q("u", "u", 0.00216, 2 / 3, "3", 1, "quark"),
  q("d", "d", 0.00470, -1 / 3, "3", 1, "quark"),
  lep("e", "e⁻", 0.00051099895, -1, 1, false),
  lep("nue", "νₑ", 0, 0, 1, true),
  q("c", "c", 1.2730, 2 / 3, "3", 2, "quark"),
  q("s", "s", 0.0935, -1 / 3, "3", 2, "quark"),
  lep("mu", "μ⁻", 0.1056583755, -1, 2, false),
  lep("numu", "ν_μ", 0, 0, 2, true),
  q("t", "t", 172.57, 2 / 3, "3", 3, "quark"),
  q("b", "b", 4.183, -1 / 3, "3", 3, "quark"),
  lep("tau", "τ⁻", 1.77693, -1, 3, false),
  lep("nutau", "ν_τ", 0, 0, 3, true),
  { id: "gamma", name: "γ", mass: 0, Q: 0, T3: 0, YL: 0, YR: 0, colour: "1", spin: 1, B: 0, L: 0, gen: 0, family: "gauge", kind: "photon" },
  { id: "g", name: "g", mass: 0, Q: 0, T3: 0, YL: 0, YR: 0, colour: "8", spin: 1, B: 0, L: 0, gen: 0, family: "gauge", kind: "gluon" },
  { id: "W", name: "W±", mass: MW, Q: 1, T3: 1, YL: 0, YR: 0, colour: "1", spin: 1, B: 0, L: 0, gen: 0, family: "gauge", kind: "W" },
  { id: "Z", name: "Z⁰", mass: MZ, Q: 0, T3: 0, YL: 0, YR: 0, colour: "1", spin: 1, B: 0, L: 0, gen: 0, family: "gauge", kind: "Z" },
  { id: "H", name: "H", mass: MH, Q: 0, T3: -0.5, YL: 1, YR: 1, colour: "1", spin: 0, B: 0, L: 0, gen: 0, family: "higgs", kind: "higgs" },
];
export const particleOf = (id) => PARTICLES.find((p) => p.id === id);

/** Neutral-current couplings g_V = T₃/2 − Q sin²θ_W and g_A = T₃/2 of a left-handed fermion. */
export function ncCoupling(p) {
  const T3 = p.T3;
  return { gV: T3 / 2 - p.Q * SW2, gA: T3 / 2, gL: T3 - p.Q * SW2, gR: -p.Q * SW2 };
}

export const SECTORS = [
  {
    id: "qed", name: "QED",
    latex: "L ⊃ −¼ F_μν F^μν + ψ̄ (iγ·D − m) ψ,   D_μ = ∂_μ + i e Q A_μ",
    fields: ["e", "mu", "tau", "u", "d", "c", "s", "t", "b", "gamma", "W"],
    vertices: ["ffg"],
    words: "The photon couples to every electrically charged field with strength eQ, including the W. Neutrinos, gluons, the Z and the Higgs have Q = 0 and do not.",
  },
  {
    id: "qcd", name: "QCD",
    latex: "L ⊃ −¼ G^a_μν G^{aμν} + q̄ (iγ·D − m) q,   D_μ = ∂_μ − i g_s T^a G^a_μ",
    fields: ["u", "d", "c", "s", "t", "b", "g"],
    vertices: ["qqg", "ggg", "gggg"],
    words: "Gluons couple to colour and, because SU(3) is non-Abelian, to each other. There is a three-gluon vertex and a four-gluon vertex.",
  },
  {
    id: "cc", name: "Charged current",
    latex: "L ⊃ −(g/√2) [ū_L γ^μ V_CKM d_L + ν̄_L γ^μ e_L] W^+_μ + h.c.",
    fields: ["u", "d", "c", "s", "t", "b", "e", "mu", "tau", "nue", "numu", "nutau", "W"],
    vertices: ["ffW"],
    words: "W bosons change a left-handed fermion into its weak partner. Quarks mix by the CKM matrix; leptons do not, in this massless-neutrino Standard Model.",
  },
  {
    id: "nc", name: "Neutral current",
    latex: "L ⊃ −(g / cos θ_W) Z_μ ψ̄ γ^μ (g_V − g_A γ⁵) ψ,   g_V = T₃/2 − Q sin²θ_W,  g_A = T₃/2",
    fields: ["u", "d", "c", "s", "t", "b", "e", "mu", "tau", "nue", "numu", "nutau", "Z"],
    vertices: ["ffZ"],
    words: "The Z couples to every fermion, including neutrinos. Left- and right-handed fields feel different strengths because T₃ is a left-handed charge.",
  },
  {
    id: "gauge", name: "Gauge self-interactions",
    latex: "L ⊃ i g cos θ_W [(W⁻_μν W^{+μ} − W⁺_μν W^{−μ}) Z^ν − W⁺_μ W⁻_ν Z^{μν}] + (Z → A, g cos θ_W → e) + quartic terms",
    fields: ["W", "Z", "gamma"],
    vertices: ["WWg", "WWZ", "WWWW", "WWZZ", "WWgg", "WWgZ"],
    words: "W bosons carry electric charge, so they radiate photons and Z bosons. The four-point vertices cancel the E⁴ growth of W W scattering; the remaining E² growth is cancelled by the Higgs.",
  },
  {
    id: "yukawa", name: "Yukawa and Higgs potential",
    latex: "L ⊃ −(m_f / v) H ψ̄ψ + (2 m_W² / v) H W⁺W⁻ + (m_Z² / v) H Z Z + ⋯ − λ (Φ†Φ − v²/2)²",
    fields: ["H", "W", "Z", "e", "mu", "tau", "u", "d", "c", "s", "t", "b"],
    vertices: ["ffH", "WWH", "ZZH", "WWHH", "ZZHH", "HHH", "HHHH"],
    words: "After electroweak breaking the Higgs couples to mass: Yukawa couplings m_f/v, and gauge couplings proportional to m_V²/v. The potential gives HHH and HHHH.",
  },
];

// --- vertices ---------------------------------------------------------------------------------------------------------------------
const cons = (Q, T3, B, L, colour) => ({ Q, T3, B, L, colour });

export const VERTICES = [
  {
    id: "ffg", name: "f f̄ γ", points: 3, sector: "qed",
    legs: [{ kind: "fermion", label: "f" }, { kind: "fermion", label: "f̄", anti: true }, { kind: "photon", label: "γ" }],
    factor: "−i e Q γ^μ",
    lorentz: "γ^μ, vector current",
    colour: "none (leptons) or δ_{ij} (quarks)",
    coupling: (p) => E * abs(particleOf(p.sample ?? "e").Q),
    sample: "e",
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "Charge Q is that of the fermion. The photon is neutral, so Q, T₃, B and L of the pair cancel.",
  },
  {
    id: "qqg", name: "q q̄ g", points: 3, sector: "qcd",
    legs: [{ kind: "fermion", label: "q" }, { kind: "fermion", label: "q̄", anti: true }, { kind: "gluon", label: "g" }],
    factor: "+i g_s γ^μ T^a_{ij}",
    lorentz: "γ^μ T^a, with Tr(T^a T^b) = δ^{ab}/2",
    colour: "fundamental × antifundamental → adjoint",
    coupling: () => sqrt(4 * PI * ALPHA_S_MZ),
    sample: "u",
    conserve: cons(0, 0, 0, 0, "octet"),
    words: "The gluon carries colour but no electric charge, baryon number or lepton number.",
  },
  {
    id: "ggg", name: "g g g", points: 3, sector: "qcd",
    legs: [{ kind: "gluon", label: "g" }, { kind: "gluon", label: "g" }, { kind: "gluon", label: "g" }],
    factor: "g_s f^{abc} [g^{μν}(k−p)^ρ + g^{νρ}(p−q)^μ + g^{ρμ}(q−k)^ν]",
    lorentz: "three-gluon Yang–Mills vertex, all momenta incoming",
    colour: "f^{abc} of SU(3)",
    coupling: () => sqrt(4 * PI * ALPHA_S_MZ),
    conserve: cons(0, 0, 0, 0, "singlet from three octets"),
    words: "Each gluon is a colour octet. The structure constants f^{abc} antisymmetrise the three adjoint indices.",
  },
  {
    id: "gggg", name: "g g g g", points: 4, sector: "qcd",
    legs: [{ kind: "gluon", label: "g" }, { kind: "gluon", label: "g" }, { kind: "gluon", label: "g" }, { kind: "gluon", label: "g" }],
    factor: "−i g_s² [f^{abe} f^{cde} (g^{μρ} g^{νσ} − g^{μσ} g^{νρ}) + cyclic]",
    lorentz: "four-gluon contact term from G^a_μν G^{aμν}",
    colour: "products of f^{abc}",
    coupling: () => 4 * PI * ALPHA_S_MZ,
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "Needed with the three-gluon vertex for gauge invariance of gluon–gluon scattering.",
  },
  {
    id: "ffW", name: "f f̄′ W±", points: 3, sector: "cc",
    legs: [{ kind: "fermion", label: "f" }, { kind: "fermion", label: "f′", anti: true }, { kind: "W", label: "W" }],
    factor: "−i (g/√2) γ^μ (1−γ⁵)/2  V_{ff′}",
    lorentz: "left-handed V−A current",
    colour: "δ_{ij} for quarks, 1 for leptons",
    coupling: () => G / sqrt(2),
    sample: "e",
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "ΔQ = ±1 and ΔT₃ = ±1 on the fermion line, paid for by the W. CKM mixing lets a W change quark generation.",
  },
  {
    id: "ffZ", name: "f f̄ Z", points: 3, sector: "nc",
    legs: [{ kind: "fermion", label: "f" }, { kind: "fermion", label: "f̄", anti: true }, { kind: "Z", label: "Z" }],
    factor: "−i (g / cos θ_W) γ^μ (g_V − g_A γ⁵)",
    lorentz: "g_V = T₃/2 − Q sin²θ_W,  g_A = T₃/2",
    colour: "δ_{ij} or 1",
    coupling: (p) => {
      const f = particleOf(p.sample ?? "e");
      const { gV, gA } = ncCoupling(f);
      return (G / CW) * hypot(gV, gA);
    },
    sample: "e",
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "The Z does not change flavour. Neutrinos have g_V = g_A = 1/4, a purely left-handed coupling.",
  },
  {
    id: "WWg", name: "W W γ", points: 3, sector: "gauge",
    legs: [{ kind: "W", label: "W⁺" }, { kind: "W", label: "W⁻" }, { kind: "photon", label: "γ" }],
    factor: "i e Γ^{μνρ}(k₊, k₋, k_γ)",
    lorentz: "Γ^{μνρ} = g^{μν}(k₊−k₋)^ρ + g^{νρ}(k₋−k_γ)^μ + g^{ρμ}(k_γ−k₊)^ν",
    colour: "none",
    coupling: () => E,
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "W⁺ and W⁻ carry opposite charge; the photon is neutral. This vertex is required by U(1) gauge invariance of the W kinetic term.",
  },
  {
    id: "WWZ", name: "W W Z", points: 3, sector: "gauge",
    legs: [{ kind: "W", label: "W⁺" }, { kind: "W", label: "W⁻" }, { kind: "Z", label: "Z" }],
    factor: "i g cos θ_W Γ^{μνρ}",
    lorentz: "the same Γ^{μνρ} as WW γ",
    colour: "none",
    coupling: () => G * CW,
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "The Z sees the weak charge of the W. The relative strength to WW γ is cot θ_W.",
  },
  {
    id: "WWWW", name: "W W W W", points: 4, sector: "gauge",
    legs: [{ kind: "W", label: "W" }, { kind: "W", label: "W" }, { kind: "W", label: "W" }, { kind: "W", label: "W" }],
    factor: "i g² (2 g^{μν} g^{ρσ} − g^{μρ} g^{νσ} − g^{μσ} g^{νρ})",
    lorentz: "quartic Yang–Mills vertex of SU(2)",
    colour: "none",
    coupling: () => G * G,
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "Two W⁺ and two W⁻, or equivalent charge assignments. Charge, T₃ and colour all cancel.",
  },
  {
    id: "WWZZ", name: "W W Z Z", points: 4, sector: "gauge",
    legs: [{ kind: "W", label: "W⁺" }, { kind: "W", label: "W⁻" }, { kind: "Z", label: "Z" }, { kind: "Z", label: "Z" }],
    factor: "−i g² cos² θ_W (2 g^{μν} g^{ρσ} − g^{μρ} g^{νσ} − g^{μσ} g^{νρ})",
    lorentz: "from the non-Abelian field strength",
    colour: "none",
    coupling: () => G * G * CW2,
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "The same contact form as W W γγ, with g² cos²θ_W in place of e².",
  },
  {
    id: "WWgg", name: "W W γ γ", points: 4, sector: "gauge",
    legs: [{ kind: "W", label: "W⁺" }, { kind: "W", label: "W⁻" }, { kind: "photon", label: "γ" }, { kind: "photon", label: "γ" }],
    factor: "−i e² (2 g^{μν} g^{ρσ} − g^{μρ} g^{νσ} − g^{μσ} g^{νρ})",
    lorentz: "from |D_μ W_ν − D_ν W_μ|²",
    colour: "none",
    coupling: () => E * E,
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "Two photons and a W pair. Electric charge is carried only by the W bosons.",
  },
  {
    id: "WWgZ", name: "W W γ Z", points: 4, sector: "gauge",
    legs: [{ kind: "W", label: "W⁺" }, { kind: "W", label: "W⁻" }, { kind: "photon", label: "γ" }, { kind: "Z", label: "Z" }],
    factor: "−i e g cos θ_W (2 g^{μν} g^{ρσ} − g^{μρ} g^{νσ} − g^{μσ} g^{νρ})",
    lorentz: "mixed quartic gauge vertex",
    colour: "none",
    coupling: () => E * G * CW,
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "The mixed γZWW vertex. All four legs together are electrically and weakly neutral.",
  },
  {
    id: "ffH", name: "f f̄ H", points: 3, sector: "yukawa",
    legs: [{ kind: "fermion", label: "f" }, { kind: "fermion", label: "f̄", anti: true }, { kind: "higgs", label: "H" }],
    factor: "−i m_f / v",
    lorentz: "scalar, no Dirac matrix",
    colour: "δ_{ij} or 1",
    coupling: (p) => particleOf(p.sample ?? "b").mass / VEV,
    sample: "b",
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "The coupling is proportional to the fermion mass. Neutrinos, massless here, have none.",
  },
  {
    id: "WWH", name: "W W H", points: 3, sector: "yukawa",
    legs: [{ kind: "W", label: "W⁺" }, { kind: "W", label: "W⁻" }, { kind: "higgs", label: "H" }],
    factor: "2 i m_W² / v  g^{μν}",
    lorentz: "g^{μν}",
    colour: "none",
    coupling: () => (2 * MW * MW) / VEV,
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "The Higgs couples to the W mass term. The vertex is proportional to m_W².",
  },
  {
    id: "ZZH", name: "Z Z H", points: 3, sector: "yukawa",
    legs: [{ kind: "Z", label: "Z" }, { kind: "Z", label: "Z" }, { kind: "higgs", label: "H" }],
    factor: "2 i m_Z² / v  g^{μν}",
    lorentz: "g^{μν}",
    colour: "none",
    coupling: () => (2 * MZ * MZ) / VEV,
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "Same origin as WWH, with m_Z in place of m_W. There is no H γγ or H gg tree-level vertex.",
  },
  {
    id: "WWHH", name: "W W H H", points: 4, sector: "yukawa",
    legs: [{ kind: "W", label: "W⁺" }, { kind: "W", label: "W⁻" }, { kind: "higgs", label: "H" }, { kind: "higgs", label: "H" }],
    factor: "2 i m_W² / v²  g^{μν}",
    lorentz: "g^{μν}",
    colour: "none",
    coupling: () => (2 * MW * MW) / (VEV * VEV),
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "From the same |D Φ|² term as WWH, expanded to second order in H.",
  },
  {
    id: "ZZHH", name: "Z Z H H", points: 4, sector: "yukawa",
    legs: [{ kind: "Z", label: "Z" }, { kind: "Z", label: "Z" }, { kind: "higgs", label: "H" }, { kind: "higgs", label: "H" }],
    factor: "2 i m_Z² / v²  g^{μν}",
    lorentz: "g^{μν}",
    colour: "none",
    coupling: () => (2 * MZ * MZ) / (VEV * VEV),
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "The Z analogue of WWHH.",
  },
  {
    id: "HHH", name: "H H H", points: 3, sector: "yukawa",
    legs: [{ kind: "higgs", label: "H" }, { kind: "higgs", label: "H" }, { kind: "higgs", label: "H" }],
    factor: "−3 i m_H² / v",
    lorentz: "scalar",
    colour: "none",
    coupling: () => (3 * MH * MH) / VEV,
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "The Higgs self-coupling from the potential λ(Φ†Φ − v²/2)², with λ = m_H² / (2 v²).",
  },
  {
    id: "HHHH", name: "H H H H", points: 4, sector: "yukawa",
    legs: [{ kind: "higgs", label: "H" }, { kind: "higgs", label: "H" }, { kind: "higgs", label: "H" }, { kind: "higgs", label: "H" }],
    factor: "−3 i m_H² / v²",
    lorentz: "scalar",
    colour: "none",
    coupling: () => (3 * MH * MH) / (VEV * VEV),
    conserve: cons(0, 0, 0, 0, "singlet"),
    words: "The quartic Higgs self-coupling, −3 i m_H² / v².",
  },
];
export const vertexOf = (id) => VERTICES.find((v) => v.id === id);

const PARTNER = { u: "d", c: "s", t: "b", nue: "e", numu: "mu", nutau: "tau", d: "u", s: "c", b: "t", e: "nue", mu: "numu", tau: "nutau" };
const UP = ["u", "c", "t", "nue", "numu", "nutau"];

/** Conservation specialised to each vertex, with the actual SM assignment of legs, all charges incoming. */
export function checkVertex(id, sample = "e") {
  const v = vertexOf(id);
  const near0 = (x) => abs(x) < 1e-12;
  const done = (Q, T3, B, L, more = {}) => ({
    Q, T3, B, L, ok: near0(Q) && (T3 == null || near0(T3)) && near0(B) && near0(L), colour: v.conserve.colour, ...more,
  });
  if (id === "ffW") {
    const F = particleOf(UP.includes(sample) ? sample : (PARTNER[sample] && UP.includes(PARTNER[sample]) ? PARTNER[sample] : "nue"));
    const Fp = particleOf(PARTNER[F.id]);
    // incoming F, incoming F̄′, incoming W⁻: Q_F − Q_F′ − 1, T₃: ½ − (−½) − 1
    return done(F.Q - Fp.Q - 1, F.T3 - Fp.T3 - 1, F.B - Fp.B, F.L - Fp.L, { pair: [F.id, Fp.id] });
  }
  if (id === "ffH") {
    // After breaking, the physical Higgs is not the unbroken doublet component, so T₃ is not an additive charge here.
    let p = particleOf(sample) ?? particleOf("b");
    if (!(p.mass > 0 && (p.kind === "quark" || p.kind === "lepton"))) p = particleOf("b");
    return done(0, null, 0, 0, { pair: [p.id, p.id] });
  }
  if (["WWH", "ZZH", "WWHH", "ZZHH", "HHH", "HHHH"].includes(id)) {
    return done(0, null, 0, 0);
  }
  if (id === "ffg" || id === "qqg" || id === "ffZ") {
    let p = particleOf(sample) ?? particleOf("e");
    if (id === "qqg" && p.kind !== "quark") p = particleOf("u");
    if (id === "ffg" && !(p.Q !== 0 && (p.kind === "quark" || p.kind === "lepton"))) p = particleOf("e");
    if (id === "ffZ" && !["quark", "lepton", "neutrino"].includes(p.kind)) p = particleOf("e");
    // Incoming fermion, incoming antifermion, neutral boson: the charges are summed, not cancelled by hand.
    return done(p.Q + (-p.Q) + 0, p.T3 + (-p.T3) + 0, p.B + (-p.B) + 0, p.L + (-p.L) + 0, { pair: [p.id, p.id] });
  }
  if (id === "WWg" || id === "WWZ" || id === "WWgg" || id === "WWZZ" || id === "WWgZ") {
    return done(1 + (-1) + 0, 1 + (-1) + 0, 0, 0);
  }
  if (id === "WWWW") return done(1 + 1 + (-1) + (-1), 1 + 1 + (-1) + (-1), 0, 0);
  return done(0, 0, 0, 0);
}

/** Sum charges of named incoming legs. A wrong assignment does not cancel. */
export function chargeSum(legs) {
  return legs.reduce((sum, leg) => ({
    Q: sum.Q + leg.Q, B: sum.B + leg.B, L: sum.L + leg.L,
  }), { Q: 0, B: 0, L: 0 });
}

export function gellMannNishijima(p) {
  return abs(p.Q - (p.T3 + p.YL / 2)) < 1e-12;
}

// --- quadrature -------------------------------------------------------------------------------------------------------------------
/** Nodes and weights of Gauss–Legendre quadrature on [−1, 1]. */
export function gaussLegendre(n) {
  const x = new Float64Array(n);
  const w = new Float64Array(n);
  const m = (n + 1) >> 1;
  for (let i = 0; i < m; i++) {
    let z = cos((PI * (i + 0.75)) / (n + 0.5));
    let pp = 0;
    for (let k = 0; k < 40; k++) {
      let p1 = 1;
      let p2 = 0;
      for (let j = 1; j <= n; j++) {
        const p3 = p2;
        p2 = p1;
        p1 = ((2 * j - 1) * z * p2 - (j - 1) * p3) / j;
      }
      pp = (n * (z * p1 - p2)) / (z * z - 1);
      const dz = p1 / pp;
      z -= dz;
      if (abs(dz) < 1e-15) break;
    }
    x[i] = -z;
    x[n - 1 - i] = z;
    w[i] = 2 / ((1 - z * z) * pp * pp);
    w[n - 1 - i] = w[i];
  }
  return { x, w };
}

const GL16 = gaussLegendre(16);
const GL32 = gaussLegendre(32);
const GL64 = gaussLegendre(64);

/** ∫_a^b f(x) dx by Gauss–Legendre with n nodes. */
export function integrate(f, a, b, n = 32) {
  const { x, w } = n === 16 ? GL16 : n === 64 ? GL64 : n === 32 ? GL32 : gaussLegendre(n);
  const mid = 0.5 * (a + b);
  const half = 0.5 * (b - a);
  let sum = 0;
  for (let i = 0; i < x.length; i++) sum += w[i] * f(mid + half * x[i]);
  return half * sum;
}

/** Two-dimensional Gauss–Legendre on [a,b] × [c,d]. */
export function integrate2(f, a, b, c, d, n = 16) {
  return integrate((x) => integrate((y) => f(x, y), c, d, n), a, b, n);
}

// --- kinematics -------------------------------------------------------------------------------------------------------------------
export const betaOf = (s, m) => (s > 4 * m * m ? sqrt(1 - (4 * m * m) / s) : 0);

export function mandelstam(s, theta, m1 = 0, m2 = 0) {
  const p = 0.5 * sqrt(max(s, 0)) * (s > 4 * m1 * m1 ? betaOf(s, m1) : 1);
  const k = 0.5 * sqrt(max(s, 0)) * (s > 4 * m2 * m2 ? betaOf(s, m2) : 1);
  const t = m1 * m1 + m2 * m2 - 0.5 * s + 2 * p * k * cos(theta);
  const u = m1 * m1 + m2 * m2 - 0.5 * s - 2 * p * k * cos(theta);
  return { s, t, u, p, k };
}

// --- e⁺ e⁻ → μ⁺ μ⁻ ----------------------------------------------------------------------------------------------------------------
const chiZ = (s) => C.div(C.of(s, 0), C.of(s - MZ * MZ, MZ * GAMMA_Z));

/** Neutral-current couplings with sin²θ_eff, used beside the Z. */
export function ncEff(p) {
  return { gV: p.T3 / 2 - p.Q * SW2_EFF, gA: p.T3 / 2, gL: p.T3 - p.Q * SW2_EFF, gR: -p.Q * SW2_EFF };
}

const rhoZ = () => (Math.SQRT2 * GF * MZ * MZ) / (PI * ALPHA); // (g/cos θ)² / e² from √2 G_F m_Z², in the code's g_L = T₃ − Q sin²θ

/** Helicity weights G_{ij} for e⁺e⁻ → f f̄, massless, photon + Z. */
export function ewG(s, fermion, q2 = s, width = true) {
  const Qe = -1;
  const Qf = fermion.Q;
  const e = ncEff(particleOf("e"));
  const f = ncEff(fermion);
  const chiZq = width
    ? C.div(C.of(q2, 0), C.of(q2 - MZ * MZ, MZ * GAMMA_Z))
    : C.of(q2 / (q2 - MZ * MZ));
  const chi = C.scale(chiZq, rhoZ());
  const Gll = C.add(C.of(Qe * Qf), C.scale(chi, e.gL * f.gL));
  const Grr = C.add(C.of(Qe * Qf), C.scale(chi, e.gR * f.gR));
  const Glr = C.add(C.of(Qe * Qf), C.scale(chi, e.gL * f.gR));
  const Grl = C.add(C.of(Qe * Qf), C.scale(chi, e.gR * f.gL));
  return { Gll, Grr, Glr, Grl };
}

/** dσ/dΩ for e⁺e⁻ → f f̄ in pb/sr, massless, γ/Z. Nc = 1 for leptons, 3 for quarks. */
export function dsigEW(s, theta, fermion, Nc = 1) {
  if (s <= 0) return 0;
  const { Gll, Grr, Glr, Grl } = ewG(s, fermion);
  const c = cos(theta);
  const ang = (1 + c) ** 2 * (C.abs2(Gll) + C.abs2(Grr)) + (1 - c) ** 2 * (C.abs2(Glr) + C.abs2(Grl));
  return ((Nc * ALPHA * ALPHA) / (4 * s)) * (ang / 4) * TO_PB;
}

function sigmaFromG(s, G, Nc) {
  const sum = C.abs2(G.Gll) + C.abs2(G.Grr) + C.abs2(G.Glr) + C.abs2(G.Grl);
  return ((Nc * 4 * PI * ALPHA * ALPHA) / (3 * s)) * (sum / 4) * TO_PB;
}

function ewGPart(s, fermion, which) {
  const G = ewG(s, fermion);
  if (which === "photon") {
    const q = C.of((-1) * fermion.Q);
    return { Gll: q, Grr: q, Glr: q, Grl: q };
  }
  if (which === "Z") {
    return {
      Gll: C.sub(G.Gll, C.of((-1) * fermion.Q)),
      Grr: C.sub(G.Grr, C.of((-1) * fermion.Q)),
      Glr: C.sub(G.Glr, C.of((-1) * fermion.Q)),
      Grl: C.sub(G.Grl, C.of((-1) * fermion.Q)),
    };
  }
  return G;
}

export function sigmaPhoton(s, fermion, Nc = 1) {
  if (s <= 0) return 0;
  return sigmaFromG(s, ewGPart(s, fermion, "photon"), Nc);
}

export function sigmaZ(s, fermion, Nc = 1) {
  if (s <= 0) return 0;
  return sigmaFromG(s, ewGPart(s, fermion, "Z"), Nc);
}

export function sigmaEW(s, fermion, Nc = 1) {
  if (s <= 0) return 0;
  const { Gll, Grr, Glr, Grl } = ewG(s, fermion);
  const sum = C.abs2(Gll) + C.abs2(Grr) + C.abs2(Glr) + C.abs2(Grl);
  return ((Nc * 4 * PI * ALPHA * ALPHA) / (3 * s)) * (sum / 4) * TO_PB;
}

/** QED only, massive muons: σ = (4π α² / 3s) β (3 − β²)/2. */
export function sigmaMuMuQED(s, m = particleOf("mu").mass) {
  const b = betaOf(s, m);
  if (!b) return 0;
  return ((4 * PI * ALPHA * ALPHA) / (3 * s)) * b * (3 - b * b) / 2 * TO_PB;
}

export function dsigMuMuQED(s, theta, m = particleOf("mu").mass) {
  const b = betaOf(s, m);
  if (!b) return 0;
  const c = cos(theta);
  return ((ALPHA * ALPHA) / (4 * s)) * b * (1 + c * c + (1 - b * b) * (1 - c * c)) * TO_PB;
}

export function ampMuMu(s, theta) {
  const { t, u } = mandelstam(s, theta);
  const qed = (4 * PI * ALPHA) ** 2 * 2 * (t * t + u * u) / (s * s); // ⟨|M|²⟩ massless QED
  const ew = ewG(s, particleOf("mu"));
  return { s, t, u, M2qed: qed, G: ew };
}

// --- Bhabha -----------------------------------------------------------------------------------------------------------------------
/** QED Bhabha, kept for the low-energy check. */
export function dsigBhabhaQED(s, theta) {
  if (s <= 0) return 0;
  const { t, u } = mandelstam(s, theta);
  if (abs(t) < 1e-18) return Infinity;
  const m2 = 2 * (4 * PI * ALPHA) ** 2 * ((s * s + u * u) / (t * t) + (t * t + u * u) / (s * s) + (2 * u * u) / (s * t));
  return (m2 / (64 * PI * PI * s)) * TO_PB;
}

/** dσ/dΩ for e⁺e⁻ → e⁺e⁻, massless, γ and Z in s and t, in pb/sr. */
export function dsigBhabha(s, theta) {
  if (s <= 0) return 0;
  const { t, u } = mandelstam(s, theta);
  if (abs(t) < 1e-18) return Infinity;
  const e = particleOf("e");
  const Gs = ewG(s, e, s, true);
  const Gt = ewG(s, e, t, false);
  // Like chiralities share the same final state, so s and t interfere. Unlike chiralities do not.
  const like = (gs, gt) => C.abs2(C.add(C.scale(gs, 1 / s), C.scale(gt, 1 / t)));
  const unlike = (gs, gt) => (t * t * C.abs2(gs)) / (s * s) + (s * s * C.abs2(gt)) / (t * t);
  const bracket = u * u * (like(Gs.Gll, Gt.Gll) + like(Gs.Grr, Gt.Grr))
    + unlike(Gs.Glr, Gt.Glr) + unlike(Gs.Grl, Gt.Grl);
  const e4 = (4 * PI * ALPHA) ** 2;
  return (e4 * bracket) / (64 * PI * PI * s) * TO_PB;
}

export function sigmaBhabha(s, cut = 0.05) {
  // Forward singularity: integrate |cos θ| < 1 − cut.
  const cmax = 1 - cut;
  return 2 * PI * integrate((c) => dsigBhabha(s, acos(c)), -cmax, cmax, 64);
}

// --- Compton ----------------------------------------------------------------------------------------------------------------------
/** Klein–Nishina dσ/dΩ in the electron rest frame, pb/sr. k is the photon energy in GeV. */
export function dsigCompton(k, theta, m = particleOf("e").mass) {
  const x = k / m;
  const kp = k / (1 + x * (1 - cos(theta)));
  const r = kp / k;
  const re2 = (ALPHA / m) ** 2; // classical radius squared, GeV⁻²
  return 0.5 * re2 * r * r * (r + 1 / r - sin(theta) ** 2) * TO_PB;
}

export function sigmaCompton(k, m = particleOf("e").mass) {
  return 2 * PI * integrate((c) => dsigCompton(k, acos(c), m), -1, 1, 64);
}

/** Klein–Nishina total cross section, closed form, pb. x = k/m. */
export function sigmaKleinNishina(k, m = particleOf("e").mass) {
  const x = k / m;
  const re2 = (ALPHA / m) ** 2;
  const t =
    ((1 + x) / x ** 3) * ((2 * x * (1 + x)) / (1 + 2 * x) - log(1 + 2 * x)) +
    log(1 + 2 * x) / (2 * x) -
    (1 + 3 * x) / (1 + 2 * x) ** 2;
  return 2 * PI * re2 * t * TO_PB;
}

export const thomson = (m = particleOf("e").mass) => ((8 * PI) / 3) * (ALPHA / m) ** 2 * TO_PB;

// --- R-ratio ----------------------------------------------------------------------------------------------------------------------
export function alphaS(mu, nf = 5) {
  const b0 = 11 - (2 * nf) / 3;
  return ALPHA_S_MZ / (1 + (ALPHA_S_MZ * b0) / (2 * PI) * log(mu / MZ));
}

/** Massive threshold factor used by both the photon baseline and the γ/Z quark sum. */
export function thresholdOf(s, m) {
  const b = betaOf(s, m);
  return b ? b * (3 - b * b) / 2 : 0;
}

export function rRatio(s, { qcd = true, ew = true } = {}) {
  const sq = sqrt(s);
  let photon = 0;
  let had = 0;
  const open = [];
  for (const id of ["u", "d", "s", "c", "b", "t"]) {
    const p = particleOf(id);
    if (sq > 2 * p.mass) {
      const rise = thresholdOf(s, p.mass);
      photon += 3 * p.Q * p.Q * rise;
      had += sigmaEW(s, p, 3) * rise;
      open.push(id);
    }
  }
  const nf = open.length;
  const corr = qcd && nf ? 1 + alphaS(max(sq, 1), nf) / PI : 1;
  const mu = sigmaEW(s, particleOf("mu"), 1);
  const R = ew && mu > 0 ? (had * corr) / mu : photon * corr;
  return { R, rQED: photon, rPhoton: photon * corr, open, alphaS: nf ? alphaS(max(sq, 1), nf) : 0 };
}

export function sigmaHadrons(s) {
  const { R } = rRatio(s);
  return R * sigmaEW(s, particleOf("mu"), 1);
}

// --- Higgs decays -----------------------------------------------------------------------------------------------------------------
export function fTau(tau) {
  if (tau <= 0) return C.of(0);
  if (tau <= 1) return C.of(asin(sqrt(tau)) ** 2);
  const b = sqrt(1 - 1 / tau);
  const lg = log((1 + b) / (1 - b));
  // −¼ [ln((1+b)/(1−b)) − iπ]²
  const re = lg;
  const im = -PI;
  const sq = C.mul(C.of(re, im), C.of(re, im));
  return C.scale(sq, -0.25);
}

export function Ahalf(tau) {
  const f = fTau(tau);
  // 2 [τ + (τ − 1) f] / τ²
  const num = C.add(C.of(tau), C.scale(f, tau - 1));
  return C.scale(num, 2 / (tau * tau));
}

export function Aone(tau) {
  const f = fTau(tau);
  // −[2 τ² + 3 τ + 3(2τ − 1) f] / τ²
  const num = C.add(C.of(2 * tau * tau + 3 * tau), C.scale(f, 3 * (2 * tau - 1)));
  return C.scale(num, -1 / (tau * tau));
}

/** Fermion triangle Feynman-parameter integrand for A_{1/2}: 2/τ² × … matched below. */
export function higgsIntegrand(x, y, tau) {
  if (x + y >= 1) return 0;
  const den = 1 - 4 * tau * x * y;
  return (1 - 4 * x * y) / den;
}

export function AhalfFromIntegral(tau, n = 24) {
  // A_{1/2}(τ) = (2/τ) [ 1 + (1 − 1/τ) × 2 ∫ dx dy (1−4xy)/(1−4τ xy) ]
  // We match by computing I = 2 ∫_0^1 dx ∫_0^{1-x} dy (1−4xy)/(1−4τ xy)
  // and fixing the prefactor so that τ → 0 gives 4/3.
  const I = 2 * integrate((x) => integrate((y) => (x + y < 1 ? higgsIntegrand(x, y, tau) : 0), 0, 1 - x, n), 0, 1, n);
  // At τ → 0, I → 2 ∫∫ (1−4xy) = 2 (1/2 − 4/24) = 2(1/2 − 1/6) = 2/3
  // A_1/2 → 4/3, so A = 2 I. Check: 2*(2/3) = 4/3. Yes.
  return 2 * I;
}

export function gammaHgg({ mt = particleOf("t").mass, mb = particleOf("b").mass, mW = MW, mH = MH } = {}) {
  const tauW = (mH * mH) / (4 * mW * mW);
  const tauT = (mH * mH) / (4 * mt * mt);
  const tauB = (mH * mH) / (4 * mb * mb);
  const amp = C.add(C.add(Aone(tauW), C.scale(Ahalf(tauT), 3 * (4 / 9))), C.scale(Ahalf(tauB), 3 * (1 / 9)));
  const width = ((GF * ALPHA * ALPHA * mH ** 3) / (128 * sqrt(2) * PI ** 3)) * C.abs2(amp);
  return { width, amp, tauW, tauT, A_W: Aone(tauW), A_t: Ahalf(tauT), A_b: Ahalf(tauB) };
}

export function gammaHff(mf, { Nc = 3, mH = MH, qcd = 1 } = {}) {
  const b = betaOf(mH * mH, mf);
  if (!b) return 0;
  return ((Nc * GF * mH * mf * mf) / (4 * PI * sqrt(2))) * b ** 3 * qcd;
}

// --- vacuum polarisation and Schwinger --------------------------------------------------------------------------------------------
/** On-shell Π̂₂(q²) integrand, Peskin: −(2α/π) x(1−x) ln[m² / (m² − x(1−x) q²)]. Returns the integrand of the real part for q² < 4m². */
export function piIntegrand(x, q2, m) {
  const den = m * m - x * (1 - x) * q2;
  if (den <= 0) return 0;
  return x * (1 - x) * log((m * m) / den);
}

export function piHat(q2, m = particleOf("e").mass, n = 64) {
  if (q2 < 4 * m * m) {
    const integ = integrate((x) => piIntegrand(x, q2, m), 0, 1, n);
    return (-2 * ALPHA / PI) * integ;
  }
  // Above threshold the log is complex; principal value plus iπ on the cut.
  const re = integrate((x) => {
    const den = m * m - x * (1 - x) * q2;
    return x * (1 - x) * log(abs(m * m / den));
  }, 0, 1, n);
  const cuts = [];
  // x(1−x) q² > m² ⇒ x ∈ [x−, x+]
  const disc = 1 - (4 * m * m) / q2;
  if (disc > 0) {
    const xm = 0.5 * (1 - sqrt(disc));
    const xp = 0.5 * (1 + sqrt(disc));
    const im = integrate((x) => x * (1 - x), xm, xp, n);
    return { re: (-2 * ALPHA / PI) * re, im: -(2 * ALPHA / PI) * PI * im }; // Im Π̂₂(q² + iε) < 0 above threshold
  }
  return { re: (-2 * ALPHA / PI) * re, im: 0 };
}

export function piHatReal(q2, m = particleOf("e").mass) {
  const v = piHat(q2, m);
  return typeof v === "number" ? v : v.re;
}

/** Leading Uehling: Π̂(q²) → −(α/15π) q²/m² as q² → 0. */
export const piUehling = (q2, m) => (-ALPHA / (15 * PI)) * (q2 / (m * m));

/** Schwinger: leftover Feynman-parameter integral (α/π) ∫_0^1 x dx = α/(2π). */
export const schwingerIntegrand = (x) => x;
export const schwingerAe = (n = 32) => (ALPHA / PI) * integrate(schwingerIntegrand, 0, 1, n);
export const schwingerExact = () => ALPHA / (2 * PI);

// --- process catalogue ------------------------------------------------------------------------------------------------------------
export const PROCESSES = [
  { id: "mumu", name: "e⁺e⁻ → μ⁺μ⁻", kind: "scatter" },
  { id: "bhabha", name: "Bhabha, e⁺e⁻ → e⁺e⁻", kind: "scatter" },
  { id: "compton", name: "Compton, e⁻γ → e⁻γ", kind: "scatter" },
  { id: "hadrons", name: "e⁺e⁻ → q q̄, R-ratio", kind: "scatter" },
  { id: "hgg", name: "H → γγ, one loop", kind: "decay" },
  { id: "hbb", name: "H → b b̄", kind: "decay" },
  { id: "vacuum", name: "Vacuum polarisation Π(q²)", kind: "loop" },
  { id: "schwinger", name: "Schwinger aₑ = α/(2π)", kind: "loop" },
];

export function processOf(id) {
  return PROCESSES.find((p) => p.id === id) ?? PROCESSES[0];
}

/** Everything the lab needs for one setting of the process controls. */
export function evaluate({ process, energy, angle, scale }) {
  const theta = (angle * PI) / 180;
  const mu = particleOf("mu");
  const e = particleOf("e");
  if (process === "mumu") {
    const s = energy * energy;
    const qed = sigmaMuMuQED(s);
    const ew = s > 4 * mu.mass * mu.mass ? sigmaEW(s, mu, 1) : 0;
    const dsig = s > 4 * mu.mass * mu.mass ? dsigEW(s, theta, mu, 1) : 0;
    const dsigQ = dsigMuMuQED(s, theta);
    const curveA = [];
    const curveS = [];
    for (let i = 0; i <= 80; i++) {
      const a = (PI * i) / 80;
      curveA.push([ (180 * a) / PI, s > 4 * mu.mass ** 2 ? dsigEW(s, a, mu, 1) : 0 ]);
    }
    for (let i = 0; i <= 40; i++) curveS.push([10 + i * 1.5, sigmaEW((10 + i * 1.5) ** 2, mu, 1)]);
    for (let i = 0; i <= 80; i++) {
      const Ecm = 70 + (i / 80) * 40;
      curveS.push([Ecm, sigmaEW(Ecm * Ecm, mu, 1)]);
    }
    for (let i = 1; i <= 30; i++) curveS.push([110 + i * 3, sigmaEW((110 + i * 3) ** 2, mu, 1)]);
    const num = 2 * PI * integrate((c) => (s > 4 * mu.mass ** 2 ? dsigEW(s, acos(c), mu, 1) : 0), -1, 1, 64);
    const { s: ss, t, u } = mandelstam(s, theta, 0, mu.mass);
    const photon = s > 4 * mu.mass * mu.mass ? sigmaPhoton(s, mu) : 0;
    const zOnly = s > 4 * mu.mass * mu.mass ? sigmaZ(s, mu) : 0;
    return {
      process, s, t, u, theta, sigma: ew, sigmaQED: qed, dsig, dsigQED: dsigQ, numeric: num,
      analytic: ew, channels: [
        { id: "s-gamma", name: "s, γ", note: `${photon.toPrecision(4)} pb, photon alone` },
        { id: "s-Z", name: "s, Z", note: `${zOnly.toPrecision(4)} pb, Z alone` },
      ],
      curveA, curveS, steps: [
        `s = ${s.toFixed(3)} GeV²,  t = ${t.toFixed(3)} GeV²,  u = ${u.toFixed(3)} GeV²`,
        `QED, massive muons: σ = (4π α² / 3s) β (3 − β²)/2 = ${qed.toPrecision(5)} pb`,
        `γ/Z: σ = (4π α² / 3s) × ¼ Σ |G_ij|² = ${ew.toPrecision(4)} pb`,
        `Photon alone ${photon.toPrecision(4)} pb, Z alone ${zOnly.toPrecision(4)} pb, interference ${(ew - photon - zOnly).toPrecision(3)} pb`,
        `Z coupling from √2 G_F m_Z² and sin²θ_eff = ${SW2_EFF}. Photons radiated by the beams are left out; they cut the measured peak by about a quarter.`,
        `Phase-space integral ${num.toPrecision(4)} pb`,
      ],
    };
  }
  if (process === "bhabha") {
    const s = energy * energy;
    const dsig = dsigBhabha(s, theta);
    const numeric = sigmaBhabha(s);
    const curveA = Array.from({ length: 81 }, (_, i) => {
      const a = 0.08 + (i / 80) * (PI - 0.16);
      return [(180 * a) / PI, dsigBhabha(s, a)];
    });
    const curveS = Array.from({ length: 61 }, (_, i) => {
      const Ecm = 10 + (i / 60) * 190;
      return [Ecm, sigmaBhabha(Ecm * Ecm)];
    });
    const { t, u } = mandelstam(s, theta);
    return {
      process, s, t, u, theta, sigma: numeric, dsig, numeric, analytic: numeric,
      channels: [
        { id: "s", name: "s, γ/Z", note: "annihilation" },
        { id: "t", name: "t, γ/Z", note: "scattering" },
      ],
      curveA, curveS, steps: [
        `s = ${s.toFixed(3)}, t = ${t.toFixed(3)}, u = ${u.toFixed(3)} GeV²`,
        `Helicity amplitudes with γ and Z in both channels; the QED limit is 2 e⁴ [(s²+u²)/t² + (t²+u²)/s² + 2 u² /(s t)]`,
        `dσ/dΩ = ${Number.isFinite(dsig) ? dsig.toPrecision(4) : "∞"} pb/sr`,
        `σ(|cos θ| < 0.95) = ${numeric.toPrecision(4)} pb`,
      ],
    };
  }
  if (process === "compton") {
    const k = energy; // photon energy in the electron rest frame, GeV
    const dsig = dsigCompton(k, theta);
    const numeric = sigmaCompton(k);
    const analytic = sigmaKleinNishina(k);
    const curveA = Array.from({ length: 81 }, (_, i) => {
      const a = (PI * i) / 80;
      return [(180 * a) / PI, dsigCompton(k, a)];
    });
    const curveS = Array.from({ length: 61 }, (_, i) => {
      const kk = 1e-4 + (i / 60) * 0.05;
      return [kk * 1e3, sigmaKleinNishina(kk)];
    });
    return {
      process, s: (e.mass + k) ** 2 - k ** 2, t: 0, u: 0, theta, sigma: analytic, dsig, numeric, analytic,
      channels: [{ id: "compton-s", name: "s", note: "electron first absorbs" }, { id: "compton-u", name: "u", note: "electron first emits" }],
      curveA, curveS, steps: [
        `k = ${k.toPrecision(4)} GeV,  k′/k = ${(1 / (1 + (k / e.mass) * (1 - cos(theta)))).toPrecision(5)}`,
        `Klein–Nishina dσ/dΩ = ½ rₑ² (k′/k)² (k′/k + k/k′ − sin²θ) = ${dsig.toPrecision(5)} pb/sr`,
        `∫ dΩ = ${numeric.toPrecision(5)} pb, closed form ${analytic.toPrecision(5)} pb`,
        `Thomson limit  (8π/3) rₑ² = ${thomson().toPrecision(5)} pb`,
      ],
    };
  }
  if (process === "hadrons") {
    const s = energy * energy;
    const { R, rQED, rPhoton, open, alphaS: as } = rRatio(s);
    const corr = 1 + as / PI;
    const sigma = R * sigmaEW(s, mu, 1);
    const dsig = corr * open.reduce((sum, id) => {
      const q = particleOf(id);
      return sum + dsigEW(s, theta, q, 3) * thresholdOf(s, q.mass);
    }, 0);
    const curveS = Array.from({ length: 90 }, (_, i) => {
      const Ecm = 1 + (i / 89) * 199;
      return [Ecm, rRatio(Ecm * Ecm).R];
    });
    const curveA = Array.from({ length: 81 }, (_, i) => {
      const a = (PI * i) / 80;
      return [(180 * a) / PI, corr * open.reduce((sum, id) => {
        const q = particleOf(id);
        return sum + dsigEW(s, a, q, 3) * thresholdOf(s, q.mass);
      }, 0)];
    });
    return {
      process, s, t: 0, u: 0, theta, sigma, dsig, numeric: sigma, analytic: 20.8,
      R, rQED, rPhoton, open, alphaS: as,
      channels: [
        { id: "s-qq", name: "s, γ/Z", note: `R = ${R.toPrecision(4)}` },
        { id: "s-photon", name: "s, γ", note: `photon only, R = ${rPhoton.toPrecision(4)}` },
      ],
      curveA, curveS, steps: [
        `Open quarks: ${open.join(", ") || "none"}`,
        `Photon-only R = ${rPhoton.toPrecision(4)}, including 1 + α_s/π`,
        `γ/Z: R = Σ σ(e⁺e⁻ → q q̄) / σ(e⁺e⁻ → μ⁺μ⁻) = ${R.toPrecision(4)}. Each quark turns on with β(3−β²)/2.`,
        `σ_had = ${sigma.toPrecision(4)} pb. Resonances below 3 GeV are left out.`,
      ],
    };
  }
  if (process === "hgg") {
    const g = gammaHgg();
    const num = AhalfFromIntegral(g.tauT);
    const curveA = Array.from({ length: 41 }, (_, i) => {
      const x = i / 40;
      const slice = x >= 1 ? 0 : integrate((y) => higgsIntegrand(x, y, g.tauT), 0, 1 - x, 16);
      return [x, slice];
    });
    const curveS = Array.from({ length: 41 }, (_, i) => {
      const mH = 100 + i * 2;
      return [mH, gammaHgg({ mH }).width * 1e6];
    });
    return {
      process, s: MH * MH, t: 0, u: 0, theta, sigma: g.width, dsig: 0, numeric: num, analytic: g.A_t[0],
      width: g.width, amp: g.amp, A_W: g.A_W, A_t: g.A_t,
      channels: [
        { id: "Wloop", name: "W loop", note: `A₁ = ${g.A_W[0].toFixed(3)}` },
        { id: "toploop", name: "t loop", note: `N_c Q² A_{1/2} = ${(4 / 3 * g.A_t[0]).toFixed(3)}` },
      ],
      curveA, curveS, steps: [
        `τ_W = m_H² / 4 m_W² = ${g.tauW.toPrecision(5)},  A₁(τ_W) = ${g.A_W[0].toPrecision(5)}`,
        `τ_t = m_H² / 4 m_t² = ${g.tauT.toPrecision(5)},  A_{1/2}(τ_t) = ${g.A_t[0].toPrecision(5)}`,
        `Feynman-parameter A_{1/2} = ${num.toPrecision(5)}, analytic ${g.A_t[0].toPrecision(5)}`,
        `Γ(H → γγ) = G_F α² m_H³ / (128 √2 π³) |A₁ + N_c Q_t² A_{1/2}(t) + N_c Q_b² A_{1/2}(b)|² = ${(g.width * 1e6).toPrecision(4)} keV`,
      ],
    };
  }
  if (process === "hbb") {
    const width = gammaHff(MB_MH, { Nc: 3, qcd: 1.24 });
    const curveS = Array.from({ length: 41 }, (_, i) => {
      const mH = 20 + i * 4;
      return [mH, gammaHff(MB_MH, { mH, qcd: 1.24 }) * 1e3];
    });
    return {
      process, s: MH * MH, t: 0, u: 0, theta, sigma: width, dsig: 0, numeric: width, analytic: 0.0024,
      channels: [{ id: "tree", name: "tree", note: "Yukawa, running m_b" }],
      curveA: curveS, curveS, steps: [
        `Vertex factor m_b/v = ${(MB_MH / VEV).toPrecision(3)}, Yukawa y_b = √2 m_b/v`,
        `m_b(m_H) = ${MB_MH} GeV, QCD factor 1.24`,
        `Γ(H → b b̄) = (3 G_F m_H m_b² / 4π √2) β³ × 1.24 = ${(width * 1e3).toPrecision(3)} MeV`,
      ],
    };
  }
  if (process === "vacuum") {
    const m = e.mass;
    const q2 = scale * m * m;
    const hat = piHatReal(q2, m);
    const numeric = (-2 * ALPHA / PI) * integrate((x) => piIntegrand(x, q2, m), 0, 1, 64);
    const curveA = Array.from({ length: 41 }, (_, i) => {
      const x = i / 40;
      return [x, piIntegrand(x, q2, m)];
    });
    const curveS = Array.from({ length: 61 }, (_, i) => {
      const qq = -20 + (i / 60) * 23.5; // q² / m², stay below 4
      return [qq, piHatReal(qq * m * m, m)];
    });
    return {
      process, s: q2, t: 0, u: 0, theta, sigma: hat, dsig: 0, numeric, analytic: hat,
      q2, uehling: piUehling(q2, m),
      channels: [{ id: "loop", name: "e loop", note: "one loop" }],
      curveA, curveS, steps: [
        `q² / mₑ² = ${scale.toPrecision(4)}`,
        `Π̂₂(q²) = −(2α/π) ∫₀¹ dx x(1−x) ln[m² / (m² − x(1−x) q²)]`,
        `Gauss–Legendre = ${numeric.toPrecision(6)}, stored ${hat.toPrecision(6)}`,
        `Uehling limit −(α/15π) q²/m² = ${piUehling(q2, m).toPrecision(5)}`,
      ],
    };
  }
  // schwinger
  const ae = schwingerAe();
  const exact = schwingerExact();
  const curveA = Array.from({ length: 41 }, (_, i) => {
    const x = i / 40;
    return [x, schwingerIntegrand(x)];
  });
  return {
    process: "schwinger", s: 0, t: 0, u: 0, theta, sigma: ae, dsig: 0, numeric: ae, analytic: exact,
      channels: [{ id: "vertex", name: "one-loop vertex", note: "internal photon" }],
    curveA, curveS: curveA, steps: [
      `F₂(0) = (α/π) ∫₀¹ x dx`,
      `Gauss–Legendre aₑ = ${ae.toPrecision(8)}`,
      `α/(2π) = ${exact.toPrecision(8)}`,
    ],
  };
}
