// Families of particles made of up, down, strange and charm quarks, and the shape that each family makes if every particle stands where the numbers of its quarks put it. Nothing here draws.
//
// Masses in MeV, rounded, from the Particle Data Group's tables; those of the doubly charmed ones from LHCb. The year is that of the first convincing report, where one can name one.

const { hypot, sqrt } = Math;
export const QUARKS = ["u", "d", "s", "c"];
export const CHARGE = { u: 2 / 3, d: -1 / 3, s: -1 / 3, c: 2 / 3 };
export const CALLED = { u: "up", d: "down", s: "strange", c: "charm" };
/** The corners of a tetrahedron with sides of 1, with charm on top and the other three as people draw them: isospin to the right, strangeness downwards. */
const CORNER = { u: [0.5, sqrt(3) / 6, 0], d: [-0.5, sqrt(3) / 6, 0], s: [0, -sqrt(3) / 3, 0], c: [0, 0, sqrt(2 / 3)] };

const row = (text) => text.trim().split(/\s*;\s*/).map((it) => {
  const [quarks, name, mass, year] = it.split(/\s+/);
  return { quarks, name, mass: mass === "?" ? null : Number(mass), year: year ? Number(year) : null };
});
export const FAMILIES = {
  eight: {
    spin: "½", of: 3,
    all: row(`uud p 938.3 1919; udd n 939.6 1932; uus Σ⁺ 1189.4 1953; uds Σ⁰ 1192.6 1956; uds Λ 1115.7 1950; dds Σ⁻ 1197.4 1953; uss Ξ⁰ 1314.9 1959; dss Ξ⁻ 1321.7 1952;
      uuc Σc⁺⁺ 2454.0 1975; udc Σc⁺ 2452.7 1980; udc Λc⁺ 2286.5 1975; ddc Σc⁰ 2453.8 1980; usc Ξc⁺ 2467.8 1983; usc Ξ′c⁺ 2578.3 1998; dsc Ξc⁰ 2470.5 1989; dsc Ξ′c⁰ 2578.8 1998; ssc Ωc⁰ 2695.3 1985;
      ucc Ξcc⁺⁺ 3621.2 2017; dcc Ξcc⁺ 3620.0 2026; scc Ωcc⁺ 3726 2026`),
  },
  ten: {
    spin: "3/2", of: 3,
    all: row(`uuu Δ⁺⁺ 1232 1952; uud Δ⁺ 1232 1952; udd Δ⁰ 1232 1952; ddd Δ⁻ 1232 1952; uus Σ*⁺ 1382.8 1960; uds Σ*⁰ 1383.7 1960; dds Σ*⁻ 1387.2 1960; uss Ξ*⁰ 1531.8 1962; dss Ξ*⁻ 1535.0 1962; sss Ω⁻ 1672.5 1964;
      uuc Σc*⁺⁺ 2518.4 1997; udc Σc*⁺ 2517.4 2001; ddc Σc*⁰ 2518.5 1997; usc Ξc*⁺ 2645.2 1996; dsc Ξc*⁰ 2646.2 1995; ssc Ωc*⁰ 2766.0 2006; ucc Ξcc*⁺⁺ ?; dcc Ξcc*⁺ ?; scc Ωcc*⁺ ?; ccc Ωccc⁺⁺ ?`),
  },
  mesons: {
    spin: "0", of: 2,
    all: row(`ud̄ π⁺ 139.6 1947; dū π⁻ 139.6 1947; uū π⁰ 135.0 1950; dd̄ η 547.9 1961; ss̄ η′ 957.8 1964; us̄ K⁺ 493.7 1947; ds̄ K⁰ 497.6 1947; sū K⁻ 493.7 1947; sd̄ K̄⁰ 497.6 1947;
      cū D⁰ 1864.8 1976; cd̄ D⁺ 1869.7 1976; cs̄ Ds⁺ 1968.4 1983; uc̄ D̄⁰ 1864.8 1976; dc̄ D⁻ 1869.7 1976; sc̄ Ds⁻ 1968.4 1983; cc̄ ηc 2984 1980`),
  },
  vectors: {
    spin: "1", of: 2,
    all: row(`ud̄ ρ⁺ 775 1961; dū ρ⁻ 775 1961; uū ρ⁰ 775 1961; dd̄ ω 783 1961; ss̄ φ 1019 1962; us̄ K*⁺ 892 1961; ds̄ K*⁰ 896 1961; sū K*⁻ 892 1961; sd̄ K̄*⁰ 896 1961;
      cū D*⁰ 2007 1976; cd̄ D*⁺ 2010 1977; cs̄ Ds*⁺ 2112 1984; uc̄ D̄*⁰ 2007 1976; dc̄ D*⁻ 2010 1977; sc̄ Ds*⁻ 2112 1984; cc̄ J/ψ 3097 1974`),
  },
};
/** The quarks of a particle, as [name, −1 for an antiquark]. */
export const quarksOf = (text) => [...text.normalize("NFD")].reduce((out, ch) => {
  if (ch === "\u0304") out.at(-1)[1] = -1;
  else out.push([ch, 1]);
  return out;
}, []);
for (const family of Object.values(FAMILIES)) for (const it of family.all) {
  it.parts = quarksOf(it.quarks);
  it.at = [0, 1, 2].map((k) => it.parts.reduce((sum, [q, sign]) => sum + sign * CORNER[q][k], 0));
  it.charge = it.parts.reduce((sum, [q, sign]) => sum + sign * CHARGE[q], 0);
  it.strange = it.parts.filter(([q]) => q === "s").length;
  it.charm = it.parts.reduce((sum, [q, sign]) => sum + (q === "c" ? sign : 0), 0);
  it.heaviest = Math.max(...it.parts.map(([q]) => QUARKS.indexOf(q)));
  it.key = it.parts.map(([q, sign]) => q + (sign < 0 ? "\u0304" : "")).sort((a, b) => QUARKS.indexOf(a[0]) - QUARKS.indexOf(b[0])).join("");
}
/** Those that can be made of the first `kinds` quarks. */
export const members = (family, kinds) => FAMILIES[family].all.filter((it) => it.heaviest < kinds);
/** What three quarks, or a quark and an antiquark, make in a family: none, one or two. */
export function madeOf(family, picks) {
  const { of, all } = FAMILIES[family];
  if (of === 2) return all.filter(({ parts: [[a], [b]] }) => a === picks[0] && b === picks[1]);
  const key = picks.slice(0, 3).sort((a, b) => QUARKS.indexOf(a) - QUARKS.indexOf(b)).join("");
  return all.filter((it) => it.key === key);
}
/** Near neighbours: one quark swapped for another. */
export const beside = (a, b) => {
  const d = hypot(...a.at.map((v, k) => v - b.at[k]));
  return d > 0.5 && d < 1.01;
};
/** Without the strange quark's extra weight all that differ only by it would weigh about the same. In between, a straight line. */
const LIGHT = { eight: 938.9, ten: 1232, mesons: 138, vectors: 775 };
export function massOf(family, it, strange = 1) {
  if (it.mass === null || it.charm || it.parts.some(([q]) => q === "c") || it.name === "η′") return it.mass;
  return LIGHT[family] + strange * (it.mass - LIGHT[family]);
}
/** What the ten foretell for the one with three strange quarks: as much more again as the two steps before. */
export function foretold(strange = 1) {
  const mean = (n) => {
    const its = FAMILIES.ten.all.filter((it) => !it.charm && it.strange === n);
    return its.reduce((sum, it) => sum + massOf("ten", it, strange), 0) / its.length;
  };
  return mean(2) + (mean(2) - mean(0)) / 2;
}
/** Gell-Mann and Okubo's rule for the eight: (N + Ξ)/2 = (3Λ + Σ)/4. Its two sides. */
export function okubo() {
  const m = (...names) => names.reduce((sum, name) => sum + FAMILIES.eight.all.find((it) => it.name === name).mass, 0) / names.length;
  return [(m("p", "n") + m("Ξ⁰", "Ξ⁻")) / 2, (3 * m("Λ") + m("Σ⁺", "Σ⁰", "Σ⁻")) / 4];
}
