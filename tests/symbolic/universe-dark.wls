#!/usr/bin/env wolframscript
(* Gravity, dark matter and clumping in the lab of universes, once more in the Wolfram Language:
     wolframscript -file tests/symbolic/universe-dark.wls
   universe-dark.py derives the same with SymPy, by other routes: here Einstein's action is expanded for every faint wave at once, integrals are done as they stand, and the growth of ripples is
   solved for and not only put in. The proofs are in lean/QMKitChecks/. Nothing in QMKit rests on Wolfram. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);

(* --- Einstein's action for any faint wave h(t, x, y, z) --- *)
X = {t, x, y, z}; eta = DiagonalMatrix[{1, -1, -1, -1}];
q = {q0, q1, q2, q3}; ql = eta . q; phase = Exp[-I ql . X]; other = 1/phase;
h = Table[If[i <= j, hh[i, j], hh[j, i]], {i, 4}, {j, 4}]; k = Table[If[i <= j, kk[i, j], kk[j, i]], {i, 4}, {j, 4}];
(* g = eta + e (h Exp[-iqx] + k Exp[iqx]): the part of the action that has no phase left is the mean over space *)
g = eta + e (h phase + k other);
low = Table[(D[g[[a, b]], X[[c]]] + D[g[[a, c]], X[[b]]] - D[g[[b, c]], X[[a]]])/2, {a, 4}, {b, 4}, {c, 4}];
gam = eta . low; (* to first order, which is all that Einstein's own form of the action needs: it is R Sqrt[-g] but for a total derivative, and has two of these in each term *)
form = Sum[eta[[b, b]] (Sum[gam[[a, b, d]] gam[[d, a, b]], {a, 4}, {d, 4}] - Sum[gam[[a, b, b]] gam[[d, a, d]], {a, 4}, {d, 4}]), {b, 4}];
einstein = Select[Expand[Coefficient[Expand[form], e, 2] /. {x -> 0, y -> 0, z -> 0, t -> I tau}], FreeQ[#, tau] &];
tr[a_] := Tr[eta . a]; dot[a_, b_] := Tr[eta . a . eta . b];
(* the Lagrangian of the guide, polarised: twice the bilinear form of h and k *)
into[a_] := (eta . a) . q; (* q^a h_a^b, the index up *)
bil[a_, b_, m2_] := q . ql (dot[a, b] - tr[a] tr[b]) - 2 into[a] . eta . into[b] + (q . a . q) tr[b] + (q . b . q) tr[a] - m2 (dot[a, b] - tr[a] tr[b]);
check["-R/16 pi G is the Lagrangian of the graviton for every wave, with g = eta + Sqrt[32 pi G] h", Expand[-2 einstein - bil[h, k, 0]] === 0];

(* --- how many states, and how they pull --- *)
vars = Union[Flatten[h]];
quad[m2_] := Expand[bil[h, h, m2]/2];
rank[at_, m2_] := MatrixRank[D[quad[m2] /. at, {vars, 2}]];
along = {q0 -> 1, q1 -> 0, q2 -> 0, q3 -> 1}; still = {q0 -> 1, q1 -> 0, q2 -> 0, q3 -> 0};
check["without a mass 10 - 4 - 4 = 2 states: 4 equations, and 4 waves that are only other coordinates", rank[along, 0] === 4];
check["with a mass 5 states", 10 - rank[still, 1] === 5];
rest = {q0 -> 0, q1 -> 0, q2 -> 0, q3 -> p};
pull[l_, more_: {}] := Module[{s = First[Quiet[Solve[D[l, {Join[vars, more]}] == 0, Join[vars, more]], Solve::svars]]}, Simplify[Sqrt[8 Pi G] {hh[1, 1], hh[2, 2]} /. s /. {hh[__] -> 0}]];
source = Sqrt[8 Pi G] mass hh[1, 1];
{a0, b0} = pull[(quad[0] /. rest) - source]; {am, bm} = pull[(quad[m^2] /. rest) - source];
check["Newton's law: -4 pi G M/k^2, and space bent as much as time", Simplify[{a0, b0} + 4 Pi G mass/p^2] === {0, 0}];
check["with a mass 4/3 as strong at rest, and the same for light", Simplify[{am, am + bm} (p^2 + m^2) - {4/3 a0, a0 + b0} p^2] === {0, 0}];
kap = Sqrt[32 Pi G];
brans = (quad[0] /. rest) + (2/kap s (q . h . q - q . ql tr[h]) + 2 om/kap^2 q . ql s^2 /. rest) - source;
{as, bs} = pull[brans, {s}];
check["Brans and Dicke's field: 1 + 1/(2w + 3) as strong at rest, and nothing for light", Simplify[{as/a0, as + bs - a0 - b0} - {(2 om + 4)/(2 om + 3), 0}] === {0, 0}];
linear = Sum[eta[[b, b]] (Sum[D[gam[[a, b, b]], X[[a]]] - D[gam[[a, b, a]], X[[b]]], {a, 4}]), {b, 4}]/e /. {kk[__] -> 0, x -> 0, y -> 0, z -> 0, t -> 0};
check["R of a faint wave is q^2 h - q_a q_b h^ab, so -s R (2/kappa) is what is put in here", Expand[linear + (q . h . q - q . ql tr[h])] === 0];
check["Exp[-m r]/r is 4 pi/(k^2 + m^2) as waves", Simplify[Integrate[4 Pi Exp[-m r] Sin[p r]/p, {r, 0, Infinity}, Assumptions -> m > 0 && p > 0] - 4 Pi/(p^2 + m^2)] === 0];

(* --- more dimensions, and how far a massive graviton goes --- *)
ball[n_] := If[n < 2, {1, 2}[[n + 1]], 2 Pi ball[n - 2]/n];
check["the volume of a ball in 2 to 6 dimensions", AllTrue[Range[2, 6], ball[#] === RegionMeasure[Ball[ConstantArray[0, #]]] &]];
check["the copies of the graviton up to an energy: as many as that volume says, to 1% for |k| < 60, 30 and 16 in 2, 3 and 4 dimensions",
  AllTrue[{{2, 60}, {3, 30}, {4, 16}}, Function[v, Abs[Sum[SquaresR[v[[1]], j], {j, 0, v[[2]]^2 - 1}]/(ball[v[[1]]] v[[2]]^v[[1]]) - 1] < 0.01]]];
planck = 1.22089*^19; red = planck/Sqrt[8 Pi];
strong[n_, md_] := en /. FindRoot[(en/planck)^2 (1 + ball[n] en^n red^2/md^(n + 2)) == 1, {en, 1.3 md, md, 2 md}];
check["gravity as strong as can be at 1.68, 1.43, 1.31, 1.25 and 1.22 times M_D", Round[Table[strong[n, 10000.]/10000., {n, 2, 6}], 0.01] == {1.68, 1.43, 1.31, 1.25, 1.22}];
powers = a + 2 b + 3 c - 4; (* of the energy, in M^2 m^2 (E/M)^a (E^2/Mm)^b (E^3/Mm^2)^c / E^4 *)
check["with M and E in units of m, no term with one h or two A is larger than the free waves below (m^2 M)^(1/3)",
  Resolve[ForAll[{a, b, c, le, lm}, a >= 0 && b >= 0 && c >= 0 && 2 a + b >= 2 && a + b + c >= 2 && le >= 0 && 3 le <= lm, (2 - a - b - c) lm + powers le <= 0], Reals]];

(* --- MOND --- *)
law[f_] := Simplify[-4 Pi r^2 D[-acc^2/(8 Pi G) f[gg^2/acc^2], gg], gg > 0 && acc > 0 && r > 0];
check["around a round mass MOND's Lagrangian gives Newton's law for F(y) = y, and g^2 = a0 g_N for F(y) = 2/3 y^(3/2)", {law[# &], law[2/3 #^(3/2) &]} === {gg r^2/G, gg^2 r^2/(acc G)}];

(* --- the axion --- *)
tilt = -(mu Cos[f - th/2] + md Cos[f + th/2]);
settled = -(mu + md) Sqrt[1 - 4 mu md/(mu + md)^2 Sin[th/2]^2];
best = Table[Quiet[First[NMinimize[tilt /. {mu -> 2.2, md -> 4.7, th -> v}, f]]] - (settled /. {mu -> 2.2, md -> 4.7, th -> v}), {v, 0., 6., 0.75}];
check["the pion's best place leaves -(mu + md) Sqrt[1 - 4 mu md/(mu + md)^2 Sin[th/2]^2]", Max[Abs[best]] < 10^-7 &&
  Simplify[TrigExpand[settled^2 - (mu + md)^2 + 2 mu md - 2 mu md Cos[th]]] === 0];
check["the axion's mass^2 is mu md/(mu + md)^2 (mpi fpi/fa)^2", Simplify[(D[settled/(mu + md) /. th -> v/fa, {v, 2}] /. v -> 0) - mu md/(mu + md)^2/fa^2, mu > 0 && md > 0] === 0];

(* --- what has no electric charge --- *)
check["a state with T3 + Y = 0 is there exactly if |Y| <= T and T + Y is whole", AllTrue[Tuples[{Range[8], Range[-24, 24]/6}],
  Function[v, With[{top = (v[[1]] - 1)/2}, MemberQ[Range[-top, top], -v[[2]]] === (Abs[v[[2]]] <= top && IntegerQ[top + v[[2]]])]]]];

(* --- ripples --- *)
sq = l/u^4 + mm/u^3 + en0;
grow[d_, s_, pulls_] := u D[u D[d, u], u] + (2 + u D[Log[s], u]/2) u D[d, u] - 3/2 pulls/(u^3 s) d;
check["1 + 3a/2a_eq grows beside light, by substitution", Simplify[grow[1 + 3/2 u mm/l, sq /. en0 -> 0, mm]] === 0];
check["with matter alone of which a share can move: a^p with p = (Sqrt[1 + 24 f] - 1)/4", Simplify[grow[u^((Sqrt[1 + 24 fs] - 1)/4), mm/u^3, fs mm], u > 0] === 0];
both = DSolveValue[u^2 d''[u] + 3/2 u d'[u] == 3/2 d[u], d[u], u];
check["solved for: ripples of free matter grow as a or fade as a^(-3/2)", Simplify[both /. {C[1] -> 1, C[2] -> 0}] === u^(-3/2) && Simplify[both /. {C[1] -> 0, C[2] -> 1}] === u];
hu = Sqrt[mm/u^3 + en0];
check["with empty space besides, H Integrate[1/(a H)^3] grows", Simplify[grow[hu inner[u], hu^2, mm] /. {inner''[u] -> D[1/(u hu)^3, u], inner'[u] -> 1/(u hu)^3}] === 0];
gyr = 977.792/67.36; now = {mm -> 0.3153, l -> 4.184*^-5/0.6736^2}; full = sq /. en0 -> 1 - mm - l /. now;
age[v_] := gyr NIntegrate[1/(u Sqrt[full]), {u, 0, v}];
check["the age: 13.80 billion years, and 371 000 when atoms formed", Abs[age[1] - 13.795] < 0.01 && Abs[10^6 age[1/1090.8] - 371] < 2];
check["the age without light is 2/(3 Sqrt[e]) ArcSinh[Sqrt[e a^3/m]]",
  Simplify[D[2/(3 Sqrt[en0]) ArcSinh[Sqrt[en0 u^3/mm]], u] - 1/(u hu), u > 0 && mm > 0 && en0 > 0] === 0];

(* --- the mesh --- *)
check["the mean of a wave over a ball", Simplify[Integrate[3 v^2 Sinc[p v], {v, 0, 1}, Assumptions -> p > 0] - 3 (Sin[p] - p Cos[p])/p^3] === 0];
check["spreading over two points: (Sin[q]/q)^2", Simplify[FourierTransform[UnitTriangle[v], v, 2 p, FourierParameters -> {1, -1}] - Sinc[p]^2] === 0];
check["sheets in order are pushed by C D psi", Simplify[D[-cc dd psi[v], v] - cc (1/(1 + dd psi'[v]) - 1) (1 + dd psi'[v])] === 0];

If[AllTrue[results, TrueQ], Print["all ", Length[results], " checks passed"], Print["some checks failed"]; Exit[1]]
