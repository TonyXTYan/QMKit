#!/usr/bin/env wolframscript
(* The formulas of docs/quantum-fluid.md once more in the Wolfram Language:  wolframscript -file tests/symbolic/fluid.wls

   A second opinion on fluid.py and the proofs in lean/, by other routes where there are any: the equation from its energy, whole statements about
   inequalities from Resolve, the filter from RiccatiSolve, the core's integral from Integrate and the vortex itself from NDSolve. Everything here has a
   second route there, so nothing in QMKit rests on Wolfram, and nothing else needs it. *)

Needs["VariationalMethods`"];
results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_, assume_ : True] := AllTrue[Flatten[{e}], FullSimplify[#, assume] === 0 &];
$Assumptions = Element[{k, w, g, tau, late, dt, phi, a, b, kap, eta, atoms, soft, hb, m, l, as}, PositiveReals];

(* The units, and the equation from its energy. *)
check["atoms squeezed flat push with Sqrt[8 Pi] as/l hbar^2/m",
  zero[4 Pi hb^2 as/m Integrate[PDF[NormalDistribution[0, l/Sqrt[2]], z]^2, {z, -Infinity, Infinity}] - Sqrt[8 Pi] as/l hb^2/m]];
energy = With[{p = f[x, y], q = fb[x, y]}, (D[p, x] D[q, x] + D[p, y] D[q, y])/2 + v[x, y] p q + (p q - 1)^2/2];
check["the energy that `energy` adds up gives the Gross-Pitaevskii equation",
  zero[VariationalMethods`VariationalD[energy, fb[x, y], {x, y}] - (-Laplacian[f[x, y], {x, y}]/2 + (v[x, y] + f[x, y] fb[x, y] - 1) f[x, y])]];

(* A ripple 1 + eps (p + I q) Cos[k x] in a potential eps u Cos[k x]. *)
psi = 1 + eps (p + I q) Cos[k x];
bar = 1 + eps (p - I q) Cos[k x];
move = Simplify[ComplexExpand[ReIm[Simplify[D[-I (-D[psi, x, x]/2 + (eps u Cos[k x] + psi bar - 1) psi), eps]/Cos[k x] /. eps -> 0]]]];
bogo = k Sqrt[1 + k^2/4];
check["sound swings at Bogoliubov's frequency", zero[Sort[Eigenvalues[D[move, {{p, q}}]]] - Sort[{-I bogo, I bogo}]]];
cooled = D[move /. u -> 2 g/k^2 2 move[[1]], {{p, q}}];       (* the loop's potential, from how fast the density 2p changes *)
check["the loop takes 2 Gamma off the trace and leaves the determinant, so waves fade at Gamma", zero[{Tr[cooled] + 2 g, Det[cooled] - bogo^2}]];
fade = DSolveValue[{n''[t] == -w^2 n[t] - 2 g n'[t], n[0] == 1, n'[0] == 0}, n[t], t];
check["a ripple let go", zero[fade - Exp[-g t] (Cos[Sqrt[w^2 - g^2] t] + g/Sqrt[w^2 - g^2] Sin[Sqrt[w^2 - g^2] t]), w > g && t > 0]];

(* An answer that comes late, and a loop that looks every tau and holds its answer. *)
branch = D[(z^2 + w^2 + 2 g z Exp[-z late]) /. z -> I w + g s, g] /. g -> 0;
check["late by T, the loop damps at Gamma Cos[w T]", zero[ComplexExpand[Re[First[s /. Solve[branch == 0, s]]]] + Cos[w late]]];
free = MatrixExp[{{0, 1, 0}, {-w^2, 0, -1}, {0, 0, 0}} tau];    (* the wave, its rate and a steady push *)
look = {{free[[1, 1]] + free[[1, 3]] 2 g/tau, free[[1, 2]], -free[[1, 3]] 2 g/tau},
        {free[[2, 1]] + free[[2, 3]] 2 g/tau, free[[2, 2]], -free[[2, 3]] 2 g/tau}, {1, 0, 0}};
cubic = z^3 + (bite - 2 c) z^2 + z - bite;
check["from look to look: z^3 + (a - 2c) z^2 + z - a",
  zero[Det[z IdentityMatrix[3] - look] - (cubic /. {bite -> 2 g (1 - Cos[w tau])/(w^2 tau), c -> Cos[w tau]})]];
jury = {1 - bite^2 > 0, (cubic /. z -> 1) > 0, -(cubic /. z -> -1) > 0, 1 - bite^2 > Abs[-bite (bite - 2 c) - 1]};    (* for a cubic *)
check["a wave fades exactly if a < c", Resolve[ForAll[{bite, c}, bite > 0 && -1 < c < 1, Equivalent[And @@ jury, bite < c]], Reals]];
check["with a look every 1/2 nothing above k = 2.143 can be cooled",
  Abs[(k /. First[NSolve[k Sqrt[1 + k^2/4]/2 == Pi/2 && k > 0, k, Reals]]) - 2.1433] < 10^-4];

(* The step. *)
one = With[{kick = {{1, 0}, {-dt, 1}}}, kick . RotationMatrix[-phi] . kick];
check["one step on a ripple: determinant 1, trace 2 (Cos[phi] - dt Sin[phi])", zero[{Det[one] - 1, Tr[one] - 2 (Cos[phi] - dt Sin[phi])}]];
check["the ripple keeps its height exactly if phi + 2 ArcTan[dt] < Pi",      (* s is Tan[phi/2] and d is dt, so that is s d < 1 *)
  Resolve[ForAll[{s, d}, s > 0 && d > 0, Equivalent[-2 < 2 ((1 - s^2)/(1 + s^2) - d 2 s/(1 + s^2)) < 2, s d < 1]], Reals]];
check["with points 1 apart a step has to be below 0.2657, and not 1/Pi",
  Abs[(d /. FindRoot[Pi^2 d + 2 ArcTan[d] == Pi, {d, 0.25}]) - 0.26569] < 10^-5];

(* The camera. *)
check["the light heats each atom by kappa hbar^2/(8 Pi b^4 m)",
  zero[hb^2 kap/(2 m) Integrate[Total[Grad[Exp[-(x^2 + y^2)/(2 b^2)]/(2 Pi b^2), {x, y}]^2], {x, -Infinity, Infinity}, {y, -Infinity, Infinity}] - kap hb^2/(8 Pi b^4 m)]];
some = {w -> 0.7, kap -> 0.02, eta -> 0.6, atoms -> 6.4, soft -> 0.8, k -> 0.6};
{kicks, noise, known} = {kap k^4 soft^2, 1/(4 eta kap atoms^2 soft^2), 2 Sqrt[eta] kap atoms k^2 soft^2} /. some;
much = known^2/(Sqrt[w^4 + known^2] + w^2) /. some;
spread = RiccatiSolve[{{{0, -w^2}, {1, 0}} /. some, {{1}, {0}}}, {{{0, 0}, {0, kicks}}, {{noise}}}];
check["the gains of the filter, from RiccatiSolve", Max[Abs[spread[[1]]/noise - {Sqrt[2 much], much}]] < 10^-10];

(* A camera that looks every tau: the gains as `steadyGains` writes them, against DiscreteRiccatiSolve. *)
gains[w0_, t0_, g0_] := Module[{c0 = Cos[w0 t0], s0 = Sin[w0 t0], m0, e0, h0, r0},
  m0 = (g0 t0 s0/w0/2)^2; e0 = (m0 - s0^2 + Sqrt[s0^4 + 2 m0 (1 + c0^2) + m0^2])/2; h0 = Sqrt[1 + e0]; r0 = h0 - Sqrt[e0];
  {1 - r0^2, 2 r0 c0 w0 e0/(s0 h0)}];
found[w0_, t0_, g0_] := Module[{fly = {{Cos[w0 t0], Sin[w0 t0]/w0}, {-w0 Sin[w0 t0], Cos[w0 t0]}}, before},
  before = DiscreteRiccatiSolve[{Transpose[fly], {{1}, {0}}}, {fly . DiagonalMatrix[{0, (g0 t0)^2}] . Transpose[fly], {{1}}}];
  before[[1]]/(before[[1, 1]] + 1)];
check["the gains for looks at intervals, from DiscreteRiccatiSolve",
  AllTrue[{{0.7, 0.5, 0.3}, {1.9, 1., 40.}, {2.6, 1.1, 5.}, {0.3, 1.7, 200.}}, Max[Abs[found @@ # - gains @@ #]] < 10^-8 &]];

(* Spectra at any wave number: the mean of khat_a khat_b Exp[I k.x] over the directions of k. *)
check["the mean over the directions of k is (J0 - J2)/2 along x and (J0 + J2)/2 across it",
  zero[{Integrate[Cos[q]^2 Cos[k Cos[q]], {q, 0, Pi}]/Pi - (BesselJ[0, k] - BesselJ[2, k])/2, Integrate[Sin[q]^2 Cos[k Cos[q]], {q, 0, Pi}]/Pi - (BesselJ[0, k] + BesselJ[2, k])/2}]];

(* A vortex. *)
tail = a/2 (BesselI[0, k a/2] BesselK[1, k a/2] - BesselI[1, k a/2] BesselK[0, k a/2]);
core = Integrate[(1 - r/Sqrt[r^2 + a^2]) BesselJ[1, k r], {r, 0, Infinity}, Assumptions -> k > 0 && a > 0];
check["the integral of a core is a/2 (I0 K1 - I1 K0) at k a/2",
  AllTrue[{3/10, 1, 4}, Abs[N[1/k - core /. {k -> #, a -> 6/5}, 30] - N[tail /. {k -> #, a -> 6/5}, 30]] < 10^-20 &]];
check["1/k for long waves and 1/(a k^2) for short ones", {Limit[k tail, k -> 0, Direction -> "FromAbove"], Limit[a k^2 tail, k -> Infinity]} === {1, 1}];
far[start_?NumericQ] := Module[{up = False},
  NDSolve[{h''[r] + h'[r]/r - h[r]/r^2 + 2 (1 - h[r]^2) h[r] == 0, h[1/1000] == start/1000, h'[1/1000] == start,
    WhenEvent[h[r] > 1, up = True; "StopIntegration"], WhenEvent[h'[r] < 0, "StopIntegration"]}, h, {r, 1/1000, 12}]; up];
slope = First[Nest[With[{mid = Mean[#]}, If[far[mid], {First[#], mid}, {mid, Last[#]}]] &, {0.5, 1.2}, 22]];
check["the density in a vortex climbs with the slope 0.8249", Abs[slope - 0.8249] < 2 10^-4];

Print[Count[results, True], " of ", Length[results], " passed"];
Exit[If[And @@ results, 0, 1]]
