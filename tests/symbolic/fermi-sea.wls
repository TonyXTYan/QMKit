#!/usr/bin/env wolframscript
(* The formulas of docs/fermi-sea.md once more in the Wolfram Language:  wolframscript -file tests/symbolic/fermi-sea.wls

   A second opinion on fermi-sea.py and the proofs in lean/, by other routes where there are any: its own polylogarithms and sums, partitions that it counts itself,
   and inequalities from Resolve. Everything here has a second route there, so nothing in QMKit rests on Wolfram, and nothing else needs it. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_, assume_ : True] := AllTrue[Flatten[{e}], FullSimplify[#, assume] === 0 &];

(* One level. *)
check["the mean numbers from their weights", zero[{Sum[n Exp[-n x], {n, 0, 1}]/Sum[Exp[-n x], {n, 0, 1}] - 1/(Exp[x] + 1),
  Sum[n Exp[-n x], {n, 0, Infinity}]/Sum[Exp[-n x], {n, 0, Infinity}] - 1/(Exp[x] - 1)}, x > 0]];
check["a fermion's is below e^-x and a boson's above it, by less than e^-x/(1 - e^-x) of it",
  Resolve[ForAll[r, 0 < r < 1, 0 < 1 - 1/(1 + r) < r/(1 - r) && 0 < 1/(1 - r) - 1 <= r/(1 - r)], Reals]];

(* Atoms on a line. *)
check["bosons on a line are partitions into at most n parts, fermions are those into n distinct ones less the staircase",
  AllTrue[Range[5], Function[n, Table[Length[IntegerPartitions[e, n]], {e, 0, 14}] ===
    Table[Count[IntegerPartitions[e + n (n - 1)/2 + n, {n}], p_ /; DuplicateFreeQ[p]], {e, 0, 14}] ===
    CoefficientList[Series[Product[1/(1 - q^k), {k, n}], {q, 0, 14}], q]]]];

(* The integrals of Fermi and Dirac. *)
check["they are polylogarithms", AllTrue[{2, 3, 4}, Function[s, AllTrue[{-3, 1/2, 6}, Function[u,
  Abs[NIntegrate[x^(s - 1) Exp[u - x]/(1 + Exp[u - x]), {x, 0, Max[u, 0], Infinity}, WorkingPrecision -> 25]/(s - 1)! + PolyLog[s, -Exp[N[u, 25]]]] < 10^-12]]]]];
check["-Li(-z) = Li(z) - 2^(1 - s) Li(z^2)", AllTrue[{2, 3, 4}, Function[s, Series[PolyLog[s, -z] + PolyLog[s, z] - 2^(1 - s) PolyLog[s, z^2], {z, 0, 30}] === SeriesData[z, 0, {}, 31, 31, 1]]]];
inverted = {Function[u, Pi^2/6 + u^2/2], Function[u, u (Pi^2/6 + u^2/6)], Function[u, 7/10 (Pi^2/6)^2 + u^2/2 (Pi^2/6 + u^2/12)]};
check["what F(u) and F(-u) add up to, order by order", AllTrue[{1, 2, 3}, Function[i, AllTrue[{1/3, 2, 9}, Function[u,
  Abs[N[-PolyLog[i + 1, -Exp[u]] + (-1)^i PolyLog[i + 1, -Exp[-u]] - inverted[[i]][u], 30]] < 10^-25]]]]];

(* A trapped gas. *)
check["levels below n, one by one", zero[Sum[(k + 1) (k + 2)/2, {k, 0, n}] - (n + 1) (n + 2) (n + 3)/6]];
check["E_F, and 3/4 of it for each atom", zero[{Integrate[e^2/2, {e, 0, ef}] - ef^3/6, Integrate[e^3/2, {e, 0, ef}]/(ef^3/6) - 3 ef/4}, ef > 0]];
check["a gas alone holds Pi^2/8", zero[Integrate[4 Pi r^2 (1 - r^2)^(3/2), {r, 0, 1}] - Pi^2/8]];
check["condensation at 0.518 of the Fermi temperature", Abs[N[(6 Zeta[3])^(-1/3)] - 0.518] < 0.0005];

(* Two gases that touch, with wave numbers for the densities of fermions: k^3 = 6 Pi^2 n. The unit of energy is hb^2/2 mf. *)
positive = mf > 0 && mb > 0 && abb > 0 && abf > 0 && k > 0 && nf > 0 && nb > 0;
ubb = 8 Pi abb mf/mb; ubf = 4 Pi abf (mf + mb)/mb;
f[nf_, nb_] := 3/5 (6 Pi^2)^(2/3) nf^(5/3) + ubb nb^2/2 + ubf nf nb;
star = 2 Pi mf mb/(mf + mb)^2 abb/abf^2;
curved = Det[D[f[nf, nb], {{nf, nb}, 2}]] /. nf -> k^3/(6 Pi^2);
check["the energy curves up just as long as k < k*", zero[curved - (4 Pi^2 ubb/k - ubf^2), positive] && zero[(4 Pi^2 ubb/k - ubf^2) /. k -> star, positive]
  && Simplify[D[curved, k] < 0, positive]];
alone[e_, n_] := n D[e, n] - e;
beside = nb /. Last[Solve[alone[f[0, nb], nb] == (alone[f[nf, 0], nf] /. nf -> k^3/(6 Pi^2)), nb]];
check["the two alone lie side by side from 15/8 k* on", zero[(ubf Abs[beside]/k^2 /. k -> 15/8 star) - 1, positive]];
check["for lithium-6 and potassium-41, a > 1.15 Sqrt[abb/k]", Abs[Sqrt[15/8 2 Pi mf mb/(mf + mb)^2] - 1.15 /. {mf -> 6.0151, mb -> 40.9618}] < 0.005];
g[n1_, n2_] := 3/5 (6 Pi^2)^(2/3) (n1^(5/3) + n2^(5/3)) + 8 Pi a n1 n2;
check["two spin states of one density: up to k a = Pi/2", zero[(Det[D[g[n1, n2], {{n1, n2}, 2}]] /. {n1 -> k^3/(6 Pi^2), n2 -> k^3/(6 Pi^2)}) /. a -> Pi/(2 k), k > 0]];
check["their contact is 2 k a/(3 Pi) of the Fermi energy for each atom", zero[(g[n, n]/(2 n) /. n -> k^3/(6 Pi^2))/k^2 - (3/5 + 2 k a/(3 Pi)), k > 0]];
check["the next term is 0.52 k a of that", Abs[N[4 (11 - 2 Log[2])/(35 Pi^2)/(2/(3 Pi))] - 0.52] < 0.006];
check["pairs form at 0.28 E^(-Pi/2 k a)", Abs[N[Exp[EulerGamma]/Pi (2/E)^(7/3)] - 0.28] < 0.005];

(* The way up of the cubic k^2 - 2 k^3/(3 top) by a formula, as the lab takes it. *)
root[c_, top_] := top (1/2 - Sin[ArcSin[1 - 2 c]/3]);
check["the formula solves the cubic", zero[(root[c, 1]^2 - 2/3 root[c, 1]^3 /. c -> (1 - Sin[3 s])/2) - (1 - Sin[3 s])/6, -Pi/6 <= s <= Pi/6]];

Print[Count[results, True], " passed, ", Count[results, False], " failed"];
If[! AllTrue[results, TrueQ], Exit[1]];
