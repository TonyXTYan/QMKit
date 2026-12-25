#!/usr/bin/env wolframscript
(* What docs/hofstadter.md states, once more in the Wolfram Language:
     wolframscript -file tests/symbolic/hofstadter.wls
   A second opinion on hofstadter.py. Nothing in QMKit rests on Wolfram. J, a and hbar are 1. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_] := AllTrue[Flatten[{e}], FullSimplify[#] === 0 &];
$Assumptions = Element[{kx, ky, alpha, y, y0, u, v}, Reals];

right[h_] := Exp[2 Pi I alpha h];
check["a way round one square against the clock gathers -2 Pi alpha", zero[right[y] Conjugate[right[y + 1]] - Exp[-2 Pi I alpha]]];
check["a row's own energy is -2 Cos[kx - 2 Pi alpha y]", zero[-(right[y] Exp[-I kx] + Conjugate[right[y]] Exp[I kx]) + 2 Cos[kx - 2 Pi alpha y]]];

harper[p_, q_] := Sum[SparseArray[{{m, m} -> -2 Cos[kx - 2 Pi (m - 1) p/q]}, {q, q}] +
    SparseArray[{{m, Mod[m, q] + 1} -> -Exp[I ky]}, {q, q}] + SparseArray[{{Mod[m, q] + 1, m} -> -Exp[-I ky]}, {q, q}], {m, q}];
constant[p_, q_] := Det[en IdentityMatrix[q] - harper[p, q]] - (Det[en IdentityMatrix[q] - harper[p, q]] /. {kx -> 0, ky -> 0});
Do[check["at " <> ToString[f[[1]]] <> "/" <> ToString[f[[2]]] <> " the momenta enter as the constant -2 Cos[q kx] - 2 Cos[q ky], up to its sign",
  zero[constant @@ f - (2 Cos[f[[2]] kx] + 2 Cos[f[[2]] ky] - 4)] || zero[constant @@ f + (2 Cos[f[[2]] kx] + 2 Cos[f[[2]] ky] - 4)]], {f, {{1, 2}, {1, 3}, {1, 4}}}];
check["at 1/2 the energies are +-2 Sqrt[Cos[kx]^2 + Cos[ky]^2]", zero[Det[en IdentityMatrix[2] - harper[1, 2]] - (en^2 - 4 Cos[kx]^2 - 4 Cos[ky]^2)]];

check["the gap above band p at p/q has the Chern number 1, for every q up to 40",
  AllTrue[Flatten[Table[If[CoprimeQ[p, q], {{p, q}}, {}], {q, 3, 40}, {p, 1, Quotient[q - 1, 2]}], 2],
    Function[f, Select[Range[-Quotient[f[[2]] - 1, 2], Quotient[f[[2]] - 1, 2]], Mod[f[[1]] (1 - #), f[[2]]] == 0 &] === {1}]]];

phase = u + 2 Pi alpha (y0 u + u v/2);
check["in the bulk the start does not depend on the gauge", zero[{D[phase, u] - 2 Pi alpha (y0 + v) - (1 - Pi alpha v), D[phase, v] - Pi alpha u}]];
check["in a weak field a turn takes 1/(2 alpha)", zero[2 Pi/((D[-2 Cos[k], {k, 2}] /. k -> 0) 2 Pi alpha) - 1/(2 alpha)]];

If[AllTrue[results, TrueQ], Print["all checks passed"], Print["some checks failed"]; Exit[1]]
