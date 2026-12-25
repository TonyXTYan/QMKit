#!/usr/bin/env wolframscript
(* The formulas of docs/hofstadter.md once more in the Wolfram Language:
     wolframscript -file tests/symbolic/hofstadter.wls
   A second opinion on hofstadter.py, by the same closed forms. Nothing in QMKit rests on Wolfram. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_] := AllTrue[Flatten[{e}], FullSimplify[#] === 0 &];
$Assumptions = Element[{kx, ky, alpha, y}, Reals];

hop = Exp[-I 2 Pi alpha y];
check["the hop back is the conjugate", zero[hop Exp[I 2 Pi alpha y] - 1]];
check["reversing the flux conjugates the hop", zero[Conjugate[hop] - Exp[-I 2 Pi (-alpha) y]]];

H = {{-2 Cos[kx], -1 - Exp[-2 I ky]}, {-1 - Exp[2 I ky], 2 Cos[kx]}};
check["the half-flux matrix is Hermitian", H == ConjugateTranspose[H]];
check["half flux: E^2 = 4 (Cos[kx]^2 + Cos[ky]^2)",
  zero[CharacteristicPolynomial[H, lam] - (lam^2 - 4 (Cos[kx]^2 + Cos[ky]^2))]];
check["and |E| reaches 2 Sqrt[2]",
  zero[(2 Sqrt[Cos[kx]^2 + Cos[ky]^2] /. {kx -> 0, ky -> 0}) - 2 Sqrt[2]]];

check["Hellmann-Feynman slope of the on-site term",
  zero[D[-2 Cos[kx - 2 Pi alpha y], kx] - 2 Sin[kx - 2 Pi alpha y]]];

check["gap labels 1/4, 1/3, 1/6, 2/5 and 33/100",
  And[1 == 4*0 + 1*1, 1 == 3*0 + 1*1, 1 == 6*0 + 1*1, 1 == 5*1 + 2*(-2), 1 == 100*1 + 33*(-3)]];

If[AllTrue[results, TrueQ], Print["all checks passed"], Print["some checks failed"]; Exit[1]]
