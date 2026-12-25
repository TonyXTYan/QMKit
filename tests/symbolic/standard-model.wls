#!/usr/bin/env wolframscript
(* The formulas of the Standard Model lab once more in the Wolfram Language:
     wolframscript -file tests/symbolic/standard-model.wls

   A second opinion on standard-model.py, by other routes where there are any. Nothing in QMKit rests on Wolfram. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
zero[e_] := AllTrue[Flatten[{e}], FullSimplify[#] === 0 &];

check["Gell-Mann-Nishijima for u, d, e and nu",
  zero[{1/2 + (1/3)/2 - 2/3, -1/2 + (1/3)/2 + 1/3, -1/2 + (-1)/2 + 1, 1/2 + (-1)/2}]];
check["a QED vertex cancels Q, B and L", zero[{q + (-q), b + (-b), l + (-l)}]];
check["s + t + u = 4 m^2",
  Module[{p = Sqrt[s/4 - m^2]},
    zero[s + (2 m^2 - s/2 + 2 p^2 c) + (2 m^2 - s/2 - 2 p^2 c) - 4 m^2]]];
check["massless QED integrates to 4 Pi alpha^2 / 3s",
  zero[2 Pi Integrate[(alpha^2/(4 s)) (1 + c^2), {c, -1, 1}] - 4 Pi alpha^2/(3 s)]];
check["Bhabha at 90 degrees is (9/4) alpha^2/s",
  Module[{tm = -s/2, um = -s/2, m2},
    m2 = 2 (4 Pi alpha)^2 ((s^2 + um^2)/tm^2 + (tm^2 + um^2)/s^2 + (2 um^2)/(s tm));
    zero[m2/(64 Pi^2 s) - (9/4) alpha^2/s]]];
check["Klein-Nishina tends to Thomson",
  zero[(1/2) (1 + 1 - (1 - Cos[theta]^2)) - (1 + Cos[theta]^2)/2]];
check["Schwinger leftover integral is 1/2", zero[Integrate[x, {x, 0, 1}] - 1/2]];
check["Uehling moment is 1/30", zero[Integrate[x^2 (1 - x)^2, {x, 0, 1}] - 1/30]];
check["a tree has no loop, and one extra line on a connected diagram makes one",
  zero[{(2 - 1) - 2 + 1, 2 - 2 + 1 - 1}]];

If[AllTrue[results, TrueQ], Print[Length[results], " checks"], Exit[1]]
