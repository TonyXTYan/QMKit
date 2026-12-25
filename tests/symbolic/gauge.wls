#!/usr/bin/env wolframscript
(* What docs/gauge.md states, a third way, in the Wolfram Language:
     wolframscript -file tests/symbolic/gauge.wls
   js/gauge.js goes by Weyl's formula and Casimir operators, gauge.py by Freudenthal's recursion. Here the states of SU(n) are Gelfand and Tsetlin's
   patterns, those of Spin(10) are five signs, and a generator is any diagonal one, with letters for its entries. Nothing in QMKit rests on Wolfram. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
data = Import[FileNameJoin[{DirectoryName[$InputFileName], "..", "reference", "gauge.json"}], "RawJSON"];

(* --- states of SU(n): rows of numbers, each between two neighbours of the row above --- *)
below[row_] := Tuples[Range @@@ Transpose[{Rest[row], Most[row]}]];
patterns[top_] := If[Length[top] == 1, {{top}}, Join @@ (Function[r, Prepend[#, top] & /@ patterns[r]] /@ below[top])];
rowOf[labels_] := Append[Reverse[Accumulate[Reverse[labels]]], 0];
content[pattern_] := Reverse[Differences[Append[Total /@ pattern, 0]]] (-1);  (* how often each of the n indices comes *)
eigen[labels_, x_] := (content[#] . x) & /@ patterns[rowOf[labels]];
letters[k_, s_] := With[{v = Table[s[i], {i, k - 1}]}, Append[v, -Total[v]]];  (* traceless *)
rankOf[g_] := ToExpression[StringTake[g, {4, -2}]];

su = Select[data["representations"], StringStartsQ[#[[1]], "SU("] &];
check["SU(n): states, T and A of " <> ToString[Length[su]] <> " representations, for every diagonal generator",
  AllTrue[su, Function[r, Module[{n = rankOf[r[[1]]], x, e},
    x = letters[n, s]; e = eigen[r[[2]], x];
    Length[e] === r[[3]] && Expand[Total[e^2] - 2 ToExpression[r[[4]]] Total[x^2]] === 0 &&
      Expand[Total[e^3] - ToExpression[r[[5]]] Total[x^3]] === 0]]]];

(* --- Spin(10): 16 is every choice of five signs with an even number of minuses --- *)
z = Array[w, 5];
sixteen = (# . z/2) & /@ Select[Tuples[{1, -1}, 5], Times @@ # == 1 &];
check["Spin(10): the 16 has no cube at all, and T = 2 where the 10 has 1", Expand[Total[sixteen^3]] === 0 && Expand[Total[sixteen^2] - 2 Total[Join[z, -z]^2]] === 0];
(* colour on the first three, weak on the last two, and Y = T3R + (B - L)/2 *)
hyper = Sort[(# /. Thread[z -> {-2/3, -2/3, -2/3, 1, 1}/2]) & /@ (2 sixteen)];
check["its hypercharges are those of one generation and a neutrino that feels nothing",
  Sort[hyper] === Sort[Join[Table[1/6, 6], Table[-2/3, 3], Table[1/3, 3], Table[-1/2, 2], {1, 0}]] || Sort[-hyper] === Sort[Join[Table[1/6, 6], Table[-2/3, 3], Table[1/3, 3], Table[-1/2, 2], {1, 0}]]];

(* --- whole theories, for every diagonal generator of the whole group at once --- *)
named = <|"SU(2)" -> <|"1" -> {0}, "2" -> {1}, "3" -> {2}, "4" -> {3}|>, "SU(3)" -> <|"1" -> {0, 0}, "3" -> {1, 0}, "3bar" -> {0, 1}, "8" -> {1, 1}|>,
   "SU(4)" -> <|"1" -> {0, 0, 0}, "4" -> {1, 0, 0}, "4bar" -> {0, 0, 1}, "6" -> {0, 1, 0}, "10" -> {2, 0, 0}, "10bar" -> {0, 0, 2}, "15" -> {1, 0, 1}|>,
   "SU(5)" -> <|"1" -> {0, 0, 0, 0}, "5" -> {1, 0, 0, 0}, "5bar" -> {0, 0, 0, 1}, "10" -> {0, 1, 0, 0}, "15" -> {2, 0, 0, 0}, "24" -> {1, 0, 0, 1}|>|>;
number[v_] := If[StringQ[v], ToExpression[v], v];
one[k_, "U(1)", spec_] := {number[Lookup[spec, k, 0]] y[k]};
one[k_, "SO(10)", spec_] := If[Lookup[spec, k, "1"] === "16", sixteen, {0}];
one[k_, g_, spec_] := eigen[named[g][Lookup[spec, k, "1"]], letters[rankOf[g], x[k]]];
states[group_, spec_] := If[Lookup[spec, "hand", "left"] === "right", -1, 1] Total /@ Tuples[KeyValueMap[one[#1, #2, spec] &, group]];
sum[group_, fields_, f_] := Total[(Lookup[#, "copies", 1] If[TrueQ[Lookup[#, "real", False]], 1/2, 1] Total[f[states[group, #]]]) & /@ Values[fields]];
square["U(1)", k_, scale_] := y[k]^2/scale;
square["SO(10)", k_, _] := Total[z^2];
square[g_, k_, _] := 2 Total[letters[rankOf[g], x[k]]^2] /2;
adjoint["U(1)"] = 0; adjoint["SO(10)"] = 8; adjoint[g_] := rankOf[g];
Do[If[FreeQ[Values[c["theory", "group"]], "E6"], Module[{t = c["theory"], want = c["want"], group, linear, cube, two, twoS, only, witten, fine},
   group = t["group"];
   linear = Expand[sum[group, t["fermions"], Identity]]; cube = Expand[sum[group, t["fermions"], #^3 &]];
   two = Expand[sum[group, t["fermions"], #^2 &]]; twoS = Expand[sum[group, t["scalars"], #^2 &]];
   only[e_, k_] := If[group[k] === "SO(10)", e, e /. {x[j_][_] /; j =!= k -> 0, y[j_] /; j =!= k -> 0}];
   witten = AllTrue[Keys[Select[group, # === "SU(2)" &]], EvenQ[Simplify[only[two, #]/square["SU(2)", #, 1]]] &];
   fine = AllTrue[Normal[Lookup[want, "b", <||>]], Function[r, Module[{k = r[[1]], g = group[r[[1]]]},
      (* tr X² over all states is 2T times the sum of squares for SU(n), T of that for SO(n), q² for a U(1) *)
      Simplify[-11/3 adjoint[g] + (2/3 only[two, k] + 1/3 only[twoS, k])/(square[g, k, number[Lookup[Lookup[want, "scales", <||>], k, 1]]] If[MemberQ[{"U(1)"}, g], 1, 2]) - number[r[[2]]]] === 0]]];
   check[t["name"] <> ": " <> If[want["free"], "free", "anomalous"] <> " for every generator, and b", ((linear === 0 && cube === 0 && witten) === want["free"]) && fine]]], {c, data["theories"]}];

(* --- one loop --- *)
part[h_] := -(-1)^(2 h) SeriesCoefficient[v/Sinh[v] Exp[2 h v], {v, 0, 2}];
check["-11/3, 2/3 and 1/3 from the energy of empty space in a magnetic field", {part[1] + part[-1], part[1/2] + part[-1/2], 2 part[0]} === {-11/3, 2/3, 1/3}];
solved = DSolveValue[{g'[l] == b g[l]^3/(16 Pi^2), g[0] == g0}, g[l], l, Assumptions -> g0 > 0];
check["the only solution of dg/dl = b g^3/16Pi^2 has 1/alpha straight in l, falling by b/2Pi",
  FullSimplify[4 Pi/solved^2 - (4 Pi/g0^2 - b l/(2 Pi)), g0 > 0 && l > 0] === 0];
check["three couplings meet exactly if (a2 - a3)(b1 - b2) = (a1 - a2)(b2 - b3), for b1, b2 and b3 all different",
  Reduce[Resolve[Exists[l, a1 - b1 l == a2 - b2 l == a3 - b3 l], Reals] && b1 != b2 && b2 != b3, Reals] ===
   Reduce[(a2 - a3) (b1 - b2) == (a1 - a2) (b2 - b3) && b1 != b2 && b2 != b3, Reals] ||
  Resolve[ForAll[{a1, a2, a3, b1, b2, b3}, b1 != b2 && b2 != b3, Equivalent[Exists[l, a1 - b1 l == a2 - b2 l == a3 - b3 l], (a2 - a3) (b1 - b2) == (a1 - a2) (b2 - b3)]], Reals]];

If[AllTrue[results, TrueQ], Print["all checks passed"], Print["some checks failed"]; Exit[1]]
