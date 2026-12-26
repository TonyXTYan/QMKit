#!/usr/bin/env wolframscript
(* Teleporting a register and swapping entanglement once more in the Wolfram Language:  wolframscript -file tests/symbolic/teleport.wls

   A second opinion on teleport.py and the proofs in lean/. Everything here has a second route there, so nothing in QMKit rests on Wolfram, and nothing else needs it. *)

results = {};
check[what_, ok_] := (AppendTo[results, TrueQ[ok]]; Print[If[TrueQ[ok], "ok      ", "FAILED  "], what]);
$Assumptions = Element[{q, r}, Reals] && 0 <= q <= 1 && 0 <= r <= 1;
same[a_, b_] := AllTrue[Flatten[{FullSimplify[a - b]}], # === 0 &];

turns = {IdentityMatrix[2], PauliMatrix[3], PauliMatrix[1], PauliMatrix[2]};
bell = {{1, 0, 0, 1}, {1, 0, 0, -1}, {0, 1, 1, 0}, {0, 1, -1, 0}}/Sqrt[2];
phase = {1, 1, 1, -I};
worn[state_, x_] := x KroneckerProduct[state, state] + (1 - x) IdentityMatrix[4]/4;

(* A register of three qubits, sent one by one: the first goes, and Bob's copy joins at the end. *)
psi = Array[c, 8, 0];
send[now_, answer_] := Flatten[Transpose[ArrayReshape[now, {2, 4}]] . ArrayReshape[bell[[answer]], {2, 2}]]/Sqrt[2];
register[state_, told_] := With[{places = Range[0, Length[state] - 1], digits = FromDigits[Boole[#], 2] &},
  (-I)^Count[told, 4] (-1)^(DigitCount[BitAnd[#, digits[EvenQ[told]]], 2, 1] & /@ places) state[[BitXor[places, digits[# > 2 & /@ told]] + 1]]];
lists = Tuples[Range[4], 3];
check["three qubits in any state arrive, and `register` is what they have become, for all 64 lists of answers",
  AllTrue[lists, Expand[Fold[send, psi, #] - Times @@ phase[[#]]/8 register[psi, #]] === ConstantArray[0, 8] &]];
check["`register` is a half turn for each qubit", AllTrue[lists, Expand[register[psi, #] - KroneckerProduct @@ turns[[#]] . psi] === ConstantArray[0, 8] &]];
check["and undoes itself", AllTrue[lists, Expand[register[register[psi, #], #] - psi] === ConstantArray[0, 8] &]];
check["the mean over all answers is an even mixture",
  Expand[Total[With[{v = register[psi, #], w = register[Array[d, 8, 0], #] /. Complex[x_, y_] :> Complex[x, -y]}, KroneckerProduct[v, w]] & /@ lists]/64 - psi . Array[d, 8, 0] IdentityMatrix[8]/8] === ConstantArray[0, {8, 8}]];

(* Two worn pairs, and the middle two. *)
both = KroneckerProduct[worn[bell[[1]], q], worn[bell[[1]], r]];
look[v_] := KroneckerProduct[IdentityMatrix[2], {v}, IdentityMatrix[2]];
left = look[#] . both . Transpose[look[#]] & /@ bell;
alike[rho_] := Tr[rho . KroneckerProduct[#, #]] & /@ (PauliMatrix /@ {1, 2, 3});
check["each answer has the chance 1/4 and leaves the outer two in the state it names, worn by q r", same[left, worn[#, q r]/4 & /@ bell]];
check["`swap`", same[4 (alike /@ left), q r {{1, -1, 1}, {-1, 1, 1}, {1, 1, -1}, {-1, -1, -1}}]];
check["all runs in one heap show nothing", same[Total[left], IdentityMatrix[4]/4]];
check["looked at one by one, only z is left",
  same[4 (alike[look[#] . both . Transpose[look[#]]] & /@ IdentityMatrix[4]), {{0, 0, q r}, {0, 0, -q r}, {0, 0, -q r}, {0, 0, q r}}]];
part = ArrayReshape[Transpose[ArrayReshape[worn[bell[[1]], q], {2, 2, 2, 2}], {1, 4, 3, 2}], {4, 4}];
check["a worn pair is entangled exactly above 1/3", TrueQ[Reduce[Min[Eigenvalues[part]] < 0 && 0 <= q <= 1, q, Reals] === (1/3 < q <= 1)]];
check["two arrows of their own bring the three to half the sum of their squares at most, which is 1", TrueQ[Resolve[ForAll[{u, v}, Abs[u v] <= (u^2 + v^2)/2], Reals]]];
check["`intact` for one pair", same[bell[[1]] . worn[bell[[1]], q] . bell[[1]], (1 + 3 q)/4]];

Print[Count[results, True], " of ", Length[results], " passed"];
If[AllTrue[results, TrueQ], Exit[0], Exit[1]];
