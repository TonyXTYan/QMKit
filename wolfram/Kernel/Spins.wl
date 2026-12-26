(* ::Package:: *)

(* Two-level systems, spins of any size, and qubits sent through a pair. *)

(* -- one driven two-level system on the Bloch sphere; state 0 is the north pole -- *)

define[QubitBloch, {"c0", "c1"}, "the Bloch vector of the state c0|0> + c1|1>.", Module[{all = abs2[#c0] + abs2[#c1], w = Conjugate[#c0] #c1},
  If[TrueQ[all == 0], refuse["the zero state has no Bloch vector"]];
  {2 Re[w], 2 Im[w], abs2[#c0] - abs2[#c1]}/all] &]
define[QubitRotate, {"v", "omega", "delta", "phase", "t"},
  "the arrow v after a time t in a drive of strength omega and phase phase, delta off resonance.",
  Module[{w = Sqrt[#omega^2 + #delta^2], axis},
    If[TrueQ[w == 0], #v,
      axis = {#omega Cos[#phase], #omega Sin[#phase], #delta}/w;
      #v Cos[w #t] + Cross[axis, #v] Sin[w #t] + axis (axis . #v) (1 - Cos[w #t])]] &]
define[QubitP1, {"v"}, "the probability of state 1 for the arrow v.", (1 - #v[[3]])/2 &]
define[QubitRabi, {"omega", "delta", "t"}, "the probability of state 1 a time t after starting in state 0.",
  (#omega #t/2 Sinc[Sqrt[#omega^2 + #delta^2] #t/2])^2 &]
define[QubitRamsey, {"omega", "delta", "wait"}, "the probability of state 1 after two pulses of length Pi/(2 omega), wait apart.",
  Module[{w = Sqrt[#omega^2 + #delta^2], half, turn = #delta #wait/2},
    positive[#, "omega"];
    half = w Pi/(4 #omega);
    (2 #omega/w Sin[half] (Cos[turn] Cos[half] - #delta/w Sin[turn] Sin[half]))^2] &]

(* -- a spin j, whose states run from m = j down to -j -- *)

halves[j_] := If[IntegerQ[Round[2 j]] && TrueQ[2 j == Round[2 j]] && 0 <= j <= 200, Round[2 j], refuse["j must be 0, 1/2, 1, ... up to 200, got ", j]]

(* A spin of k halves is k spins of one half, symmetrised: each step adds one more. It stays accurate where the closed sums cancel. *)
grow[{c_, s_}][d_] := Module[{k = Length[d], up, down, next},
  up = Sqrt[Range[N[k], 1, -1]]; down = Reverse[up];
  next = Developer`ToPackedArray[ConstantArray[0., {k + 1, k + 1}]];
  With[{first = ;; -2, last = 2 ;;, a = Transpose[up d]/k, b = Transpose[down d]/k},    (* a and b are turned over, so their rows are d's columns *)
    next[[first, first]] += c Transpose[up a]; next[[last, first]] += s Transpose[up b];
    next[[first, last]] -= s Transpose[down a]; next[[last, last]] += c Transpose[down b]];
  next]
define[SpinMatrices, {"j"}, "the matrices of Jx, Jy and Jz for a spin j, exact for exact input.",
  Module[{n = halves[#j], beside, up, down},
    beside = If[n == 0, {}, Sqrt[Range[n] Range[n, 1, -1]]/2];     (* half of Sqrt[j (j + 1) - m (m + 1)] *)
    If[MachineNumberQ[#j], beside = N[beside]];
    {up, down} = If[n == 0, {{{0}}, {{0}}}, {DiagonalMatrix[beside, 1], DiagonalMatrix[beside, -1]}];
    <|"x" -> up + down, "y" -> I (down - up), "z" -> DiagonalMatrix[If[MachineNumberQ[#j], N, Identity][Range[n/2, -n/2, -1]]]|>] &]
define[SpinRotation, {"j", "angle"}, "the real matrix of e^(-i angle Jy) for a spin j, exact for exact input.",
  Module[{n = halves[#j], j = halves[#j]/2, angle = #angle},
    If[MachineNumberQ[angle] || MachineNumberQ[#j], Nest[grow[{Cos[angle/2], Sin[angle/2]}], {{1.}}, n],
      Table[WignerD[{j, a, b}, -angle], {a, j, -j, -1}, {b, j, -j, -1}]]] &]
define[SpinKernel, {"j", "s" -> 0},
  "the weights that turn the chances of m along a direction into the Wigner function there, or the Husimi function for s = -1 and the P function for s = 1; exact for exact input.",
  Module[{n = halves[#j], j = halves[#j]/2, s = #s, share, line, row, t, down, back},
    If[wrong[s, -1 <= # <= 1 &], refuse["s must lie from -1 to 1, got ", s]];
    If[Not[MachineNumberQ[#j] || MachineNumberQ[s]],
      Table[Sum[(2 k + 1)/(n + 1) ClebschGordan[{j, a}, {k, 0}, {j, a}] ClebschGordan[{j, j}, {k, 0}, {j, j}]^-s, {k, 0, n}], {a, j, -j, -1}],
      (* The k-th multipole along the axis, from its own difference equation in m. From the top inwards it loses no digits; past the middle it
         follows by symmetry. `share` is how much of that multipole a sharp arrow has. *)
      down = Table[N[(n - i) (i + 1)], {i, 0, n}]; back = Table[N[i (n - i + 1)], {i, 0, n}];
      share = 1.;
      Sum[
        t = share Sqrt[(2 k + 1.)/(n + 1)];
        line = {0., t};
        Do[AppendTo[line, ((down[[i]] + back[[i]] - k (k + 1)) line[[-1]] - back[[i]] line[[-2]])/down[[i]]], {i, Quotient[n, 2]}];
        line = Rest[line];
        row = Join[line, (-1)^k Reverse[Take[line, n + 1 - Length[line]]]] Sqrt[(2 k + 1.)/(n + 1)] share^-s;
        share *= Sqrt[N[(n - k)/(n + k + 2)]];
        row, {k, 0, n}]]] &]
define[SpinTwisted, {"n", "angle"}, "the state after e^(-i angle Jz^2) on n spins of one half that all point along x.",
  (within[#, "n", 2, 1000];
    Sqrt[Binomial[#n, Range[0, #n]]/2^#n] Exp[-I #angle (#n/2 - Range[0, #n])^2]) &]
define[SpinTwist, {"n", "angle"}, "the moments of SpinTwisted.", Module[{n = #n, a, b, root, q, mean, least},
  within[#, "n", 2, 1000];
  a = 1 - If[n == 2, 1, Cos[2 #angle]^(n - 2)]; b = 4 Sin[#angle] If[n == 2, 1, Cos[#angle]^(n - 2)];
  root = Sqrt[a^2 + b^2]; q = (n - 1)/4; mean = Cos[#angle]^(n - 1);
  (* 1 + q (a - root), written so that nothing is lost where the two nearly cancel. For two spins it is 1 - |sin|, which vanishes with the mean. *)
  least = Which[n == 2, mean^2/(1 + Abs[Sin[#angle]]), TrueQ[a + root == 0], 1, True, 1 - q b^2/(a + root)];
  <|"mean" -> mean, "least" -> least, "most" -> 1 + q (a + root), "tilt" -> If[TrueQ[root == 0], Pi/4, ArcTan[a, b]/2],
    "wineland" -> If[TrueQ[mean^2 == 0], Infinity, least/mean^2]|>] &]

spinState[state_] := If[VectorQ[state] && 2 <= Length[state] <= 1001, state, refuse["a state is a list of 2 to 1001 numbers"]]
(* Jx, Jy and Jz on n halves; a machine number asks for machine numbers. *)
spinMatrices[n_] := With[{up = DiagonalMatrix[Table[Sqrt[k (n - k + 1)], {k, n}], 1]},
  {(up + Transpose[up])/2, (up - Transpose[up])/(2 I), DiagonalMatrix[n/2 - Range[0, n]]}]
define[SpinEvolve, {"state", "t", "field" -> {0, 0, 0}, "twist" -> {{0, 0, 0}, {0, 0, 0}, {0, 0, 0}}},
  "the state after e^(-I H t) with H = field . J + J . twist . J.",
  Module[{psi = spinState[#state], field = #field, twist = #twist, t = #t, js, h, machine},
    If[Dimensions[field] =!= {3} || Dimensions[twist] =!= {3, 3} || wrong[t, Element[#, Reals] &] || AnyTrue[Flatten[{field, twist}], wrong[#, Element[#, Reals] &] &],
      refuse["field is three finite numbers, twist three rows of three, and t a finite time"]];
    If[Not[TrueQ[twist == Transpose[twist]]], refuse["twist must be symmetric"]];
    machine = Not[FreeQ[{psi, t, field, twist}, _Real | _Complex?InexactNumberQ]];
    js = If[machine, N, Identity][spinMatrices[Length[psi] - 1]];
    h = field . js + Sum[If[twist[[a, b]] === 0, 0, twist[[a, b]] js[[a]] . js[[b]]], {a, 3}, {b, 3}];
    If[machine && Norm[h, Infinity] Abs[t] > 2 10^5, refuse["t is too long: over 100000 radians for the fastest part of the state"]];
    MatrixExp[-I t If[machine, h, Simplify[h]], psi]] &]
define[SpinMoments, {"state"}, "the mean of the spin over j, \"arrow\", and its covariances over n/4, \"spread\", in a state from m = j down to -j.",
  Module[{psi = spinState[#state], n, whole, turned, arrow},
    n = Length[psi] - 1; whole = Sqrt[Total[abs2[psi]]];
    If[TrueQ[whole == 0], refuse["the zero state has no moments"]];
    psi = psi/whole;
    turned = Dot[#, psi] & /@ spinMatrices[n];
    arrow = real[Conjugate[psi] . # & /@ turned];
    (* What is left of J psi across psi: its products are the covariances, with nothing large to cancel. *)
    turned = MapThread[#1 - #2 psi &, {turned, arrow}];
    <|"arrow" -> arrow/(n/2), "spread" -> Table[real[(Conjugate[turned[[a]]] . turned[[b]] + Conjugate[turned[[b]]] . turned[[a]])/2]/(n/4), {a, 3}, {b, 3}]|>] &]
define[SpinSqueezing, {"state"}, "the figures of SpinTwist for any state, and \"fisher\", its quantum Fisher information over that of independent spins.",
  Module[{all = SpinMoments[#state], arrow, v, mean, u, round, a, b, aa, bb, ab, root, least},
    {arrow, v} = {all["arrow"], all["spread"]};
    mean = Sqrt[arrow . arrow];
    u = If[TrueQ[mean > 10^-9], arrow/mean, {1, 0, 0}];
    round = Sqrt[u[[1]]^2 + u[[2]]^2];
    a = If[TrueQ[round > 10^-9], {-u[[2]], u[[1]], 0}/round, {0, 1, 0}];
    b = Cross[u, a];
    {aa, bb, ab} = {a . v . a, b . v . b, a . v . b};
    root = Sqrt[(aa - bb)^2/4 + ab^2];
    least = (aa + bb)/2 - root;
    If[TrueQ[least < 0], least = 0.];
    <|"mean" -> mean, "least" -> least, "most" -> (aa + bb)/2 + root, "tilt" -> If[TrueQ[root == 0], Pi/4, ArcTan[aa - bb, 2 ab]/2],
      "wineland" -> If[TrueQ[mean > 10^-9], least/mean^2, Infinity], "fisher" -> Max[Eigenvalues[v]]|>] &]

(* -- sending a qubit's state; Alice's answers are 0 to 3 -- *)

(* What each answer has done to Bob's arrow: nothing, or half a turn about z, x or y. *)
halfTurns = {{1, 1, 1}, {-1, -1, 1}, {1, -1, -1}, {-1, 1, -1}};
arrow[v_] := If[VectorQ[v] && Length[v] == 3 && Not[TrueQ[v . v > 1 + 10^-9]], v, refuse["a state is an arrow of three numbers, no longer than 1"]]
define[TeleportArrows, {"v", "quality" -> 1}, "Bob's arrow after each of the four answers, one row each, before he does anything.",
  (share[#, "quality"]; With[{p = #, v = arrow[#v]}, p["quality"] v # & /@ halfTurns]) &]
define[TeleportFix, {"v", "answer"}, "what Bob does when he hears the answer: the same half turn again.",
  (within[#, "answer", 0, 3]; halfTurns[[#answer + 1]] arrow[#v]) &]
define[TeleportFidelity, {"quality" -> 1}, "how well the state that arrives matches the one that was sent.", (share[#, "quality"]; (1 + #quality)/2) &]
define[TeleportIntact, {"quality" -> 1, "qubits" -> 1}, "the chance that every one of the pairs does what a perfect one would.",
  (share[#, "quality"]; whole[#, 1, "qubits"]; ((1 + 3 #quality)/4)^#qubits) &]
define[TeleportRegister, {"psi", "answers"}, "what Bob's qubits hold after Alice's answers, one for each qubit of psi, up to a phase of the whole. The same again undoes it.",
  Module[{psi = #psi, answers = #answers, places, digit, one},
    If[Not[VectorQ[answers, MemberQ[{0, 1, 2, 3}, #] &] && answers =!= {}], refuse["answers must be a list of 0, 1, 2 or 3, one for each qubit"]];
    If[Not[VectorQ[psi] && Length[psi] == 2^Length[answers]], refuse["psi must hold 2^", Length[answers], " amplitudes for ", Length[answers], " answers"]];
    places = Range[0, Length[psi] - 1];
    digit[test_] := FromDigits[Boole[test /@ answers], 2];
    one = digit[OddQ];
    (-I)^Count[answers, 3] (-1)^(DigitCount[BitAnd[#, one], 2, 1] & /@ places) psi[[BitXor[places, digit[# > 1 &]] + 1]]] &]
define[TeleportSwap, {"first" -> 1, "second" -> 1}, "how the outer two of two pairs come out along x, y and z, for each answer about the middle two, a row each.",
  (share[#, "first", "second"]; With[{both = #first #second}, both {1, -1, 1} # & /@ halfTurns]) &]
