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
define[SpinRotation, {"j", "angle"}, "the real matrix of e^(-i angle Jy) for a spin j, exact for exact input.",
  Module[{n = halves[#j], j = halves[#j]/2, angle = #angle},
    If[MachineNumberQ[angle] || MachineNumberQ[#j], Nest[grow[{Cos[angle/2], Sin[angle/2]}], {{1.}}, n],
      Table[WignerD[{j, a, b}, -angle], {a, j, -j, -1}, {b, j, -j, -1}]]] &]
define[SpinKernel, {"j"}, "the weights that turn the chances of m along a direction into the Wigner function there, exact for exact input.",
  Module[{n = halves[#j], j = halves[#j]/2, m, p, v},
    If[Not[MachineNumberQ[#j]],
      Table[Sum[(2 k + 1)/(n + 1) ClebschGordan[{j, a}, {k, 0}, {j, a}], {k, 0, n}], {a, j, -j, -1}],
      (* The polynomials in m that are orthonormal over its values, each made from the one before and cleaned twice. *)
      m = N[Range[j, -j, -1]];
      p = {ConstantArray[1/Sqrt[n + 1.], n + 1]};
      Do[v = m Last[p]; Do[v -= (p . v) . p, 2]; AppendTo[p, v/Norm[v]], n];
      Sqrt[(2 Range[0, n] + 1.)/(n + 1)] . p]] &]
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

(* -- sending a qubit's state; Alice's answers are 0 to 3 -- *)

(* What each answer has done to Bob's arrow: nothing, or half a turn about z, x or y. *)
halfTurns = {{1, 1, 1}, {-1, -1, 1}, {1, -1, -1}, {-1, 1, -1}};
arrow[v_] := If[VectorQ[v] && Length[v] == 3 && Not[TrueQ[v . v > 1 + 10^-9]], v, refuse["a state is an arrow of three numbers, no longer than 1"]]
define[TeleportArrows, {"v", "quality" -> 1}, "Bob's arrow after each of the four answers, one row each, before he does anything.",
  (share[#, "quality"]; With[{p = #, v = arrow[#v]}, p["quality"] v # & /@ halfTurns]) &]
define[TeleportFix, {"v", "answer"}, "what Bob does when he hears the answer: the same half turn again.",
  (within[#, "answer", 0, 3]; halfTurns[[#answer + 1]] arrow[#v]) &]
define[TeleportFidelity, {"quality" -> 1}, "how well the state that arrives matches the one that was sent.", (share[#, "quality"]; (1 + #quality)/2) &]
