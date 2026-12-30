(* ::Package:: *)

(* Small systems of any kind: Hermitian matrices, density matrices with loss, number states, and an atom in a cavity. Exact numbers and symbols
   go through the formulas; machine numbers through the methods of the other implementations. *)

numeric[a_] := ArrayQ[a, _, NumericQ]
inexact[a__] := AnyTrue[Flatten[{a}], InexactNumberQ[#] || (NumericQ[#] && Precision[#] < Infinity) &]
squareMatrix[a_, name_, size_: All] := Which[
  Not[MatrixQ[a]] || Dimensions[a][[1]] =!= Dimensions[a][[2]], refuse[name, " must be a square matrix"],
  size =!= All && Length[a] =!= size, refuse[name, " must have ", size, " rows, got ", Length[a]],
  True, Normal[a]]
(* A matrix with symbols in it is taken at its word. *)
hermitian[a_, name_] := With[{m = squareMatrix[a, name]}, Which[
  Not[numeric[m]], m,
  TrueQ[N[Max[Abs[m - ConjugateTranspose[m]]]] > 10^-10 N[Max[Abs[m]]]], refuse[name, " must be Hermitian"],
  inexact[m], (m + ConjugateTranspose[m])/2,
  True, m]]
amplitudes[psi_, name_, size_: All] := Which[
  Not[VectorQ[psi]] || psi === {}, refuse[name, " must be a list of amplitudes"],
  size =!= All && Length[psi] =!= size, refuse[name, " must have ", size, " amplitudes, got ", Length[psi]],
  TrueQ[Total[Abs[psi]^2] == 0], refuse[name, " must not be zero"],
  True, Normal[psi]]
inOrder[times_] := If[ListQ[times] && (Not[VectorQ[times, NumericQ]] || (OrderedQ[N[times]] && Min[times, 0] >= 0)), times,
  refuse["times must be a list of times from 0 on that never go back"]]

(* -- Hermitian matrices -- *)

(* Lowest first, one vector to a row, each with the first of its largest entries real and positive. *)
leading[row_] := With[{size = N[Abs[row]]}, With[{lead = row[[First[FirstPosition[size, s_ /; s > (1 - 10^-6) Max[size]]]]]}, row Conjugate[lead]/Abs[lead]]]
spectrum[h_] := Module[{w, v},
  {w, v} = Eigensystem[h];
  {w, v} = With[{o = Ordering[N[Re[w]]]}, {w[[o]], v[[o]]}];
  If[inexact[h], w = Re[w], v = Quiet[Orthogonalize[v], N::meprec]];
  (* Exact eigenvectors come in any length, and those of equal eigenvalues at any angle. *)
  If[Not[inexact[h]], v = Join @@ (Orthogonalize /@ TakeList[v, Length /@ Split[w, PossibleZeroQ[#1 - #2] &]])];
  {w, leading /@ v}]
define[MatrixEigh, {"H"}, "the eigenvalues of a Hermitian matrix, lowest first, and the matrix that has the eigenvectors as its columns.",
  Module[{h = hermitian[#H, "H"], w, v},
    If[Not[numeric[h]], refuse["H must hold numbers"]];
    {w, v} = spectrum[h];
    <|"values" -> w, "vectors" -> Transpose[v]|>] &]
define[MatrixEvolve, {"H", "psi", "t", "hbar" -> 1}, "the state psi after a time t under H, or after each of a list of times.",
  Module[{h = hermitian[#H, "H"], hbar = #hbar, psi},
    psi = amplitudes[#psi, "psi", Length[h]]; positive[#, "hbar"];
    over[MatrixExp[-I h #/hbar] . psi &, #t]] &]
define[MatrixKron, {"A", "B"}, "the product of two systems, the second one's index running fastest.",
  KroneckerProduct[squareMatrix[#A, "A"], squareMatrix[#B, "B"]] &]

(* -- density matrices; parts of a system count from 1 here -- *)

define[DensityPure, {"psi"}, "the density matrix of a state.", KroneckerProduct[amplitudes[#psi, "psi"], Conjugate[#psi]] &]
(* Where the states stand, with those of the kept parts down and those of the others across. *)
places[size_, dims_, keep_] := Module[{d = Flatten[{dims}], k = Flatten[{keep}], order},
  If[Not[VectorQ[d, IntegerQ[#] && # > 0 &]] || Times @@ d =!= size, refuse["dims ", d, " do not make ", size, " states"]];
  If[k === {} || Not[DuplicateFreeQ[k]] || Not[SubsetQ[Range[Length[d]], k]], refuse["keep must name parts from 1 to ", Length[d], ", each once, got ", k]];
  order = Join[k, Complement[Range[Length[d]], k]];
  ArrayReshape[Transpose[ArrayReshape[Range[size], d], Ordering[order]], {Times @@ d[[k]], size/Times @@ d[[k]]}]]
define[DensityReduce, {"psi", "dims", "keep"}, "the density matrix of the parts keep of a state whose parts have dims states each.",
  With[{psi = amplitudes[#psi, "psi"]}, With[{table = Map[psi[[#]] &, places[Length[psi], #dims, #keep]]}, table . ConjugateTranspose[table]]] &]
define[DensityPartialTrace, {"rho", "dims", "keep"}, "the density matrix of the parts keep of a system whose parts have dims states each.",
  With[{rho = squareMatrix[#rho, "rho"]}, Total[rho[[#, #]] & /@ Transpose[places[Length[rho], #dims, #keep]]]] &]
define[DensityExpect, {"rho", "A"}, "the mean of A in a density matrix, or in a state.", With[{a = squareMatrix[#A, "A"]},
  If[VectorQ[#rho], Conjugate[amplitudes[#rho, "rho", Length[a]]] . a . #rho, Tr[squareMatrix[#rho, "rho", Length[a]] . a]]] &]
unitTrace[rho_] := With[{r = hermitian[rho, "rho"]}, If[wrong[Re[Tr[r]], # > 0 &], refuse["rho must have a positive trace"], r/Tr[r]]]
define[DensityPurity, {"rho"}, "the purity of a density matrix.", Total[Abs[unitTrace[#rho]]^2, 2] &]
define[DensityEntropy, {"rho", "base" -> 2}, "the entropy of a density matrix, in bits unless base says otherwise.", Module[{p},
  If[wrong[#base, # > 0 && # != 1 &], refuse["base must be positive and not 1, got ", #base]];
  p = DeleteCases[Eigenvalues[unitTrace[#rho]], _?(TrueQ[# <= 0] &)];
  Abs[Total[p Log[#base, p]]]] &]
define[DensityConcurrence, {"psi"}, "the concurrence of a pure state of two qubits.",
  With[{psi = amplitudes[#psi, "psi", 4]}, 2 Abs[psi[[1]] psi[[4]] - psi[[2]] psi[[3]]]/Total[Abs[psi]^2]] &]

(* -- loss, heat and single runs: d rho/dt = G rho + rho G* + the sum of L rho L*, with G = -i H/hbar - (sum of L* L)/2 -- *)

(* The conjugate of a matrix. Symbols stand for real numbers here, and for positive ones under a root. *)
bar[a_] := Map[If[NumericQ[#], Conjugate[#], # /. Complex[x_, y_] :> Complex[x, -y]] &, Normal[a], {2}]
generator[p_] := Module[{h = hermitian[p["H"], "H"], jumps, loss, middle = 0, widest},
  positive[p, "hbar"];
  If[Not[ListQ[p["jumps"]]], refuse["jumps must be a list of matrices"]];
  jumps = squareMatrix[#, "each jump", Length[h]] & /@ p["jumps"];
  loss = Total[Append[Transpose[bar[#]] . # & /@ jumps, 0 h]];
  widest[a_] := Max[Total[Abs[a], {2}]];
  <|"n" -> Length[h], "jumps" -> jumps, "loss" -> loss, "machine" -> numeric[h] && numeric[jumps], "G" -> -I h/p["hbar"] - loss/2,
    If[numeric[h] && numeric[jumps],
      middle = N[Mean[MinMax[Re[Diagonal[h]]]]];
      (* The middle of H is taken out: it changes no density matrix, and this shortens the series. *)
      With[{less = N[h] - middle IdentityMatrix[Length[h]]},
        {"shift" -> middle/N[p["hbar"]], "size" -> widest[less]/N[p["hbar"]] + widest[N[loss]]/2,
         "act" -> (N[-I less/p["hbar"] - loss/2]), "kicks" -> N[jumps]}], {}]|>]
(* As a matrix on the entries of rho, row by row. *)
superoperator[gen_] := With[{one = IdentityMatrix[gen["n"], SparseArray]},
  KroneckerProduct[SparseArray[gen["G"]], one] + KroneckerProduct[one, SparseArray[bar[gen["G"]]]] +
    Total[KroneckerProduct[SparseArray[#], SparseArray[bar[#]]] & /@ gen["jumps"]]]
startOf[rho_, gen_] := If[VectorQ[rho], KroneckerProduct[amplitudes[rho, "rho", gen["n"]], Conjugate[rho]], squareMatrix[rho, "rho", gen["n"]]]

(* The terms (t act)^k v/k! until they no longer count; a step's exponent stays below 3, so that no digits cancel. *)
terms[act_, v_, t_] := Module[{all = {v}, total = v, most = 0., small = 0},
  While[small < 2,
    AppendTo[all, act[Last[all]] t/Length[all]]; total += Last[all];
    most = Max[most, Abs[total]];
    small = If[Max[Abs[Last[all]]] <= 10^-17 most, small + 1, 0]];
  all]
flow[gen_, rho_, t_] := With[{steps = Ceiling[2 gen["size"] t/3], g = gen["act"], kicks = gen["kicks"]},
  Nest[Total[terms[g . # + # . ConjugateTranspose[g] + Total[Function[k, k . # . ConjugateTranspose[k]] /@ kicks] &, #, t/steps]] &, rho, steps]]
define[LindbladEvolve, {"H", "jumps", "rho", "times", "hbar" -> 1}, "the density matrix at each of the times, from rho at 0, which may also be a state.",
  Module[{gen = generator[#], rho, times = inOrder[#times], all},
    rho = startOf[#rho, gen];
    If[gen["machine"] && numeric[rho] && VectorQ[times, NumericQ] && inexact[#H, #jumps, rho, times, #hbar],
      rho = N[rho]; Rest[FoldList[flow[gen, #1, #2] &, rho, Differences[Prepend[N[times], 0.]]]],
      all = superoperator[gen];
      Partition[MatrixExp[Normal[all] #] . Flatten[rho], gen["n"]] & /@ times]] &]
defineObject[LindbladStepper, {"H", "jumps", "dt", "hbar" -> 1}, "steps of a fixed length of the same equation.", (positive[#, "dt"]; Append[#, "gen" -> generator[#]]) &]
member[LindbladStepper, "step", {"rho", "steps" -> 1}, (whole[#, 0, "steps"]; known[#, "dt"];
  If[Not[#gen["machine"]], refuse["a stepper needs numbers in H and in the jumps"]];
  flow[#gen, N[startOf[#rho, #gen]], N[#dt #steps]]) &]
define[LindbladSteady, {"H", "jumps", "hbar" -> 1}, "the density matrix that no longer changes. A formula with symbols holds where nothing in it vanishes.",
  Module[{gen = generator[#], n, all, back, less, size, wave, x, no},
    n = gen["n"]; all = superoperator[gen];
    no[] := refuse["there is more than one steady state"];
    If[Not[gen["machine"] && inexact[#H, #jumps, #hbar]],
      x = NullSpace[Normal[all]];
      If[Length[x] != 1, no[]];
      Simplify[Partition[First[x], n]/Tr[Partition[First[x], n]]],
      If[n == 1, Return[{{1.}}, Module]];
      If[gen["size"] == 0, no[]];
      (* eps/(eps - L) on rho is the mean of rho(t) over a very long time. It is taken of two starts, which must come to the same.
         Two starts can be alike in just what a system keeps, so the steady states are counted too: each makes det(eps - L) smaller in step with eps.
         What fades at a rate r adds Log[r + eps] to its logarithm, nearly straight in eps, and three eps a tenth of each other take that out. *)
      less[e_] := 2.*^-10 e IdentityMatrix[n^2, SparseArray] - N[all]/gen["size"];
      back = Quiet[LinearSolve[less[1]], LinearSolve::luc];
      (* Shares Sqrt[1], Sqrt[2], ... against even ones: no set of the states but all of them has the same chance in both, as Sqrt[p] of the
         largest prime p up to n comes in once and nothing cancels it. *)
      wave = Exp[I (Range[n] - 1.)^2];
      x = Transpose[{Flatten[DiagonalMatrix[Sqrt[N[Range[n]]]]], Flatten[KroneckerProduct[wave, Conjugate[wave]]]}];
      Do[x = Quiet[back[x], LinearSolve::luc]; x = Transpose[Transpose[x]/Total[x[[;; ;; n + 1]]]];
        If[Max[Abs[x[[All, 1]] - x[[All, 2]]]] < 10^-13, Break[]], 20];
      If[Not[TrueQ[Max[Abs[x[[All, 1]] - x[[All, 2]]]] < 10^-9]], no[]];
      size = Total[Log[Abs[Diagonal[Last[QRDecomposition[Normal[less[#]]]]]]]] & /@ {1/20, 1/200, 1/2000};
      If[Not[TrueQ[size . {-1, 11, -10}/(9 Log[10]) < 1.9]], no[]];
      x = Partition[x[[All, 1]], n];
      (x + ConjugateTranspose[x])/2]] &]
drawn[random_] := With[{v = random[]}, If[TrueQ[0 <= v < 1], v, refuse["random must give numbers from 0 up to but not 1, got ", v]]]
define[LindbladTrajectory, {"H", "jumps", "psi", "times", "random", "hbar" -> 1},
  "a single run: a state for each of the times, and when each click came and which jump it was, counted from 1. random[] gives numbers from 0 to 1, as RandomReal does.",
  Module[{gen = generator[#], psi, now = 0., random = #random, clicks = {}, least, states, span, all, there, lo, hi, after, sums, pick, which},
    psi = Normalize[N[amplitudes[#psi, "psi", gen["n"]]]];
    If[Not[gen["machine"] && numeric[psi] && VectorQ[#times, NumericQ]], refuse["a run needs numbers"]];
    least = drawn[random];
    states = Function[t,
      While[now < t,
        span = If[gen["size"] > 0, Min[t - now, 3/gen["size"]], t - now];
        all = terms[gen["act"] . # &, psi, span];
        there[s_] := If[s == 1., Total[all], s^Range[0., Length[all] - 1] . all];
        If[Total[Abs[there[1.]]^2] <= least,
          {lo, hi} = {0., 1.};
          While[lo < (lo + hi)/2 < hi && hi - lo > 2.^-53, If[Total[Abs[there[(lo + hi)/2]]^2] > least, lo = (lo + hi)/2, hi = (lo + hi)/2]];
          after = # . there[hi] & /@ gen["kicks"];
          sums = Accumulate[Total[Abs[#]^2] & /@ after];
          If[sums =!= {} && Last[sums] > 0,    (* or it was round-off that made the norm fall *)
            pick = drawn[random] Last[sums];
            which = LengthWhile[sums, # <= pick &] + 1;
            psi = Normalize[after[[which]]]; now += hi span;
            AppendTo[clicks, <|"t" -> now, "jump" -> which|>];
            least = drawn[random];
            Continue[]]];
        psi = If[least == 0, Normalize, Identity][there[1.]];    (* with 0 drawn no click ever comes, and the norm would fall until nothing is left *)
        now = If[span == t - now, t, now + span]];
      Normalize[psi] Exp[-I gen["shift"] t]] /@ N[inOrder[#times]];
    <|"states" -> states, "clicks" -> clicks|>] &]

(* -- a system that is watched all the time: d rho = (evolve) dt + the sum of Sqrt[eta] (L rho + rho L* - <L + L*> rho) dW -- *)

(* Without the last term the equation is linear in rho, with B rho = Sqrt[eta] (L rho + rho L* ) in front of the record's dY. A step is then E^(D dt/2) E^(B Y) E^(D dt/2)
   with D the generator less half the sum of B^2, and each of the three keeps a density matrix positive, and a pure state pure where nothing is missed. *)
(* The middle c = Tr[L]/n of a jump tells nothing: L - c with I hbar (Conjugate[c] L - c L* )/2 more in H moves the same states, and adds 2 Sqrt[eta] Re[c] to the record.
   So it is taken out first, or the likelihoods would cancel only after the digits are gone. *)
listOf[None, _, size_] := ConstantArray[0., size]
listOf[v_, name_, size_] := With[{all = Flatten[{v}]}, If[Length[all] == size && VectorQ[all, realQ], N[all], refuse[name, " must hold ", size, " finite numbers, got ", v]]]
defineObject[LindbladMonitor, {"H", "jumps", "dt", "efficiency" -> 1, "drives" -> {}, "hbar" -> 1},
  "steps of a system whose jumps are watched all the time. efficiency is the share that the detectors see, for all or for each; the strengths of the drives can be set anew at each step.",
  Module[{p = #, gen = generator[#], n, eta, act, kicks, drives, seen, back, middles, bare},
    positive[p, "dt"]; known[p, "dt"]; n = gen["n"];
    If[Not[gen["machine"]], refuse["a monitor needs numbers in H and in the jumps"]];
    middles = Tr[#]/n & /@ gen["kicks"]; bare = MapThread[#1 - #2 IdentityMatrix[n] &, {gen["kicks"], middles}];
    gen = generator[<|"H" -> N[p["H"]] + Total[Append[MapThread[I p["hbar"]/2. (Conjugate[#2] #1 - #2 ConjugateTranspose[#1]) &, {bare, middles}], 0. gen["act"]]],
      "jumps" -> bare, "hbar" -> p["hbar"]|>];
    eta = listOf[If[ListQ[p["efficiency"]], p["efficiency"], ConstantArray[p["efficiency"], Length[gen["jumps"]]]], "efficiency", Length[gen["jumps"]]];
    If[Not[AllTrue[eta, 0 <= # <= 1 &]], refuse["efficiency must lie in [0, 1], got ", p["efficiency"]]];
    act = gen["act"]; kicks = MapThread[Sqrt[#1] #2 &, {eta, gen["kicks"]}];
    drives = Function[d, With[{m = hermitian[squareMatrix[d, "each drive", n], "each drive"]}, If[numeric[m], N[-I m/p["hbar"]], refuse["each drive must hold numbers"]]]] /@ p["drives"];
    seen = # + ConjugateTranspose[#] & /@ kicks;
    back[c_] := ConjugateTranspose[act] . c + c . act + Total[Append[ConjugateTranspose[#] . c . # & /@ gen["kicks"], 0. act]];
    Join[p, <|"gen" -> <|"n" -> n, "eta" -> eta, "apart" -> 2 Sqrt[eta] Re[middles], "kicks" -> kicks, "pushes" -> drives, "missed" -> Pick[MapThread[Sqrt[1 - #1] #2 &, {eta, gen["kicks"]}], # < 1 & /@ eta],
      "act" -> act - Total[Append[# . # & /@ kicks, 0. act]]/2, "size" -> gen["size"] + Total[Max[Total[Abs[# . #], {2}]] & /@ kicks]/2, "turn" -> Exp[-I gen["shift"] N[p["dt"]]],
      "seen" -> seen, "mean" -> (# + p["dt"]/2. back[#] & /@ seen), "push" -> Table[p["dt"]/2. (c . f - f . c), {c, seen}, {f, drives}],
      "joint" -> Table[(seen[[j]] . kicks[[k]] + ConjugateTranspose[kicks[[k]]] . seen[[j]] + seen[[k]] . kicks[[j]] + ConjugateTranspose[kicks[[j]]] . seen[[k]])/2,
        {j, Length[kicks]}, {k, Length[kicks]}]|>|>]] &]
overAll[rho_, problem_] := With[{all = If[VectorQ[rho], Norm[rho], Re[Tr[rho]]]}, If[TrueQ[0 < all < Infinity], rho/all, refuse[problem]]]
(* A state stays one where all is seen. *)
beginWith[p_, rho_] := overAll[N[If[VectorQ[rho] && p["missed"] === {}, amplitudes[rho, "rho", p["n"]], startOf[rho, p]]], "rho must have a positive trace"]
(* The exponential in short pieces, the state made whole after each: it may stay near 1 where its likelihood leaves the range of numbers. move[t] is one piece. *)
wholeAlong[move_, size_, v_, t_] := With[{steps = Ceiling[size Abs[t]/3]},
  If[Not[TrueQ[steps <= 10^6]], refuse["the step is too long for what is measured or driven"]];
  If[steps == 0, v, With[{one = move[t/steps]}, Nest[overAll[one[#], "this record cannot come from this state"] &, v, steps]]]]
afterRecord[p_, start_, record_, drive_] := Module[{rho = start, half, act, size, on, there, kick, by, between},
  act = p["act"] + Total[Append[drive p["pushes"], 0. p["act"]]];
  size = p["size"] + Total[Append[Abs[drive] (Max[Total[Abs[#], {2}]] & /@ p["pushes"]), 0.]];
  by[m_][t_] := With[{e = MatrixExp[t m]}, If[VectorQ[start], e . # &, e . # . ConjugateTranspose[e] &]];
  between[t_] := Total[terms[act . # + # . ConjugateTranspose[act] + Total[Function[k, k . # . ConjugateTranspose[k]] /@ p["missed"]] &, #, t]] &;
  half[v_] := wholeAlong[If[p["missed"] === {}, by[act], between], 2 size, v, N[p["dt"]]/2];
  kick[v_, {k_, y_}] := wholeAlong[by[p["kicks"][[k]]], 2 Max[Total[Abs[p["kicks"][[k]]], {2}]], v, y];
  rho = half[rho];
  on = Flatten[Position[p["eta"], _?(# > 0 &), {1}]];
  there = {#, record[[#]] N[p["dt"]]/2} & /@ Drop[on, -Min[1, Length[on]]];     (* there and back, so that the order of the jumps makes no first-order difference *)
  rho = half[Fold[kick, rho, Join[there, {#, record[[#]] N[p["dt"]]} & /@ Take[on, -Min[1, Length[on]]], Reverse[there]]]];
  rho If[VectorQ[rho], p["turn"], 1]]
member[LindbladMonitor, "follow", {"rho", "record", "drive" -> None},
  With[{p = Join[#, #gen]}, afterRecord[p, beginWith[p, p["rho"]], listOf[p["record"], "record", Length[p["kicks"]]] - p["apart"], listOf[p["drive"], "drive", Length[p["pushes"]]]]] &]
member[LindbladMonitor, "step", {"rho", "noise", "drive" -> None}, Module[{p = Join[#, #gen], rho, noise, drive, of, now, on, record},
  noise = listOf[p["noise"], "noise", Length[p["kicks"]]]; drive = listOf[p["drive"], "drive", Length[p["pushes"]]];
  rho = beginWith[p, p["rho"]];
  of[a_] := Re[If[VectorQ[rho], Conjugate[rho] . a . rho, Total[rho Transpose[a], 2]]];
  now = of /@ p["seen"]; on = Boole[# > 0 & /@ p["eta"]];
  record = Table[on[[j]] (of[p["mean"][[j]]] + drive . (of /@ p["push"][[j]])
      + (noise[[j]] + p["dt"]/2 Sum[on[[k]] noise[[k]] (of[p["joint"][[j, k]]] - now[[j]] now[[k]]), {k, Length[now]}])/Sqrt[N[p["dt"]]]), {j, Length[now]}];
  <|"state" -> afterRecord[p, rho, record, drive], "record" -> record + p["apart"]|>] &]

(* -- number states: they count from 0, and of several modes the last runs fastest -- *)

lowering[size_] := If[size == 1, {{0}}, DiagonalMatrix[Sqrt[Range[size - 1]], 1]]
define[FockLower, {"size"}, "the matrix that takes a quantum away, on the states 0 to size - 1. Its transpose adds one.", (whole[#, 1, "size"]; lowering[#size]) &]
define[FockBeatWeight, {"mean_a", "mean_b", "joint"}, "the symmetrised beat weight of distinct modes given the two mean occupations and their joint number moment.",
  wideProducts[Module[{a = #["mean_a"], b = #["mean_b"], j = #["joint"], w},
    nonnegative[#, "mean_a", "mean_b", "joint"];
    If[AnyTrue[{a, b, j}, BooleanQ], refuse["the number moments must be real"]];
    If[TrueQ[(a == 0 || b == 0) && j != 0], refuse["an empty mode requires a zero joint moment"]];
    w = j + (a + b)/2;
    <|"weight" -> w, "intensity" -> w + 1/4, "offset" -> 1/4|>] &]]
define[FockPoisson, {"mean", "n"}, "the chance to count n quanta where there are mean on average.", Module[{mean = #mean},
  nonnegative[#, "mean"];
  over[Function[n, whole[<|"n" -> n|>, 0, "n"]; Which[
    TrueQ[mean == 0], If[n == 0, 1, 0],
    MachineNumberQ[mean], Exp[n Log[mean] - mean - LogGamma[n + 1.]],
    True, Exp[-mean] mean^n/n!]], #n]] &]
define[FockCoherent, {"alpha", "size"}, "the amplitudes of a coherent state on the states 0 to size - 1 as they are, and the share lost beyond them.",
  (whole[#, 1, "size"];
    With[{alpha = #alpha, mean = abs2[#alpha], n = Range[0, #size - 1]}, <|
      "psi" -> Which[TrueQ[alpha == 0], Boole[Thread[n == 0]],
        MachineNumberQ[N[alpha]] && inexact[alpha], Exp[n Log[Abs[alpha]] - mean/2 - LogGamma[n + 1.]/2] Exp[I n Arg[alpha]],
        True, Exp[-mean/2] alpha^n/Sqrt[n!]],
      "lost" -> If[TrueQ[mean == 0], 0, GammaRegularized[#size, 0, mean]]|>]) &]
modeSizes[sizes_] := If[sizes =!= {} && VectorQ[Flatten[{sizes}], IntegerQ[#] && # > 0 &], Flatten[{sizes}], refuse["sizes must be positive whole numbers, got ", sizes]]
define[FockModes, {"sizes"}, "the matrix that takes a quantum away from each mode, on the states of all of them.", With[{sizes = modeSizes[#sizes]},
  Table[KroneckerProduct[IdentityMatrix[Times @@ sizes[[;; j - 1]]], lowering[sizes[[j]]], IdentityMatrix[Times @@ sizes[[j + 1 ;;]]]], {j, Length[sizes]}]] &]
define[FockBeamSplitter, {"psi", "sizes", "theta", "phase" -> 0},
  "the state of two modes of so many states each after they have mixed, and the weight lost to states beyond sizes.",
  Module[{sizes = modeSizes[#sizes], first, second, psi, out, lost = 0, d = {{1.}}, theta = #theta, phase = #phase, machine, turn, n, fits, mixed},
    If[Length[sizes] != 2 || Total[sizes] > 402, refuse["sizes must be those of two modes, for at most 400 quanta together, got ", sizes]];
    {first, second} = sizes;
    psi = Partition[amplitudes[#psi, "psi", first second], second];
    machine = inexact[psi, theta, phase] && numeric[{theta, phase}];
    out = 0 psi;
    (* Two modes that hold a number of quanta are a spin of half that, with m half the difference, and the mixing turns it about an axis across z. *)
    Do[
      If[machine && total > 0, d = grow[{Cos[theta], Sin[theta]}][d]];
      n = Range[0, total];                                         (* the quanta in the second mode *)
      fits = Select[n, # < second && total - # < first &];
      If[Not[AllTrue[fits, TrueQ[psi[[total - # + 1, # + 1]] == 0] &]],
        If[Not[machine], d = SpinRotation[total/2, 2 theta]];
        turn = Exp[I (phase + Pi/2) n];
        mixed = Conjugate[turn] (d[[All, fits + 1]] . (turn[[fits + 1]] (psi[[total - # + 1, # + 1]] & /@ fits)));
        Do[out[[total - k + 1, k + 1]] = mixed[[k + 1]], {k, fits}];
        lost += Total[Abs[mixed[[Complement[n, fits] + 1]]]^2]],
      {total, 0, first + second - 2}];
    <|"psi" -> Flatten[out], "lost" -> lost|>] &]
define[FockFermions, {"modes"}, "the matrix that takes a fermion out of each mode, with a minus for every fermion in a mode before it.",
  (within[#, "modes", 1, 8]; With[{m = #modes}, Table[KroneckerProduct @@ Append[Table[Which[k < j, {{1, 0}, {0, -1}}, k == j, {{0, 1}, {0, 0}}, True, IdentityMatrix[2]], {k, m}], {{1}}], {j, m}]]) &]

(* -- an atom of two levels in a cavity -- *)

defineObject[CavityJaynesCummings, {"g", "delta" -> 0, "hbar" -> 1}, "an atom coupled to one mode with strength g, with the light delta above the atom.",
  (positive[#, "g", "hbar"]; #) &]
member[CavityJaynesCummings, "rabi", {"n"}, (whole[#, 0, "n"]; Sqrt[#delta^2 + 4 #g^2 (#n + 1)]) &]
member[CavityJaynesCummings, "levels", {"n"}, #hbar #self["rabi", #n]/2 {-1, 1} &]
member[CavityJaynesCummings, "excited", {"amplitudes", "t"}, Module[{weight = abs2 /@ amplitudes[#amplitudes, "amplitudes"], strong, square},
  strong = 4 #g^2 Range[Length[weight]]; square = #delta^2 + strong;
  over[Function[t, Total[weight (1 - strong/square Sin[Sqrt[square] t/2]^2)]], #t]] &]
