(* ::Package:: *)

(* A few levels whose matrix changes, in time or along any other line. Numerical. *)

(* -i[a, b], Hermitian if both are. *)
swap[a_, b_] := With[{c = a . b}, -I (c - ConjugateTranspose[c])]
(* The Hermitian O for which e^(-i O) is the step, to sixth order in d and to fourth (Magnus; Blanes, Casas, Oteo and Ros 2009). *)
magnus[{first_, middle_, last_}, d_] := Module[{a = d middle, b = Sqrt[15.] d/3 (last - first), c = 10. d/3 (last - 2 middle + first), ab, mean},
  ab = swap[a, b]; mean = a + c/12;
  {mean + swap[-20 a - c + ab, b - swap[a, 2 c + ab]/60]/240, mean - ab/12}]
(* e^(-i O) psi as a power series, summed until its terms no longer count. *)
turned[o_, psi_] := Module[{middle = Mean[MinMax[Re[Diagonal[o]]]], less, parts},
  less = -I (o - middle IdentityMatrix[Length[o]]);
  parts = Max[1, Ceiling[Max[Total[Abs[less], {2}]]/3]];
  Exp[-I middle] Nest[Total[terms[less . # &, #, 1./parts]] &, psi, parts]]
matrixAt[f_, v_, size_: All] := With[{h = f[v]},
  If[Not[MatrixQ[h, NumericQ]], refuse["H must give a matrix of numbers"]];
  If[size =!= All && Length[h] =!= size, refuse["H must have ", size, " rows, got ", Length[h]]];
  N[hermitian[h, "H"]]]

define[LevelsEvolve, {"H", "psi", "times", "hbar" -> 1, "start" -> 0, "step" -> None},
  "the state at each of the times, from psi at start, for a function H[t] that gives a small matrix. The steps choose their own length, at most step.",
  Module[{f = #H, psi, now, d, most, span, h, fine, rough, off, change, size, hbar = N[#hbar], from = #start, until, cut},
    positive[#, "hbar"]; If[#step =!= None, positive[#, "step"]];
    If[Not[VectorQ[Append[#times, #start], NumericQ] && OrderedQ[N[Prepend[#times, #start]]]], refuse["times must be a list of times from the start on that never go back"]];
    psi = N[amplitudes[#psi, "psi"]]; size = Norm[psi];
    span = If[#times === {}, 0., N[Last[#times] - #start]];
    If[#step =!= None && N[span + #step] - span == 0, refuse["step is too short to count beside the time from the start to the last of the times"]];
    most = d = If[#step === None, span/100, N[#step]];
    Function[time,
      (* The way to each time counts from the one before, because a short step added to a large time would be rounded, or lost. *)
      now = 0.; until = N[time - from];
      While[now < until,
        h = Min[d, until - now]; cut = h == until - now;
        {fine, rough} = magnus[matrixAt[f, N[from] + (now + h #), Length[psi]] & /@ (0.5 + Sqrt[0.15] {-1, 0, 1}), h/hbar];
        off = Norm[(fine - rough) . psi]/size;
        change = If[off > 0, Clip[0.9 (10.^-10/off)^0.2, {0.2, 4.}], 4.];
        If[off > 10^-10 && h > 10^-13 span, d = h change; Continue[]];
        psi = turned[fine, psi];
        now = If[cut, until, now + h];
        (* A step cut short by the time asked for says nothing about the next, unless it was too long already. *)
        If[Not[cut] || change < 1, d = Min[most, h change]]];
      from = time; psi] /@ #times] &]

(* The levels at a new place, each put where the state goes on that it holds most of, and whether nothing is left in doubt: that no two have
   changed places, and each is clearly the same. Equal ones, no further apart than near, are mixed until they fit. A level is a value, and a state is a row here. *)
closeBy = 10.^-9;
lineUp[{was_, old_}, {now_, new_}, near_] := Module[{n = Length[now], groups, shares, takes, clear = 1., best, at, values, states, v},
  groups = Split[Range[n], now[[#2]] - now[[#1]] <= near &];
  shares = Table[Total[Abs[Conjugate[new[[group]]] . old[[line]]]^2], {group, groups}, {line, n}];
  takes = ConstantArray[{}, Length[groups]];
  Do[
    best = Max[shares]; at = First[Position[shares, best, {2}]];
    clear = Min[clear, best];
    AppendTo[takes[[at[[1]]]], at[[2]]];
    shares[[All, at[[2]]]] = -1.;
    If[Length[takes[[at[[1]]]]] == Length[groups[[at[[1]]]]], shares[[at[[1]]]] = ConstantArray[-1., n]], n];
  values = ConstantArray[0., n]; states = ConstantArray[0. I, {n, n}];
  Do[With[{group = groups[[g]], lines = Sort[takes[[g]]]},
    Do[
      values[[lines[[i]]]] = now[[group[[i]]]];
      v = (Conjugate[new[[group]]] . old[[lines[[i]]]]) . new[[group]];
      Do[v -= (Conjugate[states[[other]]] . v) states[[other]], {other, lines[[;; i - 1]]}];
      states[[lines[[i]]]] = Normalize[v], {i, Length[lines]}]], {g, Length[groups]}];
  {{values, states}, clear >= 0.75 && AllTrue[Subsets[Range[n], {2}],
    With[{x = Subtract @@ was[[#]], y = Subtract @@ values[[#]]}, x y >= 0 || Abs[x] <= near || Abs[y] <= near] &]}]

define[LevelsFollow, {"H", "values"},
  "the levels and states of H[v] at each of the values, where a level keeps its place in the list and its state its phase. Two of them cross only where they meet.",
  Module[{at, go, places, here, out},
    at[v_] := spectrum[matrixAt[#H, v]];
    If[Not[VectorQ[#values, NumericQ]] || #values === {}, refuse["values must be a list of numbers, one at least"]];
    places = N[#values];
    (* The places still ahead, the nearest first. H may jump, and only numbers with none between them end the search then. *)
    go[start_, first_, b_, there_, near_] := Module[{a = start, from = first, ahead = {{b, there}}, next, sure, middle},
      While[ahead =!= {},
        {next, sure} = lineUp[from, ahead[[1, 2]], near];
        middle = Quiet[(a + ahead[[1, 1]])/2, General::munfl];
        If[sure || Not[Min[a, ahead[[1, 1]]] < middle < Max[a, ahead[[1, 1]]]],
          {a, from} = {ahead[[1, 1]], next}; ahead = Rest[ahead],
          (* Two of them may have met on the way, or only come near each other: look closer. *)
          PrependTo[ahead, {middle, at[middle]}]]];
      from];
    here = at[First[places]];
    (* Equal at the start: what they are just after tells them apart. *)
    If[Length[places] > 1 && Min[Append[Differences[here[[1]]], Infinity]] <= closeBy Max[Abs[here[[1]]]],
      here = First[lineUp[at[places[[1]] + 10.^-4 (places[[2]] - places[[1]])], here, closeBy Max[Abs[here[[1]]]]]]];
    out = {here};
    Do[With[{there = at[places[[k]]]},
      AppendTo[out, go[places[[k - 1]], Last[out], places[[k]], there, closeBy Max[Abs[Last[out][[1]]], Abs[there[[1]]]]]]], {k, 2, Length[places]}];
    <|"values" -> out[[All, 1]], "vectors" -> Transpose /@ out[[All, 2]]|>] &]
