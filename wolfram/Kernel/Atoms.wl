(* ::Package:: *)

(* The quantum Zeno effect, a gas that condenses, one that cannot, and Bragg pulses. *)

(* -- looking so often that a state stays -- *)

define[ZenoDriven, {"n", "angle" -> Pi}, "the chance to be found in the first state at each of n looks, while driven through angle in all.",
  (whole[#, 1, "n"]; Cos[#angle/(2 #n)]^(2 #n)) &]
define[ZenoPopulation, {"n", "angle" -> Pi}, "the chance to be found there at the last look, whatever the others said.",
  (whole[#, 1, "n"]; (1 + Cos[#angle/#n]^#n)/2) &]
defineObject[ZenoDecay, {"rate", "width", "detuning" -> 0}, "a level that decays into a Lorentz-shaped band whose centre lies detuning away.",
  (positive[#, "rate", "width"];
    Join[#, <|"golden" -> #rate/(1 + (#detuning/#width)^2), "zeno_time" -> Sqrt[2/(#rate #width)]|>]) &]
(* Sinc takes care of the place where the closed form turns into a polynomial. Far from there the two exponentials are joined before they
   are worked out, or one would vanish and the other overflow, and mu - d is 2 rate width/(mu + d), which keeps its digits in a slow decay. *)
member[ZenoDecay, "amplitude", {"t"}, With[{mu = #width - I #detuning}, With[{d = Sqrt[mu^2 - 2 #rate #width]},
  over[Function[t, With[{z = d t/2}, If[TrueQ[Abs[z] > 1],
    ((1 + mu/d) Exp[-#rate #width t/(mu + d)] + (1 - mu/d) Exp[-(mu + d) t/2])/2,
    Exp[-mu t/2] (Cosh[z] + mu t/2 Sinc[I z])]]], #t]]] &]
member[ZenoDecay, "survival", {"t"}, abs2[#self["amplitude", #t]] &]
(* Soon after a look the chance to be found is 1 but for less than a machine number can tell. So machine numbers are taken as the exact numbers
   that they are, and the logarithm of that chance is worked out to as many digits as it takes. *)
inMachine[p_, t_] := With[{given = {p["rate"], p["width"], p["detuning"], t}}, VectorQ[given, NumericQ] && MemberQ[given, _?MachineNumberQ]]
logSurvival[p_, t_] := Block[{$MaxExtraPrecision = 1000},
  N[Log[(ZenoDecay @@ SetPrecision[{p["rate"], p["width"], p["detuning"]}, Infinity])["survival", SetPrecision[t, Infinity]]], 20]]
member[ZenoDecay, "watched", {"t", "n"}, (whole[#, 1, "n"]; With[{p = #}, over[
  If[inMachine[p, #] && IntegerQ[p["n"]], N[Exp[p["n"] logSurvival[p, #/p["n"]]]], p["self"]["survival", #/p["n"]]^p["n"]] &, p["t"]]]) &]
member[ZenoDecay, "watched_rate", {"interval"}, (positive[#, "interval"];
  If[inMachine[#, #interval], N[-logSurvival[#, #interval]/#interval], -Log[#self["survival", #interval]]/#interval]) &]

(* -- a planar mode at fixed areal density -- *)

define[CondensateSlabMode, {"height", "coupling", "density", "k", "profile" -> "periodic", "m" -> 1, "hbar" -> 1},
  "the single-mode overlap, planar coupling, interaction energy, speed of sound and angular frequency in a slab.",
  wideProducts[(positive[#, "height", "density", "m", "hbar"]; nonnegative[#, "coupling"];
    If[wrong[#k, Im[#] == 0 &], refuse["k must be real and finite"]];
    With[{overlap = Switch[#profile, "periodic", 1, "sine", 3/2, _, refuse["profile must be periodic or sine"]]/#height},
      With[{mu = #density #coupling overlap},
        <|"overlap" -> overlap, "planar" -> #coupling overlap, "mu" -> mu, "speed" -> Sqrt[mu/#m],
          "omega" -> Abs[#k] Sqrt[mu/#m + (#hbar #k/(2 #m))^2]|>]]) &]]

(* -- a trapped Bose gas and how it looks after a flight -- *)

define[CondensatePolylog, {"order", "z"}, "PolyLog[2, z], PolyLog[3, z] or PolyLog[4, z] for z from 0 to 1.",
  (If[Not[MemberQ[{2, 3, 4}, #order]], refuse["order must be 2, 3 or 4, got ", #order]];
    If[ListQ[#z], Scan[share[<|"z" -> #|>, "z"] &, Flatten[#z]], share[#, "z"]];
    PolyLog[#order, #z]) &]
defineObject[CondensateTrap, {"atoms", "axial", "radial", "a" -> 0, Splice[masses]},
  "bosons in a harmonic trap, axial along one axis and radial across it; a is the scattering length.",
  Module[{omega, length, kTc},
    positive[#, "atoms", "axial", "radial", "m", "hbar"]; nonnegative[#, "a"];
    omega = (#axial #radial^2)^(1/3); length = Sqrt[#hbar/(#m omega)]; kTc = #hbar omega (#atoms/Zeta[3])^(1/3);
    Join[#, <|"omega" -> omega, "length" -> length, "kTc" -> kTc, "eta" -> #hbar omega/2 (15 #atoms #a/length)^(2/5)/kTc|>]] &]
member[CondensateTrap, "chemical", {"share"}, #hbar #omega/2 (15 #share #atoms #a/#length)^(2/5) &]
member[CondensateTrap, "fraction", {"t"}, Module[{ideal = 1 - #t^3, k = Zeta[2]/Zeta[3] #eta #t^2},
  positive[#, "t"];
  (* With g = f^(1/5) the balance is a polynomial, and smooth where the condensate vanishes. *)
  Which[TrueQ[#t >= 1], 0, TrueQ[k == 0], ideal, True, known[<|"t" -> ideal, "eta" -> k|>, "t", "eta"]; root[N[#^5 + k #^2 - ideal] &, 0, 1]^5]] &]
member[CondensateTrap, "fugacity", {"t"}, Module[{want = N[Zeta[3]/#t^3]}, positive[#, "t"]; known[#, "t"];
  If[TrueQ[#t <= 1], 1, root[PolyLog[3, #] - want &, 0, 1]]] &]
(* Castin and Dum's equations for how many times the condensate has grown along the axis and across it. *)
member[CondensateTrap, "scales", {"flight"}, Module[{wa = #axial, wr = #radial, end = #flight, b, c, s},
  nonnegative[#, "flight"];
  Which[TrueQ[#a == 0], Sqrt[1 + ({wa, wr} end)^2], TrueQ[end == 0], {1, 1},
    True, known[#, "flight", "axial", "radial"]; NDSolveValue[{b''[s] == wa^2/(b[s]^2 c[s]^2), c''[s] == wr^2/(b[s] c[s]^3), b[0] == c[0] == 1, b'[0] == c'[0] == 0},
      {b[end], c[end]}, {s, 0, end}, AccuracyGoal -> 11, PrecisionGoal -> 11, MaxSteps -> 10^6]]] &]
member[CondensateTrap, "cloud", {"t", "flight" -> 0}, (positive[#, "t"]; nonnegative[#, "flight"];
  With[{w = {#axial, #radial}}, Sqrt[#t #kTc/#m]/w Sqrt[1 + (w #flight)^2]]) &]
member[CondensateTrap, "core", {"t", "flight" -> 0}, With[{w = {#axial, #radial}, grown = #self["scales", #flight]},
  If[TrueQ[#a == 0], Sqrt[#hbar/(2 #m w)] grown, Sqrt[2 #self["chemical", #self["fraction", #t]]/#m]/w grown]] &]
member[CondensateTrap, "column", {"x", "y", "t", "flight" -> 0}, Module[{p = #, X, Y, share, z, away, sizes, thermal, r2, peak},
  {share, z} = N[{p["self"]["fraction", p["t"]], p["self"]["fugacity", p["t"]]}];
  {X, Y} = N[mesh[p["x"], p["y"]]];
  away[{a_, b_}] := (X/a)^2 + (Y/b)^2;
  sizes = N[p["self"]["cloud", p["t"], p["flight"]]];
  thermal = (1 - share) p["atoms"]/(2 Pi Times @@ sizes PolyLog[3, z]) PolyLog[2, z Exp[-away[sizes]/2]];
  If[share == 0, Return[<|"thermal" -> thermal, "core" -> 0 thermal|>, Module]];
  sizes = N[p["self"]["core", p["t"], p["flight"]]];
  peak = share p["atoms"]/(2 Pi Times @@ sizes); r2 = away[sizes];
  <|"thermal" -> thermal, "core" -> If[TrueQ[p["a"] == 0], peak Exp[-r2/2], 5 peak Clip[1 - r2, {0, Infinity}]^(3/2)]|>] &]

(* -- a trapped Fermi gas of one spin state -- *)

(* For a machine number above 0 the exponential could overflow, so there the integral comes from the one at -u. *)
fermiIntegral[order_, u_] := If[TrueQ[u > 0] && MachineNumberQ[u], With[{rest = -PolyLog[order, -Exp[-u]]},
  Switch[order, 2, Pi^2/6 + u^2/2 - rest, 3, Pi^2 u/6 + u^3/6 + rest, 4, 7 Pi^4/360 + Pi^2 u^2/12 + u^4/24 - rest]], -PolyLog[order, -Exp[u]]]
define[FermiIntegral, {"order", "u"}, "the Fermi-Dirac integral of x^(order - 1)/(E^(x - u) + 1)/(order - 1)! from 0 on, for the orders 2, 3 and 4.",
  (If[Not[MemberQ[{2, 3, 4}, #order]], refuse["order must be 2, 3 or 4, got ", #order]];
    With[{order = #order}, If[ListQ[#u], Map[fermiIntegral[order, #] &, #u, {-1}], fermiIntegral[order, #u]]]) &]
defineObject[FermiTrap, {"atoms", "axial", "radial", Splice[masses]},
  "fermions of one spin state in a harmonic trap, axial along one axis and radial across it.",
  Module[{omega}, positive[#, "atoms", "axial", "radial", "m", "hbar"]; omega = (#axial #radial^2)^(1/3);
    Join[#, <|"omega" -> omega, "EF" -> #hbar omega (6 #atoms)^(1/3)|>]] &]
$cold = 10^-9; (* Below this share of the Fermi temperature the gas is drawn at absolute zero. *)
(* The chemical potential over the Fermi energy lies between that of a classical gas and 1. *)
fermiLevel[p_] := With[{t = p["t"]}, nonnegative[p, "t"]; known[p, "t"];
  If[t < $cold, 1, root[6 t^3 fermiIntegral[3, N[#/t]] - 1 &, N[-t Log[6 t^3]], 1]]]
member[FermiTrap, "chemical", {"t"}, #EF fermiLevel[#] &]
member[FermiTrap, "occupation", {"E", "t"}, With[{level = fermiLevel[#], t = #t, top = #EF},
  over[Function[e, (1 - If[TrueQ[t == 0], Sign[e/top - 1], Tanh[(e/top - level)/(2 t)]])/2], #E]] &]
member[FermiTrap, "energy", {"t"}, With[{level = fermiLevel[#]}, #EF If[#t < $cold, 3/4, 18 #t^4 fermiIntegral[4, N[level/#t]]]] &]
member[FermiTrap, "edge", {"flight" -> 0}, (nonnegative[#, "flight"]; With[{w = {#axial, #radial}}, Sqrt[2 #EF/#m]/w Sqrt[1 + (w #flight)^2]]) &]
member[FermiTrap, "cloud", {"t", "flight" -> 0}, (nonnegative[#, "flight"];
  With[{w = {#axial, #radial}}, Sqrt[#self["energy", #t]/(3 #m)]/w Sqrt[1 + (w #flight)^2]]) &]
member[FermiTrap, "column", {"x", "y", "t", "flight" -> 0}, Module[{p = #, X, Y, level, a, b, t, r2, most},
  {level, {a, b}} = N[{fermiLevel[p], p["self"]["edge", p["flight"]]}]; t = N[p["t"]];
  {X, Y} = N[mesh[p["x"], p["y"]]]; r2 = (X/a)^2 + (Y/b)^2; most = 3 p["atoms"]/(Pi a b);
  If[t < $cold, most Clip[1 - r2, {0, Infinity}]^2, 2 t^2 most Map[fermiIntegral[2, #] &, (level - r2)/t, {-1}]]] &]

(* -- Bragg pulses -- *)

(* Six stages of fourth order (Blanes and Moan 2002): shares of a step for the free phases and, between them, for the light. *)
freeShares = With[{a = {0.0792036964311957, 0.353172906049774, -0.0420650803577195}}, Join[a, {1 - 2 Total[a]}, Reverse[a]]];
lightShares = With[{b = {0.209515106613362, -0.143851773179818}}, Join[b, {1/2 - Total[b], 1/2 - Total[b]}, Reverse[b]]];
(* The reburp pulse of Geen and Freeman (1991): its cosines, divided by their sum so that the peak is 1. *)
reburp = {48, 103, 109, 159, 86, 44, 27, 17, 10, 8, 4, 4, 1, 2, 0, 2}/624;
defineObject[BraggPulse, {"order", "rabi", "width", "shape" -> "gaussian", "step" -> 0.05, "zeros" -> 3, "tones" -> {{1, 0, 0}}},
  "a pulse of light that takes atoms from the momentum -order to +order; its shape is gaussian, sine, square, sinc with so many zeros on each side, or reburp, and its light the sum of its tones, each {share, rate, phase}.",
  Module[{p = #, half, area, smooth},
    whole[p, 1, "order"]; positive[p, "width", "step", "zeros"]; nonnegative[p, "rabi"];
    If[Not[MatchQ[p["tones"], {{_, _, _} ..}]] || AnyTrue[Flatten[p["tones"], 1], wrong[#, Im[#] == 0 &] &], refuse["tones must be one or more of {share, rate, phase}"]];
    {half, area, smooth} = p["width"] Switch[p["shape"],
      "gaussian", {5, Sqrt[2 Pi], 1/3}, "sine", {1/2, 1/2, 1/12}, "square", {1/2, 1, Infinity},
      "sinc", {1/2, SinIntegral[Pi p["zeros"]]/(Pi p["zeros"]), 1/(12 Max[p["zeros"], 1])}, "reburp", {1/2, First[reburp], 1/180},
      _, refuse["shape must be gaussian, sine, square, sinc or reburp, got ", p["shape"]]];
    Join[p, <|"start" -> -half, "end" -> half, "area" -> p["rabi"] area, "smooth" -> smooth|>]] &]
envelope[p_, t_] := If[Abs[t] > p["end"], 0,
  p["rabi"] Switch[p["shape"], "gaussian", Exp[-(t/p["width"])^2/2], "sine", Cos[Pi t/p["width"]]^2,
    "sinc", Sinc[2 Pi p["zeros"] t/p["width"]], "reburp", reburp . Cos[2 Pi Range[0, 15] t/p["width"]], _, 1]]
member[BraggPulse, "envelope", {"t"}, With[{p = #}, over[envelope[p, #] &, p["t"]]] &]
(* The sum of the tones, without the envelope: what takes m to m + 2. *)
together[p_, t_] := Total[#1 Exp[-I (#2 t + #3)] & @@@ p["tones"]]
member[BraggPulse, "drive", {"t"}, With[{p = #}, over[envelope[p, #] together[p, #] &, p["t"]]] &]

(* About the largest momentum that the light gives, as several tones can hand an atom on from one to the next, as far as any is resonant: at
   rate/4 - offset, halfway between two states. And the longest step: shorter for strong light, for neighbours far apart in energy and fast tones, whose phase must not come round
   within one, and for short pulses. *)
strongest[p_] := p["rabi"] Total[Abs[p["tones"][[All, 1]]]]
reach[p_] := Sqrt[strongest[p] + p["order"]^2] + Max[Abs[p["offset"]], Abs[p["tones"][[All, 2]]]/4, Abs[p["tones"][[All, 2]]/4 - p["offset"]]]
longest[p_] := N[Min[p["step"], If[strongest[p] == 0, Infinity, Min[40 p["step"], 8]/strongest[p]], Min[40 p["step"], 4]/(4 (reach[p] + 1)), p["smooth"]]]
(* The amplitudes at the times, one row each. A phase of the light is a phase between neighbours: it is taken out of the states and put back
   after. Then among the light's own states each only turns, however strong the light. *)
follow[p_, times_] := Module[{more, m, c, values, vectors, at = N[p["start"]], energies, steps, dt, turns, t, now, wind},
  more = 4 + Ceiling[Max[reach[p] - p["order"], 0]/2];
  m = Range[-2 more - p["order"], 2 more + p["order"], 2];
  c = N[Boole[Thread[m == -p["order"]]]] + 0. I;
  {values, vectors} = Eigensystem[DiagonalMatrix[ConstantArray[0.5, Length[m] - 1], 1] + DiagonalMatrix[ConstantArray[0.5, Length[m] - 1], -1]];
  energies = N[(m + p["offset"])^2];
  {m, Table[
    If[stop > at,
      steps = Max[1, Ceiling[(stop - at)/longest[p] - 10^-9]]; dt = (stop - at)/steps;
      turns = Exp[-I # dt energies] & /@ freeShares;
      Do[t = at + k dt;
        Do[t += freeShares[[s]] dt; now = N[together[p, t]]; wind = If[now == 0, 1, now/Abs[now]]^Range[Length[m]];
          c = wind ((Exp[-I envelope[p, t] Abs[now] lightShares[[s]] dt values] (vectors . (turns[[s]] c/wind))) . vectors), {s, 6}];
        c = Last[turns] c, {k, 0, steps - 1}];
      at = stop];
    c, {stop, N[Clip[times, {p["start"], p["end"]}]]}]}]
member[BraggPulse, "amplitudes", {"offset" -> 0, "t" -> Infinity}, With[{found = follow[#, {Min[#t, #end]}]},
  <|"orders" -> found[[1]], "psi" -> found[[2, 1]]|>] &]
member[BraggPulse, "transfer", {"offset" -> 0}, Module[{p = #}, over[
  With[{found = follow[Append[p, "offset" -> #], {p["end"]}]}, abs2[Extract[found[[2, 1]], FirstPosition[found[[1]], p["order"]]]]] &, p["offset"]]] &]
member[BraggPulse, "trace", {"times", "offset" -> 0}, (If[Not[OrderedQ[#times, LessEqual]], refuse["times must not go back"]];
  With[{found = follow[#, #times]}, <|"orders" -> found[[1]], "rows" -> abs2[found[[2]]]|>]) &]
define[BraggEffectiveRabi, {"order", "rabi"}, "how fast a long pulse drives an order, to the lowest order in rabi.",
  (whole[#, 1, "order"]; #rabi^#order/(8^(#order - 1) (#order - 1)!^2)) &]
define[BraggTwoLevel, {"order", "rabi", "time", "offset" -> 0}, "the share that a square pulse transfers where only the two states matter.",
  With[{w = BraggEffectiveRabi[#order, #rabi]}, (w #time/2 Sinc[Sqrt[w^2 + (4 #order #offset)^2] #time/2])^2] &]
