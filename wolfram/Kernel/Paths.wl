(* ::Package:: *)

(* The path integral of a free particle, one kink or many. *)

defineObject[PathsFree, {"t", Splice[masses]}, "one straight run of duration t.", (positive[#, "t", "m", "hbar"]; #) &]
member[PathsFree, "action", {"a", "b"}, #m (#b - #a)^2/(2 #t) &]
member[PathsFree, "kernel", {"a", "b"}, Sqrt[#m/(2 Pi #hbar #t)] Exp[I (#self["action", #a, #b]/#hbar - Pi/4)] &]

defineObject[PathsKinked, {"t1", "t2", Splice[masses]}, "straight from a to y in t1, then straight to b in t2.",
  (positive[#, "t1", "t2", "m", "hbar"];
    Join[#, <|"whole" -> PathsFree[#t1 + #t2, #m, #hbar], "zone" -> Sqrt[2 Pi #hbar #t1 #t2/(#m (#t1 + #t2))]|>]) &]
member[PathsKinked, "straight", {"a", "b"}, (#a #t2 + #b #t1)/(#t1 + #t2) &]
member[PathsKinked, "action", {"a", "y", "b"}, #m (#y - #a)^2/(2 #t1) + #m (#b - #y)^2/(2 #t2) &]
member[PathsKinked, "arrow", {"a", "y", "b"}, PathsFree[#t1, #m, #hbar]["kernel", #a, #y] PathsFree[#t2, #m, #hbar]["kernel", #y, #b] &]
(* The integral of the arrows over an opening is one of Fresnel's, which are 1/2 at infinity. *)
fresnel[Infinity] = (1 + I)/2; fresnel[-Infinity] = -(1 + I)/2; fresnel[x_] := FresnelC[x] + I FresnelS[x]
member[PathsKinked, "opening", {"a", "b", "y0", "y1"}, Module[{at = #self["straight", #a, #b], scale = Sqrt[2]/#zone, place},
  If[TrueQ[#y0 >= #y1], refuse["an opening needs y0 < y1"]];
  place[y_] := If[MatchQ[y, _DirectedInfinity], y, (y - at) scale];
  #whole["kernel", #a, #b] (fresnel[place[#y1]] - fresnel[place[#y0]])/(1 + I)] &]

define[PathsAction, {"x", "dt", "m" -> 1, "V" -> None}, "the action of the zigzag through the places x at equal steps dt.",
  Module[{moving},
    positive[#, "dt", "m"];
    If[Not[VectorQ[#x]] || Length[#x] < 2, refuse["a path needs at least two points"]];
    moving = #m/(2 #dt) Total[Differences[#x]^2];
    If[#V === None, moving,
      If[Not[VectorQ[#V]] || Length[#V] != Length[#x], refuse["V must have one value per point of the path (", Length[#x], ")"]];
      moving - #dt (Total[#V] - (First[#V] + Last[#V])/2)]] &]
define[PathsMeanArrow, {"kinks", "spread"}, "the mean arrow of zigzags with so many free kinks, against the straight path's.",
  (whole[#, 0, "kinks"]; positive[#, "spread"]; (1 - I #spread)^(-#kinks/2)) &]
