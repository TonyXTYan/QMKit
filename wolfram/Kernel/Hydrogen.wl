(* ::Package:: *)

(* Hydrogen-like bound states, exact throughout. *)

defineObject[Hydrogen, {"Z" -> 1, "m" -> 1, "k" -> 1, "hbar" -> 1}, "one electron and a fixed point charge, V = -Z k/r, in atomic units by default.",
  (positive[#, "Z", "m", "k", "hbar"]; Append[#, "a" -> #hbar^2/(#m #k #Z)]) &]

(* Quantum numbers may be symbols; numbers have to fit together. *)
numbers[n_, l_, m_: 0] := If[AnyTrue[{n, l, m}, NumericQ[#] && Not[IntegerQ[#]] &] || TrueQ[n < 1] || TrueQ[l < 0] || TrueQ[l >= n] || TrueQ[Abs[m] > l],
  refuse["need n >= 1, 0 <= l < n and |m| <= l, got ", n, ", ", l, ", ", m]]

member[Hydrogen, "energy", {"n"}, (numbers[#n, 0]; -#k #Z/(2 #a #n^2)) &]
member[Hydrogen, "mean_r", {"n", "l"}, (numbers[#n, #l]; #a (3 #n^2 - #l (#l + 1))/2) &]
radial[a_, n_, l_, r_] := With[{rho = 2 r/(n a)},
  If[IntegerQ[n] && IntegerQ[l] && machine[a, rho], steepRadial[a, n, l, N[rho]],
    Sqrt[(2/(n a))^3 (n - l - 1)!/(2 n (n + l)!)] Exp[-rho/2] If[l === 0, 1, rho^l] LaguerreL[n - l - 1, 2 l + 1, rho]]]
steepRadial[a_, n_, l_, rho_] := Module[{start, power}, {start, power} = raised[rho, l];
  Sqrt[(2/(n a))^3/(2 n)] climb[n - l - 1, start, power - rho/2 + (LogGamma[1. n - l] - LogGamma[n + l + 1.])/2,
    Function[{j, last, now}, ((2 (j + l) - rho) now - (j + 2 l) last)/j]]]
member[Hydrogen, "radial", {"n", "l", "r"}, (numbers[#n, #l]; radial[#a, #n, #l, #r]) &]
(* The settings here are the state's own m, so they hide the electron's mass of the same name. *)
polar[l_, m_, u_] := If[IntegerQ[l] && IntegerQ[m] && machine[u], steepPolar[l, Abs[m], u] If[m < 0, (-1)^m, 1],
  Sqrt[(2 l + 1)/(4 Pi) (l - m)!/(l + m)!] LegendreP[l, m, u]]
steepPolar[l_, m_, u_] := Module[{start, power}, {start, power} = raised[-Sqrt[Clip[1 - u^2, {0, 1}]], m];
  climb[l - m, start, power + (LogGamma[m + 1.5] - LogGamma[1.5] - LogGamma[m + 1.])/2,
    Function[{j, last, now}, With[{k = m + j}, Sqrt[(4. k^2 - 1)/(k^2 - m^2)] (u now - Sqrt[((k - 1.)^2 - m^2)/(4 (k - 1)^2 - 1)] last)]]]/Sqrt[4. Pi]]
member[Hydrogen, "polar", {"l", "m", "u"}, (numbers[#l + 1, #l, #m]; polar[#l, #m, #u]) &]

SetAttributes[{azimuth, cosine}, Listable];
azimuth[x_, y_] := If[TrueQ[x == 0 && y == 0], 0, ArcTan[x, y]]
cosine[z_, r_] := If[TrueQ[r == 0], 1, z/r]
member[Hydrogen, "psi", {"state", "x", "y", "z"}, Module[{n, l, m, r = Sqrt[#x^2 + #y^2 + #z^2]},
  {n, l, m} = three[#state, "state"]; numbers[n, l, m];
  radial[#a, n, l, r] polar[l, m, cosine[#z, r]] Exp[I m azimuth[#x, #y]]] &]

(* The integral of R1 r^3 R2 dr, a power at a time, in units of a. *)
rMatrix[n1_, l1_, n2_, l2_] := Module[{r, s1 = 1/n1 + 1/n2, powers},
  If[Not[AllTrue[{n1, l1, n2, l2}, IntegerQ]], refuse["the integral needs whole numbers n and l, got ", {n1, l1, n2, l2}]];
  powers = CoefficientList[Expand[r^3 FunctionExpand[Exp[r s1] radial[1, n1, l1, r] radial[1, n2, l2, r]] // Simplify // Expand], r];
  Simplify[Total[MapIndexed[#1 (First[#2] - 1)!/s1^First[#2] &, powers]]]]
member[Hydrogen, "r_matrix", {"n1", "l1", "n2", "l2"}, (numbers[#n1, #l1]; numbers[#n2, #l2]; #a rMatrix[#n1, #l1, #n2, #l2]) &]
member[Hydrogen, "position_matrix", {"s1", "s2"}, Module[{n1, l1, m1, n2, l, m, up, size, way, w},
  {n1, l1, m1} = three[#s1, "s1"]; {n2, l, m} = three[#s2, "s2"];
  numbers[n1, l1, m1]; numbers[n2, l, m];
  If[Abs[l1 - l] != 1 || Abs[m1 - m] > 1, Return[{0, 0, 0}, Module]];
  up = l1 == l + 1;
  size = #a rMatrix[n1, l1, n2, l]/Sqrt[If[up, (2 l + 1) (2 l + 3), (2 l - 1) (2 l + 1)]];
  way = m1 - m;
  If[way == 0, Return[{0, 0, size Sqrt[If[up, (l + 1)^2 - m^2, l^2 - m^2]]}, Module]];
  (* From (x +- i y)/r, which raises or lowers m by one. *)
  w = If[up, -way Sqrt[(l + way m + 1) (l + way m + 2)], way Sqrt[(l - way m) (l - way m - 1)]];
  {size w/2, -I way size w/2, 0}] &]
