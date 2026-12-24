(* ::Package:: *)

(* What goes around a formula: errors carried through any calculation, and textbook conventions. *)

(* -- errors: always numbers, whatever goes in -- *)

(* Where five points stand for a normal distribution, in standard deviations, and what each weighs: exact for powers up to the ninth. *)
near5 = Sqrt[5. - Sqrt[10.]];
five = With[{far = Sqrt[5. + Sqrt[10.]], w = (7. + 2. Sqrt[10.])/60, v = (7. - 2. Sqrt[10.])/60}, {{near5, w}, {-near5, w}, {far, v}, {-far, v}}];
shares = {0.15865525393145705, 0.8413447460685429}; (* of a normal distribution, below -sigma and below +sigma *)
apart[x_, by_] := (x + by) - (x - by) (* how far apart these two are, once rounded *)
realQ[v_] := NumericQ[v] && Im[v] == 0 && Abs[v] < Infinity
errorQ[v_] := realQ[v] && v >= 0

rounding = 10.^-15; (* as a share of the largest number that goes in: less than this is nothing *)

(* The lower triangle L with L.Transpose[L] = cov. A direction without spread gives a column of zeros. Where next to nothing is left of a direction, it counts if
   the rest of the matrix agrees with it, and as the rounding of the matrix if not. *)
rootOf[given_] := Module[{cov, n, size, low, left, rest, agrees},
  If[Not[SquareMatrixQ[given] && MatrixQ[given, realQ]], refuse["a covariance matrix must be square, symmetric and finite"]];
  cov = N[given]; n = Length[cov];
  If[AnyTrue[Flatten[Abs[cov - Transpose[cov]] - 10.^-9 Abs[cov]], # > 0 &], refuse["a covariance matrix must be square, symmetric and finite"]];
  size = Sqrt[Clip[Diagonal[cov], {0, Infinity}]];
  low = ConstantArray[0., {n, n}];
  Do[
    left = cov[[j, j]] - Total[low[[j]]^2];
    rest = Table[cov[[i, j]] - low[[i]] . low[[j]], {i, j + 1, n}];
    agrees := And @@ Table[rest[[i - j]]^2/left <= cov[[i, i]] - Total[low[[i]]^2] + 10.^-10 size[[i]]^2, {i, j + 1, n}];
    Which[
      left > 10.^-10 size[[j]]^2 || left > j rounding size[[j]]^2 && agrees, low[[j, j]] = Sqrt[left]; If[j < n, low[[j + 1 ;;, j]] = rest/low[[j, j]]],
      left < -10.^-10 size[[j]]^2 || Or @@ Thread[Abs[rest] > 10.^-5 size[[j]] size[[j + 1 ;;]]],
        refuse["no set of errors has this covariance matrix: it is not positive"]], {j, n}];
  low]
define[UncertaintyCovariance, {"errors", "correlation"}, "the covariance matrix of these errors with this correlation matrix.",
  Module[{e = #errors, c = #correlation, out},
    If[Not[VectorQ[e, errorQ]], refuse["errors must be a list of numbers that are not negative"]];
    If[Not[MatrixQ[c, realQ] && Dimensions[c] === {Length[e], Length[e]} && AllTrue[Diagonal[c], # == 1 &]],
      refuse["correlation must be a square matrix, as large as errors is long, with 1 on its diagonal"]];
    out = c Outer[Times, e, e];
    rootOf[out];
    out] &]

normals[random_, count_] := Take[Flatten[Table[
  With[{u = N[drawn[random]], v = N[drawn[random]]}, Sqrt[-2. Log[1. - u]] {Cos[2. Pi v], Sin[2. Pi v]}], Ceiling[count/2]]], count]

define[UncertaintyPropagate, {"f", "values", "errors", "method" -> "auto", "tolerance" -> 1/10, "samples" -> 2000, "random" -> RandomReal},
  "what the errors of the values make of f[values...], which gives a number or a list. errors holds one standard deviation for each value, or is their covariance matrix.",
  Module[{f = #f, x = Flatten[{#values}], e = #errors, method = #method, samples = #samples, tolerance = #tolerance, random = #random, sigma, low, n, one = None, ask, finite, centre, q,
      list, square, told = <|"nonlinearity" -> None, "linear" -> None, "contributions" -> None|>, slope, along, used, stray, size, probes, beside, both, off, mean, spread, share, linear, points, y, cov},
    If[Not[MemberQ[{"auto", "derivative", "sampling"}, method]], refuse["method must be \"auto\", \"derivative\" or \"sampling\", got ", method]];
    If[Not[errorQ[tolerance]], refuse["tolerance must not be negative, got ", tolerance]];
    If[Not[IntegerQ[samples] && samples >= 10], refuse["samples must be a whole number from 10, got ", samples]];
    If[x === {} || Not[VectorQ[x, realQ]], refuse["values must be a list of finite numbers"]];
    x = N[x]; n = Length[x];
    If[Not[ListQ[e]], e = {e}];
    If[MatrixQ[e],
      If[Dimensions[e] =!= {n, n}, refuse["a covariance matrix must have one row and one column for each value"]];
      low = rootOf[e]; sigma = Sqrt[Clip[N[Diagonal[e]], {0, Infinity}]],
      If[Not[VectorQ[e, errorQ] && Length[e] == n], refuse["errors must hold one number that is not negative for each value, or be their covariance matrix"]];
      sigma = N[e]; low = DiagonalMatrix[sigma]];
    If[Or @@ MapThread[#2 > 0 && apart[#1, 0.1 #2] == 0 &, {x, sigma}],
      refuse["an error is too small beside its value to be told from none: give the value from a nearer origin, or an error of 0"]];
    ask[at_] := Module[{out = f @@ at},
      If[Not[NumericQ[out] || VectorQ[out, NumericQ] || MatchQ[out, Indeterminate | _DirectedInfinity]] || out === {} || AnyTrue[Flatten[{out}], Im[#] != 0 &],
        refuse["f must give a real number or a list of them"]];
      out = {Not[ListQ[out]], N[Flatten[{out}]]};
      If[one === None, one = {First[out], Length[Last[out]]}];
      If[one =!= {First[out], Length[Last[out]]}, refuse["f must give as many numbers each time"]];
      Last[out]];
    finite[at_] := With[{out = ask[at]}, If[VectorQ[out, realQ], out, refuse["f gives ", out, " at ", at, ", which lies within the errors"]]];
    centre = finite[x]; q = Length[centre];
    list[v_] := If[First[one], First[v], v];
    square[m_] := If[First[one], m[[1, 1]], m];
    If[method =!= "sampling",
      (* What a whole error in each input changes, on the tangent; the derivative looks a tenth of the error to either side, and twice as far. *)
      slope = Table[If[sigma[[i]] == 0, ConstantArray[0., q],
        With[{at = Function[s, finite[x + 0.1 s sigma[[i]] UnitVector[n, i]]]}, sigma[[i]] (4. (at[1] - at[-1])/apart[x[[i]], 0.1 sigma[[i]]] - (at[2] - at[-2])/apart[x[[i]], 0.2 sigma[[i]]])/3]], {i, n}];
      along = Table[Sum[If[sigma[[i]] > 0, low[[i, j]] slope[[i]]/sigma[[i]], 0. centre], {i, n}], {j, n}];
      used = Select[Range[n], AnyTrue[low[[All, #]], # != 0 &] &];
      (* How far f strays from its tangent, along each direction of the errors and where two of them go together. *)
      probes = Quiet[Catch[{
          Table[Table[ask[x + z low[[All, j]]], {z, five[[All, 1]]}], {j, used}],
          (ask[x + near5 (low[[All, #[[1]]]] + low[[All, #[[2]]]])]) & /@ Subsets[used, {2}]}, refused], {QMKit::invalid}];
      stray = If[Not[ListQ[probes]], ConstantArray[Infinity, q],
        beside = AssociationThread[used, First[probes]];
        off = Table[beside[j][[k]] - centre - five[[k, 1]] along[[j]], {j, used}, {k, 4}];
        mean = Table[five[[All, 2]] . row, {row, off}];
        both = MapThread[((#1 - beside[#2[[1]]][[1]] - beside[#2[[2]]][[1]] + centre)/near5^2)^2 &, {Last[probes], Subsets[used, {2}]}];
        Table[With[{v = Sqrt[Total[mean[[All, o]]]^2 + Sum[five[[All, 2]] . off[[a, All, o]]^2 - mean[[a, o]]^2, {a, Length[used]}] + Total[both[[All, o]]]]},
          If[realQ[v], v, Infinity]], {o, q}]];
      cov = Transpose[along] . along;
      spread = Sqrt[Diagonal[cov]];
      (* Where all that f does is lost in the rounding, which the short step of the derivative magnifies, f counts as constant. *)
      size = If[ListQ[probes], Table[Max[Abs[centre[[o]]], Abs[Flatten[First[probes][[All, All, o]]]]], {o, q}], Abs[centre]];
      share = MapThread[Which[#1 <= rounding #3 && #2 <= 10 rounding #3, 0., #2 == 0, Infinity, True, #1/#2] &, {stray, spread, size}];
      linear = AllTrue[share, # <= tolerance &];
      told = <|"nonlinearity" -> list[share], "linear" -> linear, "contributions" -> If[First[one], Abs[slope[[All, 1]]], Abs[slope]]|>];
    If[method === "derivative" || linear === True,
      Join[<|"value" -> list[centre], "sigma" -> list[spread], "low" -> list[centre - spread], "high" -> list[centre + spread], "mean" -> list[centre], "method" -> "derivative",
        "sigma_error" -> list[stray]|>, told, <|"covariance" -> square[cov]|>],
      points = Partition[normals[random, samples n], n];
      y = finite[x + low . #] & /@ points;
      off = # - First[y] & /@ y; mean = Mean[off]; (* counted from the first sample, so that a large offset costs no digits *)
      off = # - mean & /@ off; mean = First[y] + mean;
      cov = Transpose[off] . off/(samples - 1);
      spread = Sqrt[Diagonal[cov]];
      Join[<|"value" -> list[centre], "sigma" -> list[spread], "low" -> list[between[#, First[shares]] & /@ Transpose[y]], "high" -> list[between[#, Last[shares]] & /@ Transpose[y]],
        "mean" -> list[mean], "method" -> "sampling",
        "sigma_error" -> list[Table[With[{second = Mean[off[[All, o]]^2]}, If[second > 0, spread[[o]] Sqrt[Max[Mean[off[[All, o]]^4]/second^2 - 1, 0]/(4 samples)], 0.]], {o, q}]]|>,
        told, <|"covariance" -> square[cov]|>]]] &]
between[values_, share_] := With[{sorted = Sort[values], at = share (Length[values] - 1)}, With[{i = Floor[at]}, sorted[[i + 1]] + (at - i) (sorted[[i + 2]] - sorted[[i + 1]])]]

(* -- conventions -- *)

(* For each quantity what the names stand for: the value is A v^p, with v in the library's convention, which comes first. *)
translations = <|
  "gaussian_width" -> <|"sigma" -> {1, 1}, "amplitude" -> {Sqrt[2], 1}, "waist" -> {2, 1}, "fwhm" -> {2 Sqrt[2 Log[2]], 1}, "exponent" -> {1/4, -2}|>,
  "size" -> <|"width" -> {1, 1}, "half_width" -> {1/2, 1}|>,
  "frequency" -> <|"angular" -> {1, 1}, "cycles" -> {1/(2 Pi), 1}, "period" -> {2 Pi, -1}|>,
  "rabi" -> <|"full" -> {1, 1}, "half" -> {1/2, 1}, "cycles" -> {1/(2 Pi), 1}|>,
  "detuning" -> <|"light_minus_atom" -> {1, 1}, "atom_minus_light" -> {-1, 1}|>,
  "decay" -> <|"population" -> {1, 1}, "amplitude" -> {1/2, 1}, "lifetime" -> {1, -1}, "half_life" -> {Log[2], -1}, "linewidth" -> {1/(2 Pi), 1}|>,
  "lattice_depth" -> <|"full" -> {1, 1}, "cosine" -> {1/2, 1}|>,
  "measurement" -> <|"jump" -> {1, 1}, "double_commutator" -> {1/2, 1}, "record" -> {4, 1}, "noise" -> {1/4, -1}|>|>;
(* Where a well of width w starts, and its width, as shares of what the book calls its size. *)
layouts = <|"from_zero" -> {0, 1}, "centred" -> {-1/2, 1}, "half_width" -> {-1, 2}|>;
pick[what_, name_, among_] := Lookup[among, Key[name], refuse[what, " must be one of ", StringRiffle[Keys[among], ", "], ", got ", name]]

define[ConventionsConvert, {"value", "quantity", "source", "target"}, "the value of a quantity such as \"gaussian_width\" in the convention source, in the convention target.",
  Module[{name = #quantity, table = pick["quantity", #quantity, translations], a, p, b, q, v = #value},
    {a, p} = pick["source", #source, table]; {b, q} = pick["target", #target, table];
    Which[#source === #target, v, p == q == 1, v b/a,
      True, Scan[Function[one, positive[<|name -> one|>, name]], Flatten[{v}]]; b (v/a)^(q/p)]] &]

defineObject[ConventionsFourier, {"name" -> "symmetric", "sign" -> -1, "hbar" -> 1, "factor" -> None, "scale" -> None},
  "the transform phi(q) = factor Integrate[psi[x] Exp[-I scale q x], x], by a name (\"symmetric\", \"one_sided\", \"forward\", \"cycles\" or \"momentum\") or by its own factor and scale.",
  Module[{a, s},
    positive[#, "hbar"];
    If[Not[MemberQ[{-1, 1}, #sign]], refuse["sign must be -1 or 1, got ", #sign]];
    {a, s} = pick["name", #name, <|"symmetric" -> {1/Sqrt[2 Pi], 1}, "one_sided" -> {1, 1}, "forward" -> {1/(2 Pi), 1}, "cycles" -> {1, 2 Pi}, "momentum" -> {1/Sqrt[2 Pi #hbar], 1/#hbar}|>];
    If[#factor =!= None, a = #factor]; s = -#sign If[#scale === None, s, #scale];
    positive[<|"factor" -> a|>, "factor"];
    If[wrong[s, realQ[#] && # != 0 &], refuse["scale must be a finite number other than 0, got ", s]];
    <|"factor" -> a, "scale" -> s, "inverse" -> Abs[s]/(2 Pi a), "weight" -> Abs[s]/(2 Pi a^2)|>] &]
member[ConventionsFourier, "from_core", {"k", "phi"}, <|"q" -> #k/#scale, "phi" -> #phi #factor Sqrt[2 Pi]|> &]
member[ConventionsFourier, "to_core", {"q", "phi"}, <|"k" -> #q #scale, "phi" -> #phi/(#factor Sqrt[2 Pi])|> &]

(* A well of the library, seen from other axes: x of the library is x + shift, and its energy E - lift. *)
defineObject[ConventionsInfiniteWell, {"size", "layout" -> "from_zero", "m" -> 1, "hbar" -> 1},
  "the infinite well of this size: its width from 0 (\"from_zero\") or about 0 (\"centred\"), or half its width about 0 (\"half_width\"). About 0 the states are Cos for odd n and +Sin for even n.",
  Module[{start, width},
    {start, width} = pick["layout", #layout, layouts];
    positive[#, "size", "m", "hbar"];
    <|"n_min" -> 1, "core" -> WellsInfinite[width #size, #m, #hbar], "left" -> start #size, "right" -> (start + width) #size, "shift" -> -start #size, "lift" -> 0, "m" -> #m, "hbar" -> #hbar,
      "flips" -> #layout =!= "from_zero"|>] &]
signOf[p_, n_] := If[p["flips"], (-1)^Quotient[n, 2], 1]
Scan[Function[name, member[ConventionsInfiniteWell, name, {"n"}, #core[name, #n] &]], {"k", "energy", "sigma_x", "sigma_p"}]
member[ConventionsInfiniteWell, "psi", {"n", "x"}, (signOf[#, #n] #core["psi", #n, #x + #shift]) &]
member[ConventionsInfiniteWell, "mean_x", {"n"}, (#core["mean_x", #n] - #shift) &]
member[ConventionsInfiniteWell, "x_matrix", {"i", "j"}, (signOf[#, #i] signOf[#, #j] #core["x_matrix", #i, #j] - If[TrueQ[#i == #j], #shift, 0]) &]

defineObject[ConventionsFiniteWell, {"V0", "size", "layout" -> "half_width", "zero" -> "rim", "m" -> 1, "hbar" -> 1},
  "the finite well of this size, laid out as ConventionsInfiniteWell has it. Its energy is 0 at the \"rim\", as in WellsFinite, or at the \"bottom\".",
  Module[{start, width, lift, core},
    {start, width} = pick["layout", #layout, layouts];
    lift = pick["zero", #zero, <|"rim" -> 0, "bottom" -> 1|>];
    positive[#, "V0", "size", "m", "hbar"];
    core = WellsFinite[#V0, width #size/2, #m, #hbar];
    <|"n_min" -> 1, "core" -> core, "left" -> start #size, "right" -> (start + width) #size, "shift" -> -(start + width/2) #size, "lift" -> lift #V0, "m" -> #m, "hbar" -> #hbar,
      "count" -> core["count"]|>] &]
member[ConventionsFiniteWell, "energy", {"n"}, (#core["energy", #n] + #lift) &]
member[ConventionsFiniteWell, "psi", {"n", "x"}, #core["psi", #n, #x + #shift] &]
