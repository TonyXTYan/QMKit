(* ::Package:: *)

(* Grover's search, Shor's algorithm and a gate on two trapped ions. *)

(* -- searching, step by step and between the steps -- *)

defineObject[GroverSearch, {"items", "marked" -> 1}, "a search of so many items, marked of which are right.",
  Module[{angle}, within[#, "items", 1, Infinity]; within[#, "marked", 1, #items];
    angle = ArcSin[Sqrt[#marked/#items]];
    (* The nearest whole step to the top of the first rise; of two that tie, the earlier. *)
    Join[#, <|"angle" -> angle, "best" -> Max[0, Ceiling[N[Pi/(4 angle)] - 1 - 10.^-9]]|>]] &]
member[GroverSearch, "amplitudes", {"steps"}, Module[{part, a, along = Sin[#angle], across = Cos[#angle], marked, rest, even, turn, others = #items - #marked},
  nonnegative[#, "steps"];
  part = #steps - Floor[#steps]; a = (2 Floor[#steps] + 1) #angle;
  (* Along the even sum of the marked items, and along that of the others. *)
  marked = Sin[a] Exp[2 Pi I Min[part, 1/2]]; rest = Cos[a];
  If[part > 1/2,
    even = across rest + along marked; turn = Exp[-2 Pi I (part - 1/2)];
    {marked, rest} = {even along + turn (marked - even along), even across + turn (rest - even across)}];
  <|"marked" -> marked/Sqrt[#marked], "rest" -> If[others == 0, 0, rest/Sqrt[others]]|>] &]
member[GroverSearch, "success", {"steps"}, #marked abs2[#self["amplitudes", #steps]["marked"]] &]
member[GroverSearch, "classical", {"looks"}, (whole[#, 0, "looks"];
  1 - If[#looks > #items - #marked, 0, Binomial[#items - #looks, #marked]/Binomial[#items, #marked]]) &]

(* -- Shor's algorithm for small numbers -- *)

moduli[p_] := (within[p, "modulus", 2, 2^13]; If[KeyExistsQ[p, "base"], within[p, "base", 1, Infinity]])
define[ShorPower, {"base", "exponent", "modulus"}, "base^exponent mod modulus.",
  (moduli[#]; whole[#, 0, "exponent"]; PowerMod[#base, #exponent, #modulus]) &]
define[ShorOrder, {"base", "modulus"}, "the smallest r with base^r = 1 mod modulus.", (moduli[#];
  If[GCD[#base, #modulus] != 1, refuse[#base, " and ", #modulus, " share a factor, so no power of one is 1 modulo the other"]];
  MultiplicativeOrder[#base, #modulus]) &]
define[ShorQubits, {"modulus"}, "the smallest t with 2^t >= modulus^2.", (moduli[#]; IntegerLength[#modulus^2 - 1, 2]) &]
define[ShorConvergents, {"reading", "qubits", "modulus"}, "the convergents {p, q} of reading/2^qubits with q < modulus.",
  (within[#, "qubits", 1, 26]; moduli[#]; within[#, "reading", 0, 2^#qubits - 1];
    With[{most = #modulus}, Select[{Numerator[#], Denominator[#]} & /@ Convergents[#reading/2^#qubits], Last[#] < most &]]) &]
define[ShorPeriod, {"reading", "qubits", "base", "modulus"}, "the period that a reading points to, or 0 where it points to none.",
  (moduli[#]; With[{p = #}, SelectFirst[ShorConvergents[p["reading"], p["qubits"], p["modulus"]][[All, 2]],
    Mod[PowerMod[p["base"], #, p["modulus"]] - 1, p["modulus"]] == 0 &, 0]]) &]
define[ShorFactors, {"base", "period", "modulus"}, "{f, N/f} from GCD[base^(period/2) -+ 1, N], or {} where there is nothing to be had.",
  Module[{f}, moduli[#]; whole[#, 0, "period"]; known[#, "period"];
    If[#period == 0 || OddQ[#period], Return[{}, Module]];
    f = SelectFirst[GCD[PowerMod[#base, #period/2, #modulus] + {-1, 1}, #modulus], With[{most = #modulus}, 1 < # < most &], None];
    If[f === None, {}, Sort[{f, #modulus/f}]]] &]

(* Sin[Pi x] for exact x to the last digit of a machine number. *)
sinPi[x_] := With[{near = Round[x]}, (1 - 2 Mod[near, 2]) Sin[N[Pi] N[x - near]]]
(* The sum of e^(2 Pi i j y/size) over so many teeth: its size with a sign. Readings may be a list. *)
comb[p_, readings_, teeth_] := Module[{y = Mod[p["period"] readings, p["size"]], still},
  still = 1 - Unitize[y];
  still teeth + (1 - still) sinPi[Mod[teeth y, 2 p["size"]]/p["size"]]/sinPi[Mod[y + still, 2 p["size"]]/p["size"]]]
defineObject[ShorRegister, {"period", "qubits"}, "the exponent's register, once the values with this period have been computed beside it.",
  (within[#, "qubits", 1, 26]; within[#, "period", 1, 2^#qubits]; Append[#, "size" -> 2^#qubits]) &]
member[ShorRegister, "teeth", {"offset" -> 0}, (within[#, "offset", 0, #period - 1]; Ceiling[(#size - #offset)/#period]) &]
member[ShorRegister, "amplitude", {"reading", "offset" -> 0, "teeth" -> All}, Module[{p = #, most = #self["teeth", #offset], n, y},
  within[p, "reading", 0, p["size"] - 1];
  n = If[p["teeth"] === All, most, p["teeth"]];
  within[<|"teeth" -> n|>, "teeth", 1, most];
  y = Mod[p["period"] p["reading"], p["size"]];
  N[Exp[I Pi (Mod[(n - 1) y, 2 p["size"]] + 2 Mod[p["offset"] p["reading"], p["size"]])/p["size"]]] comb[p, p["reading"], n]/Sqrt[N[p["size"] n]]] &]
(* So many offsets have one tooth more than the others. *)
chances[p_, readings_] := Module[{few, longer}, {few, longer} = QuotientRemainder[p["size"], p["period"]];
  N[(longer comb[p, readings, few + 1]^2 + (p["period"] - longer) comb[p, readings, few]^2)/p["size"]^2]]
member[ShorRegister, "probability", {"reading"}, (within[#, "reading", 0, #size - 1]; chances[#, #reading]) &]
member[ShorRegister, "probabilities", {}, chances[#, Range[0, #size - 1]] &]
define[ShorChance, {"base", "modulus", "qubits" -> Automatic}, "the chance that one run gives factors.",
  Module[{p = #, t, all},
    t = If[p["qubits"] === Automatic, ShorQubits[p["modulus"]], p["qubits"]];
    all = ShorRegister[ShorOrder[p["base"], p["modulus"]], t]["probabilities"];
    Total[Pick[all, Table[all[[c + 1]] > 10^-15 && ShorFactors[p["base"], ShorPeriod[c, t, p["base"], p["modulus"]], p["modulus"]] =!= {}, {c, 0, 2^t - 1}]]]] &]

(* -- the gate of Soerensen and Moelmer -- *)

defineObject[IonsGate, {"coupling", "detuning", "nbar" -> 0, "heating" -> 0},
  "the gate with a mode that starts with nbar quanta and gains heating of them per unit of time.",
  (positive[#, "coupling"]; If[TrueQ[#detuning == 0], refuse["detuning must not be zero"]]; nonnegative[#, "nbar", "heating"];
    Join[#, <|"radius" -> #coupling/Abs[#detuning], "loop_time" -> 2 Pi/Abs[#detuning]|>]) &]
member[IonsGate, "displacement", {"t"}, -#coupling/#detuning (Exp[I #detuning #t] - 1) &]
member[IonsGate, "phase", {"t"}, #radius^2 (#detuning #t - Sin[#detuning #t]) &]
member[IonsGate, "blur", {"t"}, 4 #radius^2 Sin[#detuning #t/2]^2 (#nbar + 1/2) + 2 #heating #radius^2 (#t - Sin[#detuning #t]/#detuning) &]
member[IonsGate, "populations", {"t"}, Module[{b = #self["blur", #t], even, lean},
  even = (3 + Exp[-4 b])/8; lean = Exp[-b] Cos[#self["phase", #t]]/2;
  <|"both0" -> even + lean, "odd" -> (1 - Exp[-4 b])/4, "both1" -> even - lean|>] &]
member[IonsGate, "fidelity", {"t"}, With[{b = #self["blur", #t]}, (3 + Exp[-4 b] + 4 Exp[-b] Sin[Abs[#self["phase", #t]]])/8] &]
define[IonsDesign, {"coupling", "loops" -> 1}, "the detuning and the time of a gate of so many loops.",
  (positive[#, "coupling"]; whole[#, 1, "loops"];
    <|"detuning" -> 2 #coupling Sqrt[#loops], "time" -> Pi Sqrt[#loops]/#coupling|>) &]
