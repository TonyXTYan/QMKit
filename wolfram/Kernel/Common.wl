(* ::Package:: *)

(* How functions and objects are defined, called and refused. *)

QMKit::usage = "QMKit` is quantum mechanics for teaching and simulation. The API is spec/api.md in github.com/TonyXTYan/QMKit.";
QMKit::invalid = "`1`";

(* Wrong input leaves through here, from however deep, as one Failure. The far tail of a packet may underflow to 0 without a word. *)
$inside = False;
SetAttributes[guard, HoldAll];
guard[body_] := If[$inside, body, Block[{$inside = True}, Quiet[Catch[body, refused], {General::munfl}]]]
refuse[text__] := With[{all = StringJoin[ToString /@ {text}]},
  Message[QMKit::invalid, all];
  Throw[Failure["InvalidInput", <|"MessageTemplate" -> all|>], refused]]

(* A call's arguments by name: in their order first, then as rules. A setting that has a default stands in the list as name -> default. *)
bind[what_, spec_, given_] := Module[{names, places, rules, all, odd},
  names = Replace[spec, (name_ -> _) :> name, {1}];
  places = TakeWhile[given, Not[MatchQ[#, _String -> _]] &];
  rules = Drop[given, Length[places]];
  If[Length[places] > Length[names], refuse[what, " takes at most ", Length[names], " arguments"]];
  If[Not[MatchQ[rules, {(_String -> _) ...}]], refuse[what, " takes its arguments in order first, then by name"]];
  odd = Complement[Keys[rules], names];
  If[odd =!= {}, refuse[what, " has no setting ", First[odd], "; it has ", StringRiffle[names, ", "]]];
  all = Join[Association[Cases[spec, _Rule]], AssociationThread[Take[names, Length[places]], places], Association[rules]];
  odd = Complement[names, Keys[all]];
  If[odd =!= {}, refuse[what, " needs ", First[odd]]];
  all]

describe[symbol_, spec_, text_] := symbol::usage = StringJoin[
  SymbolName[symbol], "[", StringRiffle[Replace[spec, (name_ -> default_) :> name <> ": " <> ToString[default, InputForm], {1}], ", "], "] gives ", text]

(* A function of the API: its settings and a function of them by name. *)
define[symbol_, spec_, text_, body_] := (
  describe[symbol, spec, text];
  symbol[given___] := guard[body[bind[symbol, spec, {given}]]])

(* Keep intermediate products outside machine range until the final rounding.
   Only promote machine numbers, preserving exact and symbolic formulae. *)
wideProducts[body_][p_] := If[AnyTrue[Values[p], MachineNumberQ],
  N /@ body[Map[If[MachineNumberQ[#], SetPrecision[#, 40], #] &, p]], body[p]]

(* An object: `build` turns the settings into the association that it holds. *)
members[_] = <||>;
defineObject[symbol_, spec_, text_, build_] := (
  describe[symbol, spec, text];
  symbol[data_Association][name_String, given___] := guard[ask[symbol, data, name, {given}]];
  symbol /: MakeBoxes[object : symbol[data_Association], format_] := BoxForm`ArrangeSummaryBox[symbol, object, None,
    BoxForm`SummaryItem[{# <> ": ", data[#]}] & /@ Select[Keys[data], NumberQ[data[#]] || StringQ[data[#]] || AtomQ[data[#]] &],
    {BoxForm`SummaryItem[{"members: ", StringRiffle[Keys[members[symbol]], ", "]}]}, format];
  (* Last, or the definitions above would call it. *)
  symbol[given___] /; Not[MatchQ[{given}, {_Association}]] := guard[symbol[build[bind[symbol, spec, {given}]]]])

(* What belongs to an object. The function gets the object's own values and the call's by name, and the object itself as #self. *)
member[symbol_, name_, spec_, body_] := members[symbol] = Append[members[symbol], name -> {spec, body}]

ask[symbol_, data_, name_, given_] := Which[
  KeyExistsQ[members[symbol], name],
    With[{spec = members[symbol][name][[1]], body = members[symbol][name][[2]]},
      body[Join[data, bind[name, spec, given], <|"self" -> symbol[data]|>]]],
  given === {} && KeyExistsQ[data, name], data[name],
  given === {} && name === "properties", Union[Keys[data], Keys[members[symbol]]],
  True, refuse[symbol, " has no ", name, "; it has ", StringRiffle[Union[Keys[data], Keys[members[symbol]]], ", "]]]

(* Checks. A symbol passes them all, so that formulas stay formulas. *)
wrong[value_, test_] := StringQ[value] || ListQ[value] || MatchQ[value, _DirectedInfinity | Indeterminate] || (NumericQ[value] && Not[TrueQ[test[value]]])
positive[p_, names__] := Scan[If[wrong[p[#], # > 0 &], refuse[#, " must be positive, got ", p[#]]] &, {names}]
nonnegative[p_, names__] := Scan[If[wrong[p[#], # >= 0 &], refuse[#, " must not be negative, got ", p[#]]] &, {names}]
share[p_, names__] := Scan[If[wrong[p[#], 0 <= # <= 1 &], refuse[#, " must lie in [0, 1], got ", p[#]]] &, {names}]
whole[p_, least_, names__] := Scan[
  If[wrong[p[#], Function[v, IntegerQ[v] && v >= least]], refuse[#, " must be a whole number from ", least, ", got ", p[#]]] &, {names}]
within[p_, name_, least_, most_] := If[Not[IntegerQ[p[name]] && least <= p[name] <= most],
  refuse[name, " must be a whole number from ", least, " to ", most, ", got ", p[name]]]
(* Where only a computation will do, a symbol is refused as well. *)
known[p_, names__] := Scan[If[Not[NumericQ[p[#]]], refuse[#, " must be a number, got ", p[#]]] &, {names}]
three[state_, name_] := If[ListQ[state] && Length[state] == 3, state, refuse[name, " is {n, l, m}, got ", state]]

(* A function of one place, or of a list of them. *)
over[f_, x_?ListQ] := f /@ x
over[f_, x_] := f[x]

(* Two axes as the matrices of their coordinates, x down and y across; two single places stay as they are, and one beside a list is an axis too. *)
mesh[x_?ListQ, y_?ListQ] := {Transpose[ConstantArray[x, Length[y]]], ConstantArray[y, Length[x]]}
mesh[x_?ListQ, y_] := mesh[x, {y}]
mesh[x_, y_?ListQ] := mesh[{x}, y]
mesh[x_, y_] := {x, y}

(* The real part of a number that is real but for round-off; a formula is left alone. *)
real[v_?NumericQ] := Re[v]
real[v_?(VectorQ[#, NumericQ] &)] := Re[v]
real[v_] := v

abs2[v_] := Abs[v]^2

(* Recurrences in machine numbers, where the closed form's Gaussian, powers and factorials would vanish or overflow by themselves: `next` makes
   a member from the two before it, the state is now e^power, and what `now` grows by goes into the power. *)
machine[values__] := Precision[{values}] === MachinePrecision && ArrayQ[Flatten[{values}], 1, NumericQ]
climb[steps_, start_, before_, next_] := Module[{last = 0. start, now = start, power = before, size},
  Do[{last, now} = {now, next[j, last, now]};
    If[Mod[j, 8] == 0, size = Abs[now] + Abs[last]; size += 1 - Sign[size]; last /= size; now /= size; power += Log[size]], {j, steps}];
  now Exp[power]]
(* x^n as what `climb` starts from: its sign, and its size as a power of e. *)
raised[x_, 0] := {1. + 0. x, 0. x}
raised[x_, n_] := {Sign[x]^n + 0. x, n Log[Abs[x] + 1. - Abs[Sign[x]]]}

(* The one root of f between two places, to the last digit that the precision has. *)
root[f_, lo_, hi_, digits_: MachinePrecision] := Module[{v},
  Quiet[v /. FindRoot[f[v], {v, lo, hi}, Method -> "Brent", WorkingPrecision -> digits, AccuracyGoal -> Infinity, PrecisionGoal -> digits, MaxIterations -> 500],
    {FindRoot::brmp}]]
