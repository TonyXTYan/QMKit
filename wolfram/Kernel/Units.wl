(* ::Package:: *)

(* Bundles of constants to pass to the constructors, and a converter between them (CODATA 2022). h, c, e and k_B are exact, and so is what is
   made of them. *)

planck = 662607015 10^-42; light = 299792458; charge = 1602176634 10^-28; boltzmann = 1380649 10^-29; electron = 9.1093837139*^-31;
dalton = 1.66053906892*^-27; bohr = 5.29177210544*^-11; hartree = 4.359744722206*^-18; action = planck/(2 Pi);

UnitsNatural::usage = "UnitsNatural has hbar and m equal to 1.";
UnitsNatural = <|"name" -> "natural", "hbar" -> 1, "h" -> 2 Pi, "c" -> 1, "m_e" -> 1, "length" -> "1", "time" -> "1", "energy" -> "1", "mass" -> "1",
  "k_B" -> 1, "m_u" -> None, "temperature" -> "1", "ones" -> {"hbar", "m"}, "scale" -> None|>;

UnitsSI::usage = "UnitsSI has the constants in SI units: UnitsSI[\"hbar\"].";
UnitsSI = <|"name" -> "SI", "hbar" -> planck/(2 Pi), "h" -> planck, "c" -> light, "m_e" -> electron,
  "length" -> "m", "time" -> "s", "energy" -> "J", "mass" -> "kg", "k_B" -> boltzmann, "m_u" -> dalton, "temperature" -> "K", "ones" -> {}, "scale" -> {1, 1, 1, 1}|>;

UnitsEVNMFS::usage = "UnitsEVNMFS has the constants in electronvolts, nanometres and femtoseconds.";
UnitsEVNMFS = <|"name" -> "eV-nm-fs", "hbar" -> planck/(2 Pi charge) 10^15, "h" -> planck/charge 10^15, "c" -> light/10^6,
  "m_e" -> electron light^2/charge/(light/10^6)^2, "length" -> "nm", "time" -> "fs", "energy" -> "eV", "mass" -> "eV fs^2/nm^2",
  "k_B" -> boltzmann/charge, "m_u" -> dalton light^2/charge/(light/10^6)^2, "temperature" -> "K", "ones" -> {}, "scale" -> {charge 10^-12, 10^-9, 10^-15, 1}|>;

(* The constants in units of these sizes, in kg, m, s and K. `exact` holds those that are 1 by definition and not by a division that rounds. *)
unitSystem[name_, scale : {kg_, metre_, second_, kelvin_}, labels_, ones_, exact_] := Join[
  <|"name" -> name, "hbar" -> action second/(kg metre^2), "h" -> If[Lookup[exact, "hbar"] === 1, 2 Pi, planck second/(kg metre^2)],
    "c" -> light second/metre, "m_e" -> electron/kg|>,
  AssociationThread[{"length", "time", "energy", "mass"}, Most[labels]],
  <|"k_B" -> boltzmann kelvin second^2/(kg metre^2), "m_u" -> dalton/kg, "temperature" -> Last[labels], "ones" -> ones, "scale" -> scale|>, exact]

UnitsAtomic::usage = "UnitsAtomic has hbar, m_e, e and 4 Pi eps0 equal to 1: lengths in Bohr radii and energies in hartrees.";
UnitsAtomic = N[unitSystem["atomic", {action^2/bohr^2/hartree, bohr, action/hartree, 1}, {"a0", "hbar/Eh", "Eh", "m_e", "K"}, {"hbar", "m_e", "e", "4 pi eps0"}, <|"hbar" -> 1, "m_e" -> 1|>]];

UnitsLabAtom::usage = "UnitsLabAtom has the constants in micrometres, milliseconds, atomic mass units and nanokelvin.";
UnitsLabAtom = N[unitSystem["lab-atom", {dalton, 10^-6, 10^-3, 10^-9}, {"um", "ms", "u um^2/ms^2", "u", "nK"}, {}, <|"m_u" -> 1|>]];

define[UnitsRelativistic, {"energy"}, "the units with hbar = c = k_B = 1 and energies in \"eV\", \"keV\", \"MeV\", \"GeV\" or \"TeV\".",
  Module[{e = #energy, joule},
    joule = charge Lookup[<|"eV" -> 1, "keV" -> 10^3, "MeV" -> 10^6, "GeV" -> 10^9, "TeV" -> 10^12|>, Key[e], refuse["energy must be one of eV, keV, MeV, GeV, TeV, got ", e]];
    unitSystem["relativistic " <> e, {joule/light^2, action light/joule, action/joule, joule/boltzmann},
      {"hbar c/" <> e, "hbar/" <> e, e, e <> "/c^2", e <> "/k_B"}, {"hbar", "c", "k_B"}, <|"hbar" -> 1, "c" -> 1, "k_B" -> 1|>]] &]

sizes[base_] := Which[
  Not[AssociationQ[base] && KeyExistsQ[base, "scale"]], refuse["base must be a unit system, got ", base],
  base["scale"] === None, refuse["the ", base["name"], " units leave the sizes of mass and length open; UnitsScaled[m, length, base] sets them"],
  True, base["scale"]]

(* Where hbar = k_B = 1 and a unit of mass is kg, one of length metre. *)
quantumUnits[name_, kg_, metre_, labels_, ones_] := With[{second = kg metre^2/action},
  unitSystem[name, {kg, metre, second, action/second/boltzmann}, labels, ones, <|"hbar" -> 1, "k_B" -> 1|>]]

define[UnitsScaled, {"m", "length", "base" -> UnitsSI}, "the units with hbar = m = k_B = 1 for a particle of mass m, and this length as the unit of length. Both are in the units of base.",
  (positive[#, "m", "length"];
    With[{s = sizes[#base]}, quantumUnits["scaled", #m s[[1]], #length s[[2]],
      {"length", "m length^2/hbar", "hbar^2/(m length^2)", "m", "hbar^2/(m length^2 k_B)"}, {"hbar", "m", "k_B"}]]) &]
define[UnitsRecoil, {"m", "k", "base" -> UnitsSI}, "the units with hbar = k = E_r = k_B = 1, where E_r = hbar^2 k^2/(2 m), so the mass is 1/2. m and k are in the units of base.",
  (positive[#, "m", "k"];
    With[{s = sizes[#base]}, quantumUnits["recoil", 2 #m s[[1]], s[[2]]/#k, {"1/k", "hbar/E_r", "E_r", "2 m", "E_r/k_B"}, {"hbar", "k", "E_r", "k_B"}]]) &]

(* Exponents of mass, length, time and temperature. *)
quantities = <|"mass" -> {1, 0, 0, 0}, "length" -> {0, 1, 0, 0}, "time" -> {0, 0, 1, 0}, "temperature" -> {0, 0, 0, 1}, "energy" -> {1, 2, -2, 0}, "momentum" -> {1, 1, -1, 0},
  "velocity" -> {0, 1, -1, 0}, "acceleration" -> {0, 1, -2, 0}, "force" -> {1, 1, -2, 0}, "wavenumber" -> {0, -1, 0, 0}, "frequency" -> {0, 0, -1, 0}, "action" -> {1, 2, -1, 0}|>;
unitNames = <|"kg" -> {1, "mass"}, "g" -> {10^-3, "mass"}, "u" -> {dalton, "mass"}, "m_e" -> {electron, "mass"}, "m" -> {1, "length"}, "angstrom" -> {10^-10, "length"},
  "a0" -> {bohr, "length"}, "s" -> {1, "time"}, "min" -> {60, "time"}, "Hz" -> {1, "frequency"}, "N" -> {1, "force"}, "J" -> {1, "energy"}, "eV" -> {charge, "energy"},
  "Eh" -> {hartree, "energy"}, "K" -> {1, "temperature"}, "h" -> {planck, "action"}, "hbar" -> {action, "action"}, "c" -> {light, "velocity"}, "k_B" -> {boltzmann, {1, 2, -2, -1}}|>;
prefixes = <|"f" -> 10^-15, "p" -> 10^-12, "n" -> 10^-9, "u" -> 10^-6, "\[Micro]" -> 10^-6, "\[Mu]" -> 10^-6, "m" -> 10^-3, "c" -> 10^-2, "k" -> 10^3, "M" -> 10^6, "G" -> 10^9, "T" -> 10^12|>;
prefixed = {"g", "m", "s", "Hz", "N", "J", "eV", "K"};

(* A unit written like "eV fs^2/nm^2": its size in SI units, and its exponents. *)
readUnit[text_] := Module[{halves = StringSplit[#] & /@ StringSplit[text, "/", All], one},
  If[Length[halves] > 2 || MemberQ[halves, {}], refuse["a unit is written like \"eV fs^2/nm^2\", with one / at most, got \"", text, "\""]];
  one[sign_, "1"] := {1, {0, 0, 0, 0}};
  one[sign_, word_] := Module[{parts, name, n, factor = 1, entry},
    parts = StringCases[word, RegularExpression["^([^^]+)(?:\\^(-?[0-9]+))?$"] -> {"$1", "$2"}];
    {name, n} = If[parts === {}, {word, ""}, First[parts]];
    If[Not[KeyExistsQ[unitNames, name]] && StringLength[name] > 1 && KeyExistsQ[prefixes, StringTake[name, 1]] && MemberQ[prefixed, StringDrop[name, 1]],
      {factor, name} = {prefixes[StringTake[name, 1]], StringDrop[name, 1]}];
    entry = Lookup[unitNames, Key[name], refuse["unknown unit \"", word, "\" in \"", text, "\""]];
    n = sign If[n === "", 1, ToExpression[n]];
    {(factor entry[[1]])^n, n Replace[entry[[2]], q_String :> quantities[q]]}];
  With[{all = Join[one[1, #] & /@ First[halves], If[Length[halves] == 2, one[-1, #] & /@ Last[halves], {}]]},
    {Times @@ all[[All, 1]], Total[all[[All, 2]]]}]]

sizeOf[of_, quantity_, power_] := If[StringQ[of],
  With[{unit = readUnit[of]}, If[AllTrue[unit[[2]] - power, # == 0 &], unit[[1]], refuse["\"", of, "\" is not a unit of ", quantity]]],
  Times @@ (sizes[of]^power)]

define[UnitsConvert, {"value", "quantity", "source", "target"},
  "the value of a quantity, such as \"energy\" or its exponents of mass, length, time and temperature, from the units of source into those of target. Each is a unit system or a unit such as \"nm\" or \"u um^2/ms^2\".",
  Module[{power = #quantity},
    If[StringQ[power], power = Lookup[quantities, Key[power], refuse["quantity must be one of ", StringRiffle[Keys[quantities], ", "], ", or four exponents, got ", power]]];
    If[Not[MatchQ[power, {Repeated[_?(NumericQ[#] && Im[#] == 0 &), {4}]}]], refuse["a quantity is a name or the exponents of mass, length, time and temperature"]];
    #value (sizeOf[#source, #quantity, power]/sizeOf[#target, #quantity, power])] &]
