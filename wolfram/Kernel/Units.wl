(* ::Package:: *)

(* Bundles of constants to pass to the constructors (CODATA 2022). h, c and e are exact, and so is what is made of them. *)

planck = 662607015 10^-42; light = 299792458; charge = 1602176634 10^-28; electron = 9.1093837139*^-31;

UnitsNatural::usage = "UnitsNatural has hbar and m equal to 1.";
UnitsNatural = <|"name" -> "natural", "hbar" -> 1, "h" -> 2 Pi, "c" -> 1, "m_e" -> 1, "length" -> "1", "time" -> "1", "energy" -> "1", "mass" -> "1"|>;

UnitsSI::usage = "UnitsSI has the constants in SI units: UnitsSI[\"hbar\"].";
UnitsSI = <|"name" -> "SI", "hbar" -> planck/(2 Pi), "h" -> planck, "c" -> light, "m_e" -> electron,
  "length" -> "m", "time" -> "s", "energy" -> "J", "mass" -> "kg"|>;

UnitsEVNMFS::usage = "UnitsEVNMFS has the constants in electronvolts, nanometres and femtoseconds.";
UnitsEVNMFS = <|"name" -> "eV-nm-fs", "hbar" -> planck/(2 Pi charge) 10^15, "h" -> planck/charge 10^15, "c" -> light/10^6,
  "m_e" -> electron light^2/charge/(light/10^6)^2, "length" -> "nm", "time" -> "fs", "energy" -> "eV", "mass" -> "eV fs^2/nm^2"|>;
