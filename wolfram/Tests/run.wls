#!/usr/bin/env wolframscript
(* The paclet's tests:  wolframscript -file wolfram/Tests/run.wls  *)

$root = FileNameDrop[ExpandFileName[$InputFileName], -3];
PacletDirectoryLoad[FileNameJoin[{$root, "wolfram"}]];
Needs["QMKit`"];
reports = TestReport[FileNameJoin[{$root, "wolfram", "Tests", #}]] & /@ {"Oracle.wlt", "Properties.wlt", "Examples.wlt"};
Scan[Function[report,
  Print[report["Title"], ": ", report["TestsSucceededCount"], " passed, ", report["TestsFailedCount"], " failed"];
  Scan[Print["  ", #["TestID"], ": got ", Short[#["ActualOutput"], 5], " ", #["ActualMessages"]] &,
    Select[Values[report["TestResults"]], #["Outcome"] =!= "Success" &]]], reports];
Exit[If[AllTrue[reports, #["AllTestsSucceeded"] &], 0, 1]]
