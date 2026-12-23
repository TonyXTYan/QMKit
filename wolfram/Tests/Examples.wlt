(* The Wolfram Language in the documents: whatever a comment says a line gives is what it gives. The blocks of a page run in order and share their
   names, as a reader would run them. In a line such as    well["energy", 1]    (* 4.9348  in units of ... *)    the comment starts with the
   value, and two spaces or its end close it. A number with a decimal point holds to the digits that it states. Anything else has to be the very
   expression that comes out, not only an equal one, since that is what a reader sees. *)

If[Not[StringQ[$root]], $root = FileNameDrop[$TestFileName, -3]; PacletDirectoryLoad[FileNameJoin[{$root, "wolfram"}]]];
Needs["QMKit`"];

numbers[v_Association] := numbers[Values[v]]
numbers[v_List] := Flatten[numbers /@ v]
numbers[v_] := With[{z = N[v]}, If[Head[z] === Complex, {Re[z], Im[z]}, {z}]]
unit[text_] := With[{parts = StringSplit[text, "*^"]},
  10.^(If[Length[parts] == 2, ToExpression[parts[[2]]], 0] - If[StringContainsQ[parts[[1]], "."], StringLength[Last[StringSplit[parts[[1]], ".", All]]], 0])]
agrees[value_, said_] := If[StringContainsQ[said, RegularExpression["\\d\\.\\d"]],
  With[{want = StringCases[StringReplace[said, " - " -> " -"], RegularExpression["-?\\d+(\\.\\d+)?(\\*\\^-?\\d+)?"]], got = numbers[value]},
    Length[want] === Length[got] && VectorQ[got, NumberQ] && And @@ MapThread[Abs[#1 - ToExpression[#2]] <= 0.51 unit[#2] &, {got, want}]],
  value === ToExpression[said]]

(* Line by line until what there is makes a whole expression, then evaluated. What does not agree comes back. *)
wrongIn[block_] := Module[{held = "", value, said, bad = {}},
  Scan[Function[line,
    held = held <> "\n" <> line;
    If[StringTrim[held] =!= "" && SyntaxQ[held],
      value = Quiet[ToExpression[held], QMKit::invalid]; held = "";
      said = StringCases[line, "(* " ~~ Shortest[text__] ~~ ("  " | " *)") :> text, 1];
      If[value =!= Null && said =!= {}, checked++; If[Not[agrees[value, First[said]]], AppendTo[bad, {line, value}]]]]],
    StringSplit[block, "\n"]];
  If[StringTrim[held] =!= "", AppendTo[bad, {held, "is not a whole expression"}]];
  bad]

pages = Join[{FileNameJoin[{"wolfram", "README.md"}]}, FileNameJoin[{"docs", FileNameTake[#]}] & /@ FileNames["*.md", FileNameJoin[{$root, "docs"}]]];
If[ListQ[$pages], pages = Select[pages, MemberQ[$pages, FileBaseName[#]] &]];
Scan[Function[page, With[{blocks = StringCases[Import[FileNameJoin[{$root, page}], "Text", CharacterEncoding -> "UTF-8"], "```wl\n" ~~ Shortest[code__] ~~ "\n```" :> code]},
    If[blocks =!= {},
      VerificationTest[
        Block[{checked = 0, bad, $Context = "Page`", $ContextPath = {"QMKit`", "System`"}},
          bad = Join @@ (wrongIn[StringReplace[#, "PacletDirectoryLoad[" ~~ Shortest[__] ~~ "];" -> ""]] & /@ blocks);
          Quiet[Remove["Page`*"]];
          If[checked == 0, "nothing was compared", bad]],
        {}, TestID -> "examples: " <> page]]]],
  pages]
