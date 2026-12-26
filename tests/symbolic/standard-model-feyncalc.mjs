// Optional independent comparison against FeynCalc + FeynArts in Mathematica.
// Export only: node tests/symbolic/standard-model-feyncalc.mjs --export-only [WORK_FOLDER]
// Execute:     node tests/symbolic/standard-model-feyncalc.mjs [WORK_FOLDER]
// Set WOLFRAMSCRIPT to the executable path. No licence or package is installed by this script.
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { resolve, join } from "node:path";
import { createHash } from "node:crypto";
import { expected, handoff } from "../../demos/parts/handoff.js";
import { GOALS } from "../../demos/parts/feynman-sandbox.js";

// A fixed thirteen-case regression set spanning interference, identical particles, colour,
// massive vectors, CKM, widths and a three-body decay. Not a record of past cloud runs.
const ids = ["bhabha", "moller", "muons", "compton", "photons", "creation", "emu", "drellyan", "gluons", "glue", "pairs", "top", "muon"];
const ANGLE = 1.1;
const RTOL = 1e-10;
const args = process.argv.slice(2);
const exportOnly = args[0] === "--export-only";
if (exportOnly) args.shift();
if (args.length > 1 || args[0]?.startsWith("-")) throw new Error("usage: node tests/symbolic/standard-model-feyncalc.mjs [--export-only] [WORK_FOLDER]");
const parent = args.length ? resolve(args[0]) : tmpdir();
mkdirSync(parent, { recursive: true });
const work = mkdtempSync(join(parent, "qmkit-feyncalc-"));

const cases = ids.map((id) => {
  const goal = GOALS.find((g) => g.id === id);
  if (!goal) throw new Error("No sandbox goal " + id);
  const { ins, outs, E } = goal;
  const opts = { E, angle: ANGLE };
  const exported = handoff("feyncalc", ins, outs, opts);
  const { mean, momenta } = expected(ins, outs, opts);
  if (!exported || !Number.isFinite(mean) || mean <= 0) throw new Error("No finite positive matrix element for " + id);
  const file = join(work, exported.file);
  // Save the exact file the lab produces, suitable for running in the desktop front end.
  writeFileSync(file, exported.text);
  // The command-line variant omits only the front-end drawing and captures the same final expression.
  const drawing = /^Paint\[diagrams, Numbering -> Simple, SheetHeader -> None\];$/m;
  const finalExpression = /^FCE\[squared\] \/\/. numbers$/m;
  if (!drawing.test(exported.text) || !finalExpression.test(exported.text)) throw new Error("Export structure changed for " + id);
  const script = file.replace(/\.wl$/, ".wls");
  writeFileSync(script, exported.text.replace(drawing, "").replace(finalExpression, "answer = FCE[squared] //. numbers;") +
    '\nIf[!NumberQ[N[answer]], Print["QMKIT_FC_ERROR: result is not numeric"]; Exit[2]];\n' +
    'Print["QMKIT_FC_VERSION ", $Version, " / ", $FeynCalcVersion];\n' +
    'Print["QMKIT_FC_RESULT ", InputForm[N[Re[answer]]], " ", InputForm[N[Im[answer]]]];\n');
  return { id, ins, outs, E, angle: ANGLE, mean, momenta, file: exported.file, script,
    sha256: createHash("sha256").update(exported.text).digest("hex") };
});
writeFileSync(join(work, "manifest.json"), JSON.stringify({ comparison: "spin/colour averaged |M|^2 at one kinematic point", relativeTolerance: RTOL,
  cases: cases.map(({ script, ...c }) => ({ ...c, script: script.split(/[\\/]/).at(-1) })) }, null, 2) + "\n");
console.log(`${cases.length} exported inputs and manifest: ${work}`);
if (exportOnly) {
  console.log("Export only: FeynCalc has NOT run; no independent comparison has been made.");
} else {
  const executable = process.env.WOLFRAMSCRIPT || "wolframscript";
  const numeric = /^[-+]?(?:\d+(?:\.\d*)?|\.\d+)(?:\x60\d*(?:\.\d+)?)?(?:\*\^[-+]?\d+)?$/;
  function readNumber(s) {
    if (!numeric.test(s)) return NaN;
    return Number(s.replace(/\x60\d*(?:\.\d+)?/, "").replace("*^", "e"));
  }
  let failed = 0;
  for (const c of cases) {
    let log;
    try {
      log = execFileSync(executable, ["-file", c.script], { cwd: work, encoding: "utf8", timeout: 15 * 60 * 1000, maxBuffer: 16 * 1024 * 1024 });
    } catch (err) {
      writeFileSync(join(work, c.id + ".log"), String(err.stdout ?? "") + "\n" + String(err.stderr ?? "") + "\n" + err.message);
      console.error(`FAILED ${c.id}: ${err.message.split("\n")[0]}`);
      if (err.code === "ENOENT") throw new Error("Wolfram executable unavailable. Use --export-only for files; comparisons remain unverified.");
      failed++;
      continue;
    }
    writeFileSync(join(work, c.id + ".log"), log);
    const matches = [...log.matchAll(/^QMKIT_FC_RESULT\s+(\S+)\s+(\S+)\s*$/gm)];
    const [re, im] = matches.length === 1 ? matches[0].slice(1).map(readNumber) : [NaN, NaN];
    const off = Math.hypot(re - c.mean, im) / c.mean;
    const ok = Number.isFinite(off) && off <= RTOL;
    if (!ok) failed++;
    console.log(`${ok ? "ok" : "FAILED"} ${c.id}: lab ${c.mean}, FeynCalc ${re} + ${im} i; relative error ${off}`);
  }
  console.log(`${cases.length - failed}/${cases.length} independent comparisons passed`);
  process.exitCode = failed ? 1 : 0;
}
