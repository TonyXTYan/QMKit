// Holds the Standard Model lab against MadGraph5_aMC@NLO, which shares no code with it:
//     node tests/symbolic/standard-model-madgraph.mjs PATH_TO_MADGRAPH [WORK_FOLDER]
//
// MadGraph writes a program for each reaction, with all its tree diagrams. Here each gets the lab's masses, strengths and momenta, and |ℳ|² has to come out the same for every
// choice of helicities, added up over colours. It needs python3 and gfortran, and takes some minutes, so it is no part of tools/check_all.sh. Nothing in QMKit rests on it.
import { execFile, execFileSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { promisify } from "node:util";
import { expected, madCard, madProcess } from "../../demos/parts/handoff.js";
import { GOALS } from "../../demos/parts/feynman-sandbox.js";
import { helicities, reactionOf, squared, total } from "../../demos/parts/feynman.js";
import { CKM, MZ, kindOf, strong } from "../../demos/parts/standard-model.js";

const [mg, folder] = process.argv.slice(2);
if (!mg) throw new Error("usage: node tests/symbolic/standard-model-madgraph.mjs PATH_TO_MADGRAPH [WORK_FOLDER]");
const run = promisify(execFile);
const work = folder ? resolve(folder) : mkdtempSync(join(tmpdir(), "madgraph-"));
mkdirSync(work, { recursive: true });
const ANGLE = 1.1;
const split = (text) => text.split(" > ").map((s) => s.split(" "));
const REACTIONS = [
  ...GOALS.map(({ ins, outs, E }) => [ins, outs, E]),
  ...[
    ["e e~ > ve ve~", 300], ["e ve~ > m vm~", 60], ["ve e~ > W+ A", 300], ["l l~ > H H", 700], ["e e~ > b b~", 80], ["b b~ > H Z", 400], ["t t~ > H H", 900], ["u u~ > d d~", 500], ["u d > u d", 500],
    ["d d~ > W+ W-", 700], ["u g > u g", 500], ["u g > u A", 500], ["g g > t t~", 900], ["u d~ > c s~", 500], ["W+ W- > W+ W-", 900], ["W+ W+ > W+ W+", 900], ["W+ W- > A A", 700], ["W+ W- > A Z", 700],
    ["W+ W- > H H", 900], ["Z Z > H H", 900], ["H H > H H", 900], ["H Z > H Z", 700], ["A A > W+ W-", 700], ["e e~ > m m~ A", 200], ["e e~ > u u~ g", 200], ["u u~ > g g g", 800], ["e e~ > W+ W- Z", 600],
    ["e e~ > m m~ e e~", 300], ["H > l l~", null], ["Z > b b~", null], ["W+ > c b~", null],
  ].map(([text, E]) => [...split(text), E]),
];

/** MadGraph's programs of this kind give a W or Z that is passed across its width too, and the lab does not. So those are compared without widths, away from the peaks. */
const across = (d) => d.channel !== "s" && d.channel !== "decay" && d.inner.some((c) => kindOf(c).width);
const cases = REACTIONS.map(([ins, outs, E], i) => {
  const reaction = reactionOf(ins, outs);
  const flat = reaction.diagrams.some(across);
  const it = expected(ins, outs, { E: flat && E === MZ ? 80 : E, angle: ANGLE });
  return { ...it, k: flat ? { ...it.k, widths: false } : it.k, ins, outs, name: `p${i}`, reaction };
});
writeFileSync(join(work, "make.mg5"), [
  "set automatic_html_opening False", "set group_subprocesses False", "import model sm-full",
  ...cases.flatMap((c) => [`generate ${madProcess(c.ins, c.outs)}`, `output standalone ${join(work, c.name)} -f`]), "",
].join("\n"));
// A work folder that has the programs already is used as it is.
if (!cases.every((c) => existsSync(join(work, c.name, "SubProcesses")))) execFileSync("python3", [join(mg, "bin/mg5_aMC"), join(work, "make.mg5")], { cwd: work, stdio: ["ignore", "ignore", "inherit"], maxBuffer: 1e9 });

/** A card like the one that MadGraph wrote, with the lab's numbers in place of its own. */
function card(text, wanted) {
  let block = "";
  const left = new Map(wanted.map(([b, n, v]) => [`${b} ${n}`, v]));
  const out = text.split("\n").map((line) => {
    const head = /^\s*block\s+(\S+)/i.exec(line);
    if (head) block = head[1].toLowerCase();
    const [, decay, n] = /^\s*(decay\s+)?(\d+)\s+\S+/i.exec(line) ?? [];
    const name = `${decay ? "decay" : block} ${n}`;
    if (!left.has(name)) return line;
    const v = left.get(name);
    left.delete(name);
    return `${decay ? "DECAY " : "  "}${n} ${v.toExponential(15)}`;
  });
  if (left.size) throw new Error(`MadGraph has no place for ${[...left.keys()]}`);
  return out.join("\n");
}
const DRIVER = (n, many) => `      PROGRAM ASK
      IMPLICIT NONE
      INTEGER I,J,NHEL(${n},${many})
      REAL*8 P(0:3,${n}),ANS
      COMMON/PROCESS_NHEL/NHEL
      CALL SETPARA('param_card.dat')
      DO I=1,${n}
        READ(*,*) (P(J,I),J=0,3)
      ENDDO
      CALL SMATRIX(P,ANS)
      WRITE(*,*) 'ALL',ANS
      DO I=1,${many}
        CALL SMATRIXHEL(P,I,ANS)
        WRITE(*,*) 'ONE',(NHEL(J,I),J=1,${n}),ANS
      ENDDO
      END
`;
let failed = 0;
let compared = 0;
async function hold(c) {
  const { ins, outs, k, momenta, reaction, energy } = c;
  const codes = [...ins, ...outs];
  const base = join(work, c.name);
  const sub = join(base, "SubProcesses", readdirSync(join(base, "SubProcesses")).find((f) => f.startsWith("P1_")));
  const place = join(base, "Cards/param_card.dat");
  writeFileSync(place, card(readFileSync(place, "utf8"), madCard(k, strong(Math.max(energy, 1)))));
  // It has the mixing of quarks as a series in λ. Here it gets the lab's, which is exact.
  const file = join(base, "Source/MODEL/intparam_definition.inc");
  writeFileSync(file, readFileSync(file, "utf8").replace(/^( +MDL_CKM(\d)X(\d) = )[^\n]*(\n     \$[^\n]*)*/gm, (_, head, i, j) => `${head}DCMPLX(${CKM[`${"uct"[i - 1]}${"dsb"[j - 1]}`].map((v) => v.toExponential(15).replace("e", "D")).join(",")}\n     $ )`));
  const source = readFileSync(join(sub, "matrix.f"), "utf8");
  const many = +/NCOMB=\s*(\d+)/.exec(source)[1];
  const diagrams = +/NGRAPHS=\s*(\d+)/.exec(source)[1];
  writeFileSync(join(sub, "check_sa.f"), DRIVER(codes.length, many));
  await run("make", ["clean"], { cwd: join(base, "Source/MODEL"), maxBuffer: 1e8 });
  await run("make", [], { cwd: join(base, "Source/MODEL"), maxBuffer: 1e8 });
  await run("make", ["check"], { cwd: sub, maxBuffer: 1e8 });
  const said = execFileSync("./check", { cwd: sub, input: momenta.map((p) => p.map((v) => v.toExponential(16)).join(" ")).join("\n") + "\n", encoding: "utf8" }).replaceAll("D", "E").split("\n").map((l) => l.trim().split(/\s+/));
  const alike = Object.values(outs.reduce((n, x) => ({ ...n, [x]: (n[x] ?? 0) + 1 }), {})).reduce((a, n) => a * [1, 1, 2, 6][n], 1);
  const number = (v) => +v.replace(/^([-+]?[\d.]+)([-+]\d+)$/, "$1e$2"); // Fortran leaves out the E before three digits
  const rows = said.filter((r) => r[0] === "ONE");
  const theirs = new Map(rows.map((r) => [r.slice(1, -1).join(" "), number(r.at(-1)) * alike]));
  const list = new Map();
  for (const hels of theirs.keys()) {
    const h = hels.split(" ").map(Number);
    // MadGraph lists both hands of a neutrino. The lab has only the one that there is, so for the other it has nothing, and MadGraph has to have 0.
    list.set(hels, codes.every((code, i) => helicities(code).includes(h[i])) ? total(squared(reaction, momenta, k, { only: h.map((v) => [v]) })) : 0);
  }
  const values = [...theirs.values(), ...list.values()];
  const top = Math.max(...values);
  // Every choice of spins has to be there once, with a number on both sides, and not all of them 0.
  const every = codes.reduce((n, code) => n * (kindOf(code).kind === "neutrino" ? 2 : helicities(code).length), 1);
  const whole = rows.length === many && theirs.size === many && many === every && values.every((v) => Number.isFinite(v) && v > -1e-12 * top) && top > 0;
  let worst = 0;
  let where = whole ? "" : `${rows.length} rows for ${many} choices, or some without a number`;
  for (const [hels, v] of theirs) {
    const off = Math.abs(v - list.get(hels)) / top;
    if (off > worst) [worst, where] = [off, `${hels}: ${v} here ${list.get(hels)}`];
  }
  compared += theirs.size;
  const ok = whole && worst < 1e-6;
  if (!ok) failed++;
  console.log(`${ok ? "ok     " : "FAILED "} ${`${ins.join(" ")} > ${outs.join(" ")}`.padEnd(26)} ${String(energy).padEnd(9)} GeV  ${String(theirs.size).padStart(3)} choices of spins, ${reaction.diagrams.length} and ${diagrams} diagrams, apart by ${worst.toExponential(1)} ${ok ? "" : where}`);
}
const waiting = [...cases];
await Promise.all(Array.from({ length: availableParallelism() }, async () => { while (waiting.length) await hold(waiting.shift()); }));
console.log(`${cases.length} reactions, ${compared} choices of spins, ${failed} wrong`);
process.exit(failed ? 1 : 0);
