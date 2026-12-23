// Runs one JavaScript implementation, js/qmkit.js or the loader of the WebAssembly build with its .wasm file, on the inputs that
// compare.py sends on stdin, and prints what it gives. The loader has no bare transform, so that case comes back as null there.
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
const [script, wasm] = process.argv.slice(2);
const code = await import(pathToFileURL(script).href);
const qm = wasm ? await code.load(readFileSync(wasm)) : code;
const jobs = JSON.parse(readFileSync(0, "utf8"));
const c = (p) => ({ re: Float64Array.from(p[0]), im: Float64Array.from(p[1]) });
const out = (p) => [Array.from(p.re), Array.from(p.im)];
const does = {
  fft: ({ psi }) => { if (!qm.fft) return null; const p = c(psi); qm.fft(p.re, p.im); return out(p); },
  toK: ({ n, length, center, psi }) => out(qm.Grid.periodic({ n, length, center }).toK(c(psi))),
  fromK: ({ n, length, center, psi }) => out(qm.Grid.periodic({ n, length, center }).fromK(c(psi))),
  step1: ({ n, length, V, dt, m, hbar, steps, mask, psi }) =>
    out(qm.evolve1d.splitStep({ grid: qm.Grid.periodic({ n, length }), V, dt, m, hbar, mask }).step(c(psi), steps)),
  step2: ({ n, length, V, dt, m, hbar, steps, mask, A, psi }) => {
    const absorbed = new Float64Array(n[0] * n[1]);
    const p = qm.evolve2d.splitStep({ grid: qm.Grid2D.periodic({ n, length }), V, dt, m, hbar, mask, A }).step(c(psi), steps, absorbed);
    return [...out(p), Array.from(absorbed)];
  },
  arrow: ({ t1, t2, m, hbar, a, y, b }) => out(qm.paths.kinked({ t1, t2, m, hbar }).arrow(a, Float64Array.from(y), b)),
  opening: ({ t1, t2, m, hbar, a, b, y0, y1 }) => { const z = qm.paths.kinked({ t1, t2, m, hbar }).opening(a, b, y0, y1); return [z.re, z.im]; },
};
console.log(JSON.stringify(jobs.map(([name, args]) => does[name](args))));
