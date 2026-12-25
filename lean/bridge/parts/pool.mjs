// What js_side.mjs does for pool.py.
import { Branches, fold, knock, meets, resting, spreads, wave } from "../../../demos/parts/pool.js";

const real = (all) => [all, all.map(() => 0)];
const endless = 1e9; // for a time that is Infinity in the module
const from = (list) => () => { if (!list.length) throw new Error("more numbers drawn than expected"); return list.shift(); };
const ball = (b) => (b.c ? { ...b, c: Float64Array.from(b.c) } : b);

export default ({ wasm }) => ({
  meets: ({ all }) => (wasm ? null : real(all.map((p) => Math.min(meets(...p), endless)))),
  knock: ({ a, b }) => {
    if (wasm) return null;
    knock(a, b);
    return real([a.vx, a.vy, b.vx, b.vy]);
  },
  spreads: ({ ball: b, sigma, hbar, t, c, run }) => {
    if (wasm) return null;
    const w = wave(b, sigma, hbar);
    return real([...w.c, ...spreads(w.c, t), ...spreads(Float64Array.from(c), t), resting(hbar, run)]);
  },
  fold: ({ x, h }) => (wasm ? null : real(x.map((v) => fold(v, h)))),
  // A wave that rolls towards the right cushion is cut on its way, and here are its beams a little later.
  cut: ({ start, v, sigma, hbar, t, drawn }) => {
    if (wasm) return null;
    const it = new Branches({ balls: [start], v, sigma, hbar, random: from(drawn) });
    it.to(t);
    return real(it.now().flatMap(({ w, balls: [b] }) => [w, b.x, b.y, b.vx, b.vy]));
  },
  // A wave that is all but at rest, at a cushion.
  cushion: ({ b, hbar, t }) => {
    if (wasm) return null;
    const it = new Branches({ balls: [{ x: 0, y: 0 }], v: [0, 0], sigma: 1, hbar, random: from([]) });
    it.list[0].balls = [ball(b)];
    it.to(t);
    const [{ balls: [c] }] = it.now();
    return real([c.x, c.y, c.vx, c.vy, ...c.c]);
  },
  // Branches that lie still, more of them than there is room for.
  thin: ({ weights, most, drawn }) => {
    if (wasm) return null;
    const it = new Branches({ balls: [{ x: 0, y: 0 }], v: [0, 0], sigma: 1, hbar: 1, random: from([drawn]), most });
    it.list = weights.map((w, k) => ({ w, many: 1, t: 0, balls: [{ x: k / 100, y: 0, vx: 0, vy: 0 }], next: null, last: -1 }));
    it.to(0.05);
    const kept = weights.map(() => 0);
    const many = weights.map(() => 0);
    for (const b of it.list) [kept[Math.round(100 * b.balls[0].x)], many[Math.round(100 * b.balls[0].x)]] = [b.w, b.many];
    return real([...kept, ...many]);
  },
  // One tick of the collapse on some waves.
  collapse: ({ weights, waves, hbar, rate, dt, drawn }) => {
    if (wasm) return null;
    const it = new Branches({ balls: [{ x: 0, y: 0 }], v: [0, 0], sigma: 1, hbar, random: from(drawn) });
    it.list = weights.map((w, k) => ({ w, many: 1, t: 0, balls: [ball(waves[k])], next: null, last: -1 }));
    it.collapse(dt, rate);
    return real(it.list.flatMap(({ w, balls: [b] }) => [w, b.x, b.y, b.vx, b.vy, ...b.c]));
  },
});
