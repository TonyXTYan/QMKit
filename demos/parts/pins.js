// Ten pins and a ball after the first touch: discs that slide and knock one another over, and the score of a game. All of it is
// ordinary mechanics and arithmetic. What decides the first touch is in bowling.js.

/** Pin spots, from the head pin back, with x down the lane. The pins stand 3 apart, as real ones stand 12 inches apart. */
export const SPACING = 3;
export const PINS = [0, 1, 2, 3].flatMap((row) => Array.from({ length: row + 1 }, (_, i) => [row * SPACING * Math.sqrt(0.75), (row / 2 - i) * SPACING]));

/**
 * `ball` and `pin` are radii for what touches what. A falling pin sweeps up more than its own width, so between two pins `reach`
 * counts in place of `pin`. Masses are as in the real game, 15 lb against 3.5 lb. `bounce` is how much of the speed of approach a
 * knock gives back.
 */
export const BODIES = { ball: 0.35, pin: 0.55, reach: 0.86, mass: 4.3, bounce: 0.65, slide: 0.55, dt: 0.01, time: 5 };

/**
 * What falls once the ball touches pin `first`, at the angle `at` round that pin, on its way in the direction `heading` at `speed`.
 * `standing` lists the pins that are up. A pin that is hit at all falls. Gives the pins that went down in order, each as
 * { pin, time, heading }, and with `trace` where everything was, every `every` steps.
 */
export function topple({ standing, first, at, heading, speed, bounce = BODIES.bounce }, { trace = false, every = 2 } = {}) {
  const { ball, pin, reach, mass, slide, dt, time } = BODIES;
  const [px, py] = PINS[first];
  const touch = ball + pin;
  // Body 0 is the ball.
  const bodies = [{ x: px + touch * Math.cos(at), y: py + touch * Math.sin(at), vx: speed * Math.cos(heading), vy: speed * Math.sin(heading), m: mass, up: false }];
  for (const i of standing) bodies.push({ pin: i, x: PINS[i][0], y: PINS[i][1], vx: 0, vy: 0, m: 1, up: true });
  const down = [];
  const path = [];
  const note = () => path.push(bodies.map(({ x, y }) => [x, y]));
  const steps = Math.round(time / dt);
  let over = false; // nothing moves fast enough any more to knock anything down, whether or not the picture still follows it
  for (let s = 0; s <= steps; s++) {
    let moving = false;
    for (let i = 0; i < bodies.length && !over; i++) {
      const a = bodies[i];
      for (let j = i + 1; j < bodies.length; j++) {
        const b = bodies[j];
        if (a.up && b.up) continue;
        const [dx, dy] = [b.x - a.x, b.y - a.y];
        const gap = i === 0 ? touch : 2 * reach;
        // The first touch is a touch by the rules of the game, however the rounding falls.
        const forced = s === 0 && i === 0 && b.pin === first;
        const d = Math.hypot(dx, dy) || 1e-9;
        if (d > gap && !forced) continue;
        const [nx, ny] = [dx / d, dy / d];
        const closing = (a.vx - b.vx) * nx + (a.vy - b.vy) * ny;
        if (closing <= 0 && !forced) continue;
        const push = (Math.max(closing, 0) * (1 + bounce)) / (1 / a.m + 1 / b.m);
        a.vx -= (push / a.m) * nx;
        a.vy -= (push / a.m) * ny;
        b.vx += (push / b.m) * nx;
        b.vy += (push / b.m) * ny;
        for (const it of [a, b]) {
          if (!it.up) continue;
          it.up = false;
          const still = Math.hypot(it.vx, it.vy) < 1e-9;
          down.push({ pin: it.pin, time: s * dt, heading: still ? Math.atan2(ny, nx) : Math.atan2(it.vy, it.vx) });
        }
      }
    }
    if (trace && s % every === 0) note();
    bodies.forEach((it, i) => {
      if (it.up) return;
      const keep = i === 0 ? 1 : Math.exp(-slide * dt);
      it.vx *= keep;
      it.vy *= keep;
      it.x += it.vx * dt;
      it.y += it.vy * dt;
      moving ||= it.x < 12 && Math.abs(it.y) < 8 && Math.hypot(it.vx, it.vy) > 0.3;
    });
    over ||= !moving;
    if (over && !trace) break;
  }
  return trace ? { down, path, step: every * dt, order: standing } : { down };
}

// --- the score --------------------------------------------------------------------------------------------------------------------------
/**
 * A game of ten frames from the pins that fell with each ball: the frames so far as { balls, total }, with `total` null while it
 * waits for later balls, the running `score`, whether the game is `over`, and the frame and ball that come next.
 */
export function score(balls) {
  const frames = [];
  let at = 0;
  let sum = 0;
  for (let f = 0; f < 10 && at < balls.length; f++) {
    const last = f === 9;
    const [a, b, c] = balls.slice(at, at + 3);
    const strike = a === 10;
    const spare = !strike && b !== undefined && a + b === 10;
    const need = strike || spare ? 3 : 2;
    const take = last ? need : strike ? 1 : 2;
    const known = balls.length >= at + need;
    const worth = [a, b, c].slice(0, need).reduce((s, v) => s + (v ?? 0), 0);
    if (known && sum !== null) sum += worth;
    else sum = null;
    const own = balls.slice(at, at + take);
    frames.push({ balls: own, total: sum, done: own.length === take });
    at += take;
  }
  const over = frames.length === 10 && frames[9].done;
  const open = frames.length && !frames.at(-1).done ? frames.at(-1) : null;
  return {
    frames, over,
    score: frames.reduce((s, f) => f.total ?? s, 0),
    frame: over ? 10 : open ? frames.length : Math.min(frames.length + 1, 10),
    ball: over ? 0 : open ? open.balls.length + 1 : 1,
  };
}
/** Whether all ten pins stand again before the next ball, given those thrown so far. */
export function freshRack(balls) {
  const { frames, over } = score(balls);
  const last = frames.at(-1);
  if (!last || over || last.done) return true;
  const [a, b] = last.balls;
  // Only in the tenth frame can a frame go on after all ten have fallen.
  return last.balls.length === 1 ? a === 10 : a === 10 ? b === 10 : a + b === 10;
}

/** A ball's mark on the score sheet: X, / or a number. */
export function marks(balls) {
  let first = null; // what the ball before took of the same ten pins
  return balls.map((n) => {
    const all = (first ?? 0) + n === 10;
    const mark = all ? (first === null ? "X" : "/") : n === 0 ? "–" : String(n);
    first = all || first !== null ? null : n;
    return mark;
  });
}
