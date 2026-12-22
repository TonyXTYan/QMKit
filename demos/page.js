// What the demos on the page share: finding and sizing things, drawing contexts, running only while on screen, turning a view,
// and a 2D scene on its stage.

import { PlainSurface } from "./plain.js";
import { Surface, fit } from "./surface.js";
import { engine } from "./worker.js";

export const $ = (id) => document.getElementById(id);
export const still = matchMedia("(prefers-reduced-motion: reduce)").matches;
export const percent = (p) => `${(100 * Math.min(Math.max(p, 0), 1)).toFixed(1)}%`;
export const count = (n) => n.toLocaleString("en-AU");
export const picked = (name) => document.querySelector(`input[name="${name}"]:checked`).value;

// --- settings survive a reload in this tab ----------------------------------------------------------------------------------
const inputs = [...document.querySelectorAll(".controls input")];
const nameOf = (e) => e.id || `${e.name}:${e.value}`;
try {
  const saved = JSON.parse(sessionStorage.getItem("qmkit-demos") ?? "{}");
  for (const e of inputs) {
    if (!(nameOf(e) in saved)) continue;
    if (e.type === "radio") e.checked = saved[nameOf(e)];
    else e.value = saved[nameOf(e)];
  }
} catch { /* no storage here, so the defaults stand */ }
addEventListener("change", () => {
  try {
    sessionStorage.setItem("qmkit-demos", JSON.stringify(Object.fromEntries(
      inputs.map((e) => [nameOf(e), e.type === "radio" ? e.checked : e.value]))));
  } catch { /* as above */ }
});

// --- what both kinds of picture need --------------------------------------------------------------------------------------------
/** Keeps a canvas at the screen's own resolution, up to `most` pixels per point. True when the size changed. */
export function resize(canvas, most = 2) {
  const ratio = Math.min(devicePixelRatio || 1, most);
  const w = Math.max(1, Math.round(canvas.clientWidth * ratio));
  const h = Math.max(1, Math.round(canvas.clientHeight * ratio));
  if (canvas.width === w && canvas.height === h) return false;
  canvas.width = w;
  canvas.height = h;
  return true;
}
/**
 * What draws on a canvas: `build` makes it from a WebGL 2 context, again if the browser drops the context, and `plain` makes
 * a stand-in from a 2D context where there is no WebGL 2.
 */
export function graphics(canvas, notice, build, plain) {
  const gl = canvas.getContext("webgl2", { antialias: true, alpha: false, powerPreference: "high-performance" });
  const it = { made: null };
  if (!gl) {
    it.made = plain(canvas.getContext("2d", { alpha: false }));
    return it;
  }
  const make = () => {
    try {
      it.made = build(gl);
    } catch (e) {
      console.error(e);
      notice.hidden = false;
      notice.textContent = "This demo's graphics did not start in this browser. The numbers below still run.";
    }
  };
  canvas.addEventListener("webglcontextlost", (e) => {
    e.preventDefault();
    it.made = null;
  });
  canvas.addEventListener("webglcontextrestored", make);
  make();
  return it;
}
/**
 * Calls `tick(seconds)` every frame while any part of the demo that `canvas` belongs to is on screen and the tab is showing.
 * The whole demo and not just its picture: on a narrow screen the numbers sit below the picture, and must run while they are read.
 */
export function whileVisible(canvas, tick) {
  let id = 0;
  let last;
  const loop = (now) => {
    id = requestAnimationFrame(loop);
    // Time is counted from the first frame: a frame's own clock can read earlier than the moment that asked for it.
    tick(Math.min((now - (last ?? now)) / 1000, 0.1));
    last = now;
  };
  new IntersectionObserver((entries) => {
    const entry = entries.at(-1); // several can arrive together, oldest first
    if (entry.isIntersecting && !id) {
      last = undefined;
      id = requestAnimationFrame(loop);
    } else if (!entry.isIntersecting) {
      cancelAnimationFrame(id);
      id = 0;
    }
  }).observe(canvas.closest(".demo"));
}
/** Builds a demo when its section comes near the screen, so that a page of eight costs no more to open than what is looked at. */
export function whenNear(section, build) {
  const watch = new IntersectionObserver((entries) => {
    if (!entries.some((e) => e.isIntersecting)) return;
    watch.disconnect();
    build();
  }, { rootMargin: "600px 0px" });
  watch.observe($(section));
}
export function playButton(button, playing, change) {
  const show = () => (button.textContent = playing ? "Pause" : "Play");
  const set = (to) => {
    playing = to;
    show();
    change(playing);
  };
  button.addEventListener("click", () => set(!playing));
  show();
  return set;
}

/** A worker running worker.js, or the same engine on this thread where module workers are unavailable. */
function simulator(receive) {
  let worker;
  let local;
  const waiting = [];
  const fallBack = () => {
    if (local) return;
    worker = null;
    const run = engine((message) => receive(message));
    local = (message) => setTimeout(() => run(message));
    waiting.splice(0).forEach(local);
  };
  try {
    worker = new Worker(new URL("./worker.js", import.meta.url), { type: "module" });
    worker.onmessage = (e) => {
      waiting.length = 0; // it answers, so nothing needs repeating
      receive(e.data);
    };
    worker.onerror = (e) => {
      if (waiting.length) fallBack();
      else console.error(e.message);
    };
  } catch {
    fallBack();
  }
  return (message, transfer = []) => {
    if (local) return local(message);
    if (message.start) waiting.splice(0, waiting.length, message);
    worker.postMessage(message, transfer);
  };
}

// --- turning a view ---------------------------------------------------------------------------------------------------------------
/** Where a 3D picture is seen from: dragged or turned with the arrow keys, or straight from above where a button asks for it. */
export class Turntable {
  constructor(canvas, { above = null, moved }) {
    Object.assign(this, { yaw: null, pitch: null, above: 0, goal: 0, moved });
    above?.addEventListener("click", () => {
      this.goal = 1 - this.goal;
      above.setAttribute("aria-pressed", String(this.goal === 1));
      if (still) this.above = this.goal;
      moved();
    });
    const turn = (dx, dy) => {
      if (this.yaw === null || this.above > 0) return;
      this.yaw += dx;
      this.pitch = Math.min(Math.max(this.pitch + dy, this.low), this.high);
      moved();
    };
    let from = null;
    canvas.addEventListener("pointerdown", (e) => {
      from = [e.clientX, e.clientY];
      canvas.setPointerCapture(e.pointerId);
    });
    canvas.addEventListener("pointermove", (e) => {
      if (!from) return;
      turn((from[0] - e.clientX) * 0.006, e.pointerType === "touch" ? 0 : (e.clientY - from[1]) * 0.005);
      from = [e.clientX, e.clientY];
    });
    for (const end of ["pointerup", "pointercancel"]) canvas.addEventListener(end, () => (from = null));
    canvas.addEventListener("keydown", (e) => {
      const by = { ArrowLeft: [0.1, 0], ArrowRight: [-0.1, 0], ArrowUp: [0, 0.07], ArrowDown: [0, -0.07] }[e.key];
      if (!by) return;
      e.preventDefault();
      turn(...by);
    });
  }
  low = 0.12;
  high = 1.45;
  /** Moves on towards the view from above, or back. */
  advance(seconds) {
    if (this.above === this.goal) return;
    const step = seconds / 0.7;
    this.above = this.goal ? Math.min(1, this.above + step) : Math.max(0, this.above - step);
    this.moved();
  }
  /** `home` is the view before anyone turns it. `flat` runs from 0, the turned view, to 1, straight down. */
  angles(home) {
    this.yaw ??= home.yaw;
    this.pitch ??= home.pitch;
    const s = this.above * this.above * (3 - 2 * this.above);
    return { yaw: this.yaw * (1 - s) + (home.above ?? 0) * s, pitch: this.pitch * (1 - s) + 1.5706 * s, flat: s };
  }
}
/** For a picture that has only one view: nothing to turn, and words that say what it is. */
export function onlyFlat(canvas, notice, above = null) {
  if (above) above.hidden = true;
  canvas.removeAttribute("tabindex");
  canvas.setAttribute("aria-label", canvas.dataset.flat);
  canvas.style.cursor = "default";
  notice.textContent = notice.dataset.flat;
  notice.classList.add("small");
  notice.hidden = false;
}

// --- a 2D scene on its stage --------------------------------------------------------------------------------------------------------
export class Stage {
  constructor({ key, kind, speed, view, relief, gain, cut, corners, params, onScene, onFrame, onPass }) {
    Object.assign(this, { kind, speed, view, relief, gain, corners, params, onScene, onFrame, onPass });
    this.canvas = $(`${key}-view`);
    const notice = $(`${key}-notice`);
    this.graphics = graphics(this.canvas, notice, (gl) => {
      const surface = new Surface(gl, { cut });
      this.dirty = true;
      if (this.scene) queueMicrotask(() => this.#dress());
      return surface;
    }, (context) => new PlainSurface(context, { cut }));
    this.playing = !still;
    this.run = 0;
    this.busy = false;
    this.owed = 0;
    this.rest = 0;
    this.post = simulator((m) => this.#receive(m));
    this.play = playButton($(`${key}-play`), this.playing, (p) => (this.playing = p));
    const above = $(`${key}-above`);
    this.turntable = new Turntable(this.canvas, { above, moved: () => (this.dirty = true) });
    if (this.surface?.flat) onlyFlat(this.canvas, notice, above);
    this.restart();
    whileVisible(this.canvas, (s) => this.#tick(s));
  }
  get surface() {
    return this.graphics.made;
  }
  restart() {
    this.run++;
    this.busy = true;
    this.owed = 0;
    this.rest = 0;
    this.finished = false;
    // While paused, show a moment when something is happening rather than the start.
    this.preview = !this.playing;
    this.post({ start: { kind: this.kind, params: this.params() }, run: this.run });
  }
  #dress() {
    const solids = this.onScene(this.scene, this.surface);
    if (!this.surface) return;
    this.surface.setSolids(solids);
    if (this.last) this.surface.setField(this.scene.grid, this.last);
    this.dirty = true;
  }
  #receive(message) {
    if (message.run !== this.run) return;
    if (message.scene) {
      this.scene = message.scene;
      this.last = null;
      this.#dress();
      return;
    }
    this.busy = false;
    this.last = message.data;
    this.surface?.setField(this.scene.grid, message.data);
    this.onFrame(message, this.scene);
    this.finished = message.done;
    if (message.done) this.onPass?.(message, this.scene);
    this.dirty = true;
    if (this.preview) {
      this.preview = false;
      this.#ask(Math.round((0.38 * this.scene.tEnd) / this.scene.dt));
    }
  }
  #ask(steps) {
    this.busy = true;
    this.post({ steps, run: this.run });
  }
  #tick(seconds) {
    if (this.playing && this.scene) {
      if (this.finished) {
        this.rest += seconds;
        if (this.rest > 0.8) this.restart();
      } else if (!this.busy) {
        this.owed += (seconds * this.speed(this.scene)) / this.scene.dt;
        const steps = Math.min(Math.floor(this.owed), 8);
        if (steps > 0) {
          this.owed = Math.min(this.owed - steps, 2);
          this.#ask(steps);
        }
      } else {
        this.owed = Math.min(this.owed + (seconds * this.speed(this.scene)) / this.scene.dt, 8);
      }
    }
    this.turntable.advance(seconds);
    if (resize(this.canvas)) this.dirty = true;
    if (this.dirty) this.#draw();
  }
  #draw() {
    this.dirty = false;
    const { width, height } = this.canvas;
    if (!this.surface || !this.scene) return;
    const aspect = width / height;
    const home = this.view(aspect);
    const dotSize = 2.6 * Math.min(devicePixelRatio || 1, 2);
    if (this.surface.flat) {
      this.surface.draw({ width, height, yaw: home.above, points: this.corners(0), gain: this.gain, dotSize });
      return;
    }
    const { yaw, pitch, flat } = this.turntable.angles(home);
    const view = fit(this.corners(1 - flat), { yaw, pitch, aspect });
    this.surface.draw({ width, height, view, relief: this.relief * (1 - flat), gain: this.gain, dotSize });
  }
}
/** Restarts a stage a moment after the last change, so that dragging a slider does not queue up work. */
export function onChange(form, stage, show) {
  let timer = 0;
  form.addEventListener("submit", (e) => e.preventDefault());
  form.addEventListener("input", (e) => {
    show();
    if (e.target.name.endsWith("-rate")) return;
    clearTimeout(timer);
    timer = setTimeout(() => stage.restart(), 120);
  });
}
export const box = (x0, x1, y0, y1, h0, h1 = h0) => {
  const out = [];
  for (const y of [y0, y1]) out.push([x0, y, 0], [x0, y, h0], [x1, y, 0], [x1, y, h1]);
  return out;
};
export const slab = (x0, x1, y0, y1, height) => ({ outline: [[x0, y0], [x1, y0], [x1, y1], [x0, y1]], height });
/** Puts small labels over a picture. `places` pairs each element with a point from −1 to 1 across and up, or null to hide it. */
export function pin(places) {
  for (const [label, at] of places) {
    label.hidden = !at || Math.abs(at[0]) > 1 || Math.abs(at[1]) > 1;
    if (label.hidden) continue;
    label.style.left = `${(50 * (1 + at[0])).toFixed(2)}%`;
    label.style.top = `${(50 * (1 - at[1])).toFixed(2)}%`;
  }
}
/** A chart's canvas, sized and cleared: its context, its size in points, and what turns points into the canvas's own pixels. */
export function chartOn(canvas) {
  resize(canvas);
  const c = canvas.getContext("2d");
  const ratio = canvas.width / Math.max(canvas.clientWidth, 1);
  c.setTransform(1, 0, 0, 1, 0, 0);
  c.clearRect(0, 0, canvas.width, canvas.height);
  c.setTransform(ratio, 0, 0, ratio, 0, 0);
  c.lineJoin = "round";
  c.font = "13px -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif";
  return { c, w: canvas.width / ratio, h: canvas.height / ratio };
}
export function polyline(c, points, style, width = 2, dash = []) {
  c.beginPath();
  points.forEach(([x, y], i) => c[i ? "lineTo" : "moveTo"](x, y));
  c.setLineDash(dash);
  c.strokeStyle = style;
  c.lineWidth = width;
  c.stroke();
  c.setLineDash([]);
}
