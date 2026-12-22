import { css, phaseColour } from "./colour.js";
import { SLITS, TUNNEL, carpetState, carpetTexture, electron, returned, sampleRow } from "./sim.js";
import { PlainMap, PlainSurface } from "./plain.js";
import { FlatMap, Surface, fit } from "./surface.js";
import { engine } from "./worker.js";

const $ = (id) => document.getElementById(id);
const still = matchMedia("(prefers-reduced-motion: reduce)").matches;
const percent = (p) => `${(100 * Math.min(Math.max(p, 0), 1)).toFixed(1)}%`;
const count = (n) => n.toLocaleString("en-AU");
const picked = (name) => document.querySelector(`input[name="${name}"]:checked`).value;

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
/** Keeps a canvas at the screen's own resolution, up to two pixels per point. True when the size changed. */
function resize(canvas) {
  const ratio = Math.min(devicePixelRatio || 1, 2);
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
function graphics(canvas, notice, build, plain) {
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
function whileVisible(canvas, tick) {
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
function playButton(button, playing, change) {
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

// --- a 2D scene on its stage --------------------------------------------------------------------------------------------------------
class Stage {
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
    this.yaw = null;
    this.above = 0; // 0 is the turned view, 1 straight down
    this.aboveGoal = 0;
    this.playing = !still;
    this.run = 0;
    this.busy = false;
    this.owed = 0;
    this.rest = 0;
    this.post = simulator((m) => this.#receive(m));
    this.#steer();
    this.play = playButton($(`${key}-play`), this.playing, (p) => (this.playing = p));
    const above = $(`${key}-above`);
    above.addEventListener("click", () => {
      this.aboveGoal = 1 - this.aboveGoal;
      above.setAttribute("aria-pressed", String(this.aboveGoal === 1));
      if (still) this.above = this.aboveGoal;
      this.dirty = true;
    });
    if (this.surface?.flat) {
      // Only one view, so nothing to turn. The words for it are in the page.
      above.hidden = true;
      this.canvas.removeAttribute("tabindex");
      this.canvas.setAttribute("aria-label", this.canvas.dataset.flat);
      this.canvas.style.cursor = "default";
      notice.textContent = notice.dataset.flat;
      notice.classList.add("small");
      notice.hidden = false;
    }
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
    if (this.above !== this.aboveGoal) {
      const step = seconds / 0.7;
      this.above = this.aboveGoal ? Math.min(1, this.above + step) : Math.max(0, this.above - step);
      this.dirty = true;
    }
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
    this.yaw ??= home.yaw;
    this.pitch ??= home.pitch;
    const s = this.above * this.above * (3 - 2 * this.above);
    const yaw = this.yaw * (1 - s) + home.above * s;
    const pitch = this.pitch * (1 - s) + 1.5706 * s;
    const view = fit(this.corners(1 - s), { yaw, pitch, aspect });
    this.surface.draw({ width, height, view, relief: this.relief * (1 - s), gain: this.gain, dotSize });
  }
  #steer() {
    const { canvas } = this;
    const turn = (dx, dy) => {
      if (this.yaw === null || this.above > 0) return;
      this.yaw += dx;
      this.pitch = Math.min(Math.max(this.pitch + dy, 0.12), 1.45);
      this.dirty = true;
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
}
/** Restarts a stage a moment after the last change, so that dragging a slider does not queue up work. */
function onChange(form, stage, show) {
  let timer = 0;
  form.addEventListener("submit", (e) => e.preventDefault());
  form.addEventListener("input", (e) => {
    show();
    if (e.target.name === "s-rate") return;
    clearTimeout(timer);
    timer = setTimeout(() => stage.restart(), 120);
  });
}
const box = (x0, x1, y0, y1, h0, h1 = h0) => {
  const out = [];
  for (const y of [y0, y1]) out.push([x0, y, 0], [x0, y, h0], [x1, y, 0], [x1, y, h1]);
  return out;
};
const slab = (x0, x1, y0, y1, height) => ({ outline: [[x0, y0], [x1, y0], [x1, y1], [x0, y1]], height });

// --- tunnelling -----------------------------------------------------------------------------------------------------------------------
{
  const read = () => ({
    shape: picked("t-shape"),
    energy: +$("t-energy").value,
    height: +$("t-height").value,
    size: +$("t-size").value,
    angle: +$("t-angle").value,
  });
  const show = () => {
    const { shape, energy, height, size, angle } = read();
    const pillar = shape === "pillar";
    const forward = energy * Math.cos((angle * Math.PI) / 180) ** 2;
    $("t-energy-o").value = energy.toFixed(1);
    $("t-height-o").value = height.toFixed(2);
    $("t-size-o").value = size.toFixed(2);
    $("t-angle-o").value = `${angle}°`;
    $("t-size-name").textContent = pillar ? "Pillar radius" : "Wall thickness";
    $("t-beyond-name").textContent = pillar ? "past the pillar" : shape === "double" ? "through both walls" : "through the wall";
    $("t-expected-row").hidden = pillar;
    $("t-mark").hidden = pillar;
    $("t-story").textContent = height === 0
      ? "With no wall there is nothing to tunnel through. The packet only spreads as it moves."
      : pillar
        ? "The wave splits round the pillar and the two halves interfere behind it, while rings spread out from the front."
        : shape === "double"
          ? "Two thin walls make a trap. At the right energy the waves inside build up, and the pair lets through more than you would expect from one wall after another."
          : forward < height
            ? "The packet has too little energy to climb the wall, so a classical particle would always bounce. Part of the wave gets through anyway."
            : "The packet has enough energy to clear the wall, so a classical particle would never bounce. Part of the wave turns back anyway.";
  };
  const stage = new Stage({
    key: "t",
    kind: "tunnelling",
    // About the same distance on screen each second, whatever the energy.
    speed: () => 5.2 / Math.sqrt(2 * read().energy),
    view: (aspect) => (aspect > 1 ? { yaw: -0.5, pitch: 0.6, above: 0 } : { yaw: -0.95, pitch: 0.72, above: -Math.PI / 2 }),
    relief: 6,
    gain: 2.2,
    corners: (h) => box(-18, 18, -11, 11, 4.5 * h),
    params: read,
    onScene: ({ edges, expected }) => {
      const { shape, height } = read();
      $("t-expected").textContent = expected === null ? "" : percent(expected);
      $("t-mark").style.left = percent(expected ?? 0);
      if (height === 0) return [];
      const tall = 0.8 + 0.45 * height;
      if (shape === "pillar") {
        const r = edges[1];
        const outline = Array.from({ length: 64 }, (_, i) => [r * Math.cos((i * Math.PI) / 32), r * Math.sin((i * Math.PI) / 32)]);
        return [{ outline, height: tall }];
      }
      const reach = TUNNEL.length[1] / 2;
      return edges.flatMap((e, i) => (i % 2 ? [] : [slab(e, edges[i + 1], -reach, reach, tall)]));
    },
    onFrame: ({ shares }) => {
      $("t-beyond").textContent = percent(shares.beyond);
      $("t-inside").textContent = percent(shares.inside);
      $("t-before").textContent = percent(shares.before);
      $("t-bar").style.width = percent(shares.beyond);
    },
  });
  onChange($("t-form"), stage, show);
  $("t-again").addEventListener("click", () => {
    stage.play(true);
    stage.restart();
  });
  show();
}

// --- double slit ------------------------------------------------------------------------------------------------------------------------
{
  const ROOM = 60000; // dots drawn; past that the chart still counts
  const REACH = 24; // half the width of the screen
  const TALL = 9;
  const BINS = 72;
  const dots = new Float32Array(3 * ROOM);
  let hits = 0;
  let fired = 0;
  let bins = new Float64Array(BINS);
  let pass = null; // where this pass has got to: thresholds still to be crossed, and what has arrived
  let whole = null; // the finished distribution, once one pass has shown it

  const read = () => ({
    open: picked("s-open"),
    separation: +$("s-separation").value,
    width: +$("s-width").value,
    k: (2 * Math.PI) / +$("s-wave").value,
  });
  const show = () => {
    const p = read();
    $("s-separation-o").value = p.separation.toFixed(2);
    $("s-width-o").value = p.width.toFixed(1);
    $("s-wave-o").value = (+$("s-wave").value).toFixed(2);
  };
  const clear = () => {
    hits = 0;
    fired = 0;
    bins = new Float64Array(BINS);
    stage?.surface?.setDots(dots, 0);
    tell();
  };
  const tell = () => {
    $("s-hits").textContent = count(hits);
    $("s-fired").textContent = count(fired);
    chart();
  };
  const land = (weights, total, n, { y, dy }) => {
    for (let i = 0; i < n; i++) {
      const at = sampleRow(weights, total, y, dy);
      if (Math.abs(at) > REACH) continue; // beyond the ends of the screen: a miss
      if (hits < ROOM) dots.set([SLITS.screen, at, 0.35 + (TALL - 0.7) * Math.random()], 3 * hits);
      bins[Math.min(BINS - 1, Math.floor(((at + REACH) / (2 * REACH)) * BINS))]++;
      hits++;
    }
  };
  let grid = null;
  const chart = () => {
    const canvas = $("s-chart");
    resize(canvas);
    const c = canvas.getContext("2d");
    const { width: w, height: h } = canvas;
    const ratio = w / Math.max(canvas.clientWidth, 1);
    c.clearRect(0, 0, w, h);
    c.fillStyle = "#5d5a6b";
    c.fillRect(0, h - ratio, w, ratio);
    const curve = whole ?? pass?.arrived;
    if (!grid || !curve) return;
    // The line is the chance of a dot per bin, scaled to the dots counted so far.
    const total = curve.reduce((s, v) => s + v, 0);
    const scale = (hits || 1) / Math.max(total, 1e-12);
    const perBin = (2 * REACH) / BINS / grid.dy;
    const line = [];
    for (let j = 0; j < grid.ny; j++) {
      if (Math.abs(grid.y[j]) <= REACH) line.push([((grid.y[j] + REACH) / (2 * REACH)) * w, curve[j] * scale * perBin]);
    }
    const top = Math.max(...bins, ...line.map((p) => p[1]), 1e-9) * 1.06;
    c.fillStyle = "#8b8798";
    const step = w / BINS;
    bins.forEach((n, i) => c.fillRect(i * step + 0.5 * ratio, h - ratio - (n / top) * (h - 4 * ratio), step - ratio, (n / top) * (h - 4 * ratio)));
    if (total < 1e-6) return;
    c.beginPath();
    line.forEach(([x, v], i) => c[i ? "lineTo" : "moveTo"](x, h - ratio - (v / top) * (h - 4 * ratio)));
    c.strokeStyle = "#fff";
    c.lineWidth = 2 * ratio;
    c.lineJoin = "round";
    c.stroke();
  };
  let shape = "";
  const stage = new Stage({
    key: "s",
    kind: "slits",
    speed: () => 5.6 / read().k,
    view: (aspect) => (aspect > 1 ? { yaw: -0.78, pitch: 0.5, above: 0 } : { yaw: -0.9, pitch: 0.62, above: -Math.PI / 2 }),
    relief: 5,
    gain: 4,
    cut: SLITS.screen,
    corners: (h) => [...box(-15, 0, -REACH + 6, REACH - 6, 2 * h), ...box(SLITS.screen, SLITS.screen, -REACH, REACH, TALL * h)],
    params: read,
    onScene: (scene, surface) => {
      grid = scene.grid;
      const now = JSON.stringify(read());
      if (now !== shape) {
        shape = now;
        whole = null;
        clear();
      }
      $("s-fringe").textContent = read().open === "both" ? scene.fringe.toFixed(1) : "one slit, no fringes";
      surface?.setScreen(SLITS.screen, -REACH, REACH, TALL);
      surface?.setDots(dots, Math.min(hits, ROOM));
      const [a, b] = SLITS.wall;
      const walls = [];
      let from = -REACH;
      for (const [lo, hi] of [...scene.slits].sort((p, q) => p[0] - q[0])) {
        walls.push(slab(a, b, from, lo, 5));
        from = hi;
      }
      return [...walls, slab(a, b, from, REACH, 5)];
    },
    onFrame: ({ clicks }) => {
      if (!pass || pass.run !== stage?.run) {
        // Each particle fired gets a uniform number, and leaves its dot when the total chance of arrival passes it.
        const n = +picked("s-rate");
        pass = { run: stage?.run, left: Array.from({ length: n }, () => Math.random()).sort((p, q) => q - p), sum: 0, arrived: new Float64Array(grid.ny) };
        fired += n;
      }
      const fresh = clicks.map((v, j) => Math.max(v - pass.arrived[j], 0));
      const total = fresh.reduce((s, v) => s + v, 0);
      pass.sum += total;
      pass.arrived = clicks;
      let n = 0;
      while (pass.left.length && pass.left[pass.left.length - 1] < pass.sum) {
        pass.left.pop();
        n++;
      }
      land(fresh, total, n, grid);
      pass.landed ||= n > 0;
      $("s-flight").hidden = pass.landed;
      if (n) stage.surface?.setDots(dots, Math.min(hits, ROOM));
      $("s-line-note").hidden = whole !== null;
      tell();
    },
    onPass: ({ clicks }) => {
      $("s-flight").hidden = true;
      whole = clicks;
      $("s-line-note").hidden = true;
      chart();
    },
  });
  onChange($("s-form"), stage, show);
  $("s-again").addEventListener("click", () => {
    clear();
    stage.restart(); // so that the count of particles fired starts with this pass
  });
  new ResizeObserver(chart).observe($("s-chart"));
  show();
}

// --- quantum carpet -------------------------------------------------------------------------------------------------------------------------
{
  const COLUMNS = 256;
  const GAIN = 0.38;
  const upright = matchMedia("(max-width: 640px)");
  const view = $("c-view");
  const now = $("c-now");
  const line = $("c-line");
  const slider = $("c-time");
  const g = graphics(view, $("c-notice"), (gl) => new FlatMap(gl), (context) => new PlainMap(context));
  let playing = !still;
  let at = still ? 0.25 : 0; // the time shown, as a share of the window
  let state;
  let period;
  let span; // the window, as a share of the period
  let stale = true;
  let moved = true;

  const show = () => {
    const flat = picked("c-start") === "flat";
    for (const id of ["c-place", "c-width", "c-push"]) {
      $(id).disabled = flat;
      $(id).closest("label").classList.toggle("off", flat);
    }
    $("c-place-o").value = (+$("c-place").value).toFixed(2);
    $("c-width-o").value = (+$("c-width").value).toFixed(3);
    $("c-push-o").value = `${$("c-push").value} πħ/L`;
  };
  const weave = () => {
    stale = false;
    const made = carpetState({
      start: picked("c-start"),
      x0: +$("c-place").value,
      sigma: +$("c-width").value,
      momentum: +$("c-push").value,
    });
    ({ state, period } = made);
    span = +picked("c-window");
    $("c-levels").textContent = state.coeffs.length;
    const long = upright.matches ? view.height : view.width;
    const rows = Math.min(Math.max(Math.round(long), 512), 2048);
    if (g.made) g.made.setField(COLUMNS, rows, carpetTexture(state, 0, span * period, rows, COLUMNS));
    const marks = { 1: ["0", "¼ T", "½ T", "¾ T", "T"], 0.5: ["0", "⅛ T", "¼ T", "⅜ T", "½ T"], 0.125: ["0", "T/16", "⅛ T"] }[span];
    $("c-ticks").replaceChildren(...marks.map((text, i) => {
      const li = document.createElement("li");
      li.textContent = text;
      li.style[upright.matches ? "top" : "left"] = `${(100 * i) / (marks.length - 1)}%`;
      return li;
    }));
    moved = true;
  };
  const drawMap = () => {
    g.made?.draw({ width: view.width, height: view.height, upright: upright.matches, phase: picked("c-colour") === "phase", gain: GAIN });
  };
  const drawNow = () => {
    // |Ψ|² at the chosen time, along the same edge of the carpet that position runs along.
    const t = at * span * period;
    const c = now.getContext("2d");
    const { width: w, height: h } = now;
    const across = upright.matches;
    const n = 240;
    const data = carpetTexture(state, t, t, 1, n);
    const long = (across ? w : h) / n;
    const deep = across ? h : w;
    const phase = picked("c-colour") === "phase";
    c.clearRect(0, 0, w, h);
    for (let i = 0; i < n; i++) {
      const [re, im] = [data[2 * i], data[2 * i + 1]];
      const d = re * re + im * im;
      const reach = deep * (1 - Math.exp(-0.16 * d)) * 0.97;
      c.fillStyle = phase ? css(phaseColour(re, im)) : "#dfe2ee";
      // Position runs up the page beside the carpet, as it does in the map.
      if (across) c.fillRect(i * long, h - reach, long + 0.6, reach);
      else c.fillRect(w - reach, h - (i + 1) * long, reach, long + 0.6);
    }
    $("c-back").textContent = percent(returned(state, t));
    $("c-time-o").value = `${(at * span).toFixed(3)} T`;
    slider.value = at;
    line.style[across ? "top" : "left"] = `${100 * at}%`;
    line.style[across ? "left" : "top"] = "0";
  };
  const scrub = (e) => {
    const r = view.getBoundingClientRect();
    const p = upright.matches ? (e.clientY - r.top) / r.height : (e.clientX - r.left) / r.width;
    at = Math.min(Math.max(p, 0), 1);
    moved = true;
  };
  let held = false;
  view.addEventListener("pointerdown", (e) => {
    // Where time runs down the page, a finger's drag is a scroll; a tap still picks a time.
    if (e.pointerType === "touch" && upright.matches) return;
    held = true;
    view.setPointerCapture(e.pointerId);
    scrub(e);
  });
  view.addEventListener("pointermove", (e) => held && scrub(e));
  view.addEventListener("click", scrub);
  for (const end of ["pointerup", "pointercancel"]) view.addEventListener(end, () => (held = false));
  slider.addEventListener("input", () => {
    at = +slider.value;
    moved = true;
  });
  slider.addEventListener("pointerdown", () => (held = true));
  addEventListener("pointerup", () => (held = false));
  playButton($("c-play"), playing, (p) => (playing = p));
  $("c-form").addEventListener("submit", (e) => e.preventDefault());
  $("c-form").addEventListener("input", () => {
    show();
    stale = true;
  });
  upright.addEventListener("change", () => (stale = true));
  view.addEventListener("webglcontextrestored", () => (stale = true));
  show();
  whileVisible(view, (seconds) => {
    if (resize(view)) stale = true;
    if (resize(now)) moved = true;
    if (playing && !held) {
      at = (at + seconds / 28) % 1;
      moved = true;
    }
    if (stale) {
      weave();
      drawMap();
    }
    if (moved) drawNow();
    moved = false;
  });
}

// --- the rest of the page --------------------------------------------------------------------------------------------------------------------------
{
  const c = $("wheel").getContext("2d");
  const r = 36;
  for (let i = 0; i < 180; i++) {
    const a = (i * Math.PI) / 90;
    c.beginPath();
    c.arc(r, r, r - 7, -a - 0.03, -a + 0.03);
    c.strokeStyle = css(phaseColour(Math.cos(a), Math.sin(a)));
    c.lineWidth = 13;
    c.stroke();
  }
  const e = electron(1);
  $("n-energy").textContent = e.energy.toFixed(4);
  $("n-time").textContent = e.time.toFixed(2);
}
