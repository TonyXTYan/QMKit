// Runs a scene in a canvas, and in a headset when asked to. The scene says what there is, as plain lists; this file finds out where the
// eyes and the hands are, and has it drawn. In the headset the scene is put in front of the viewer once, and never moves by itself.
//
// A scene has
//   load(gl)                       makes what it needs on the graphics card
//   step(dt, { head, vr })         lets time pass; `head` is where the viewer is, in metres from the middle of the scene
//   bake()                         works out its clouds for this moment
//   things({ head, hot })          { fogs, lines, balls, boards }, each a list for fog.js and things.js. A line or a ball `inside` a
//                                  cloud shows through it.
//                                  `hot` holds the ids of what is pointed at
//   grips()                        what a hand can take hold of, for hands.js
//   buttons({ vr }), tell()        what the page and the board offer and say
//   spin(yaw, pitch), zoom(by)     what a mouse, a finger and keys do to it outside a headset
//   steady                         true if it is not to turn slowly by itself on a page
//   given, tune(values)           if it has settings: what they are at, and takes others
//   size                           [half its width, half its height], in metres, to fit into the canvas

import { board } from "./board.js";
import { Fogs, able, eyeOf } from "./fog.js";
import { Hands, under } from "./hands.js";
import { direction, facing, inverse, length, perspective, place, point, product, sub, times, unit } from "./math.js";
import { Pace } from "./pace.js";
import { Things } from "./things.js";

const FAR = 1.4; // metres from the viewer to the middle of a scene
const FOV = 0.7; // of the canvas, up and down, in radians
const LINE_OF_SIGHT = [0.8, 0.8, 0.86];

const placeOf = ({ transform: { position: p } }) => [p.x, p.y, p.z];

export class Room {
  /** Throws where there is no WebGL 2 that can work out a cloud. `still` leaves the frame loop off, for a film or a test that draws by itself. */
  constructor(canvas, scene, { still = false } = {}) {
    const calm = globalThis.matchMedia?.("(prefers-reduced-motion: reduce)").matches; // then it stands still until Play is pressed
    Object.assign(this, { canvas, scene, still, playing: !still && !calm, speed: 1, sharp: null }); // `sharp` keeps the clouds of a page at one share of its pixels
    const gl = (this.gl = canvas.getContext("webgl2", { alpha: false, antialias: true, xrCompatible: true, powerPreference: "high-performance" }));
    if (!gl || !able(gl)) throw new Error("These clouds need WebGL 2 with half-float pictures, which this browser does not offer.");
    this.hands = new Hands(() => this.#grips());
    this.events = { change: new Set(), session: new Set() };
    this.session = null;
    this.hot = new Set(); // what is pointed at now
    this.free = true; // turns slowly by itself until someone takes hold of it
    this.#load();
    canvas.addEventListener("webglcontextlost", (e) => e.preventDefault());
    canvas.addEventListener("webglcontextrestored", () => able(gl) && this.#load());
    this.#mouse();
    this.watch = new IntersectionObserver(([it]) => {
      this.seen = it.isIntersecting;
      this.#wake();
    });
    this.watch.observe(canvas);
    document.addEventListener("visibilitychange", () => this.#wake());
    this.pace = new Pace({ rate: 60, most: 0.8 });
  }
  on(name, f) {
    this.events[name].add(f);
    return () => this.events[name].delete(f);
  }
  #say(name) {
    for (const f of this.events[name]) f(this);
  }
  #load() {
    this.fogs = new Fogs(this.gl);
    this.things = new Things(this.gl);
    this.scene.load(this.gl);
  }

  // --- outside a headset ---
  #wake() {
    if (this.session || this.asked || this.still || !this.seen || document.hidden) return;
    this.last = null;
    const next = (t) => {
      this.asked = 0;
      if (this.session || !this.seen || document.hidden) return;
      this.#flat(t);
      this.asked = requestAnimationFrame(next);
    };
    this.asked = requestAnimationFrame(next);
  }
  /** The eye of someone sitting before the canvas. */
  camera() {
    const { canvas, scene: { size } } = this;
    const aspect = canvas.width / canvas.height || 1;
    const tan = Math.tan(FOV / 2);
    const far = Math.max(size[1] / tan, size[0] / (tan * aspect)) + 0.12;
    return { projection: perspective(FOV, aspect), view: place([0, 0, -far]), viewport: [0, 0, canvas.width, canvas.height] };
  }
  #flat(t) {
    const { canvas } = this;
    const dense = Math.min(devicePixelRatio || 1, 2);
    const [w, h] = [canvas.clientWidth, canvas.clientHeight].map((v) => Math.round(v * dense));
    if (!w || !h) return;
    if (canvas.width !== w || canvas.height !== h) Object.assign(canvas, { width: w, height: h });
    const dt = this.last ? (t - this.last) / 1000 : 0;
    this.last = t;
    this.pace.tick(dt);
    if (this.free && this.playing && !this.still && !this.scene.steady) this.scene.spin(0.1 * Math.min(dt, 0.05), 0);
    this.draw([this.camera()], null, { dt, share: this.sharp ?? this.pace.share });
  }
  /** What shows on the page now, at full sharpness, as a PNG file. Not while someone is in the headset. */
  async picture() {
    if (this.session) throw new Error("The picture is in the headset now. Leave VR first.");
    this.draw([this.camera()], null, { share: 1 });
    // Asked for in the same go as it is drawn, because the browser clears it afterwards.
    return new Promise((done, fail) => this.canvas.toBlob((blob) => (blob ? done(blob) : fail(new Error("This browser could not make a picture of it."))), "image/png"));
  }

  // --- what there is to take hold of, and to draw ---
  #board(vr) {
    if (!vr) return null;
    const { figure, story, hint } = this.scene.tell({ vr });
    return board({ at: this.scene.board ?? [0, -0.52, 0.32], figure, story, hint, hot: this.hot, buttons: this.buttons(true) });
  }
  buttons(vr = false) {
    return [
      ...this.scene.buttons({ vr }),
      { label: this.playing ? "Pause" : "Play", act: () => this.play(!this.playing) },
      ...(vr ? [{ label: "Bring it here", act: () => (this.stage = null) }, { label: "Leave VR", act: () => this.session?.end() }] : []),
    ];
  }
  play(on) {
    this.playing = on;
    this.#say("change");
  }
  /** The buttons of the board, as things that a hand can find. */
  pressable() {
    return this.#board(Boolean(this.session))?.things ?? [];
  }
  #grips() {
    return [...this.scene.grips(), ...this.pressable()];
  }
  /** Lets `dt` pass and draws the scene for each of `eyes`, which are in the scene's own metres, into `frame`. */
  draw(eyes, frame, { dt = 0, share = 0.75, floor = null, rays = [] } = {}) {
    const { gl, scene } = this;
    const vr = Boolean(this.session);
    eyes = eyes.map(eyeOf);
    const head = eyes.reduce((s, e) => s.map((v, i) => v + e.eye[i] / eyes.length), [0, 0, 0]);
    scene.step(Math.min(dt, 0.05) * (this.playing ? this.speed : 0), { head, vr, dt: Math.min(dt, 0.05) });
    scene.bake();
    const shown = scene.things({ head, hot: this.hot });
    this.cloudy = shown.fogs.length > 0;
    const words = this.#board(vr);
    const boards = [...shown.boards, ...(words ? [words.picture] : [])];
    const middle = shown.middle ?? [0, 0, 0];
    const far = length(sub(middle, head));
    // Behind the cloud first, then the cloud, then what stands before it. Ends of lines are close enough to go by their middles.
    const deep = (p) => length(sub(p, head));
    const behind = (p) => deep(p) > far;
    const lines = [...shown.lines, ...rays].map((l) => ({ ...l, turn: l.inside ? 1 : behind(times([l.a[0] + l.b[0], l.a[1] + l.b[1], l.a[2] + l.b[2]], 0.5)) ? 0 : 2 }));
    lines.sort((a, b) => a.turn - b.turn);
    const [split, before] = [0, 1].map((turn) => lines.filter((l) => l.turn <= turn).length);
    const placed = boards.map((b) => ({ ...b, far: deep([b.board[12], b.board[13], b.board[14]]) })).sort((a, b) => b.far - a.far);
    this.things.ready(lines, boards);
    eyes.forEach((eye, i) => this.fogs.look(eye, i, shown.fogs, share));
    gl.bindFramebuffer(gl.FRAMEBUFFER, frame);
    gl.clearColor(0, 0, 0, 1);
    gl.depthMask(true);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    eyes.forEach((eye, i) => {
      gl.viewport(...eye.viewport);
      const pixel = 2 / (eye.viewport[3] * length([eye.matrix[1], eye.matrix[5], eye.matrix[9]]));
      if (floor !== null) this.things.floor(eye, [head[0], floor, head[2]]);
      this.things.line(eye, 0, split, pixel);
      for (const b of shown.balls) if (!b.inside && behind(b.at)) this.things.ball(eye, b);
      for (const b of placed) if (b.far > far) this.things.board(eye, b);
      this.fogs.lay(eye, i, middle);
      this.things.line(eye, split, before, pixel, { inside: true });
      this.things.line(eye, before, lines.length, pixel);
      for (const b of shown.balls) if (b.inside || !behind(b.at)) this.things.ball(eye, b);
      for (const b of placed) if (b.far <= far) this.things.board(eye, b);
    });
    this.#say("change");
  }

  // --- in a headset ---
  static async offered() {
    try {
      return Boolean(await navigator.xr?.isSessionSupported("immersive-vr"));
    } catch {
      return false; // a page inside another that does not pass this on
    }
  }
  /** Has to follow a press, or the browser refuses. */
  async enter() {
    if (this.session) return;
    const { gl } = this;
    const session = await navigator.xr.requestSession("immersive-vr", { optionalFeatures: ["local-floor"] });
    let floor = true;
    let space;
    try {
      await gl.makeXRCompatible?.();
      space = await session.requestReferenceSpace("local-floor").catch(() => ((floor = false), session.requestReferenceSpace("local")));
      session.updateRenderState({ baseLayer: new XRWebGLLayer(session, gl, { alpha: false, antialias: true }), depthNear: 0.05, depthFar: 60 });
    } catch (e) {
      session.end().catch(() => {});
      throw e;
    }
    if (this.asked) cancelAnimationFrame(this.asked);
    this.asked = 0;
    this.hands.drop();
    Object.assign(this, { session, stage: null, hot: new Set(), free: false, space, floor });
    this.pace = new Pace({ rate: session.frameRate || 90 });
    const from = (e) => this.#hand(e.inputSource, e.frame);
    session.addEventListener("selectstart", (e) => {
      const hand = this.stage && from(e);
      if (hand) this.hands.down(e.inputSource, hand, e.timeStamp / 1000);
    });
    session.addEventListener("selectend", (e) => {
      const hand = this.stage && from(e);
      if (hand) this.hands.move(e.inputSource, hand);
      this.hands.up(e.inputSource, e.timeStamp / 1000);
    });
    session.addEventListener("inputsourceschange", (e) => {
      for (const source of e.removed) this.hands.up(source, 0, { lost: true });
    });
    space.addEventListener?.("reset", () => (this.stage = null)); // the viewer has asked for the view to be centred again
    session.addEventListener("end", () => this.#left(session));
    this.last = null;
    session.requestAnimationFrame((t, f) => this.#frame(t, f));
    this.#say("session");
  }
  #left(session) {
    if (this.session !== session) return;
    this.hands.drop();
    this.visit = { rate: this.pace.average, share: this.cloudy ? this.pace.share : null, seconds: this.pace.seconds };
    this.session = null;
    this.hot = new Set();
    this.pace = new Pace({ rate: 60, most: 0.8 });
    this.gl.bindFramebuffer(this.gl.FRAMEBUFFER, null);
    this.#say("session");
    this.#wake();
  }
  /** Before the viewer at the height of the eyes, upright, wherever they look when it starts. */
  #put(pose) {
    const { position: p } = pose.transform;
    const ahead = direction(pose.transform.matrix, [0, 0, -1]);
    const level = Math.hypot(ahead[0], ahead[2]) > 0.2 ? unit([ahead[0], 0, ahead[2]]) : [0, 0, -1];
    const at = [p.x + FAR * level[0], p.y + (this.scene.lift ?? 0), p.z + FAR * level[2]];
    this.stage = place(at, facing([-level[0], 0, -level[2]]));
    this.off = inverse(this.stage);
    this.ground = this.floor ? -at[1] : p.y - 1.5 - at[1];
  }
  #hand(source, frame) {
    const pose = frame.getPose(source.targetRaySpace, this.space);
    if (!pose) return null;
    const m = product(this.off, pose.transform.matrix);
    const exact = source.targetRayMode !== "transient-pointer";
    const grip = !exact && source.gripSpace && frame.getPose(source.gripSpace, this.space);
    // Fingers that pinch move little beside what they move, which is further off.
    return { ray: { from: point(m, [0, 0, 0]), to: unit(direction(m, [0, 0, -1])) }, exact, grip: grip ? times(point(this.off, placeOf(grip)), 1.4) : null };
  }
  #frame(t, frame) {
    const { session } = this;
    if (!session || frame.session !== session) return;
    session.requestAnimationFrame((time, f) => this.#frame(time, f));
    const pose = frame.getViewerPose(this.space);
    const dt = this.last ? (t - this.last) / 1000 : 0;
    this.last = t;
    if (!pose) return;
    if (session.visibilityState === "visible") this.pace.tick(dt);
    if (!this.stage) {
      this.hands.drop();
      this.#put(pose);
    }
    const rays = [];
    this.hot = new Set();
    for (const source of session.inputSources) {
      const hand = this.#hand(source, frame);
      if (!hand) continue;
      this.hands.move(source, hand);
      if (source.targetRayMode !== "tracked-pointer") continue;
      // Only a controller shows where it points. A pinch that has not happened yet tells no one where the eyes are.
      const on = under(this.#grips(), hand.ray, 0.02);
      if (on) this.hot.add(on.id);
      const { from, to } = hand.ray;
      rays.push({ a: from, b: from.map((v, i) => v + 1.1 * to[i]), width: 0.002, tint: [...LINE_OF_SIGHT, 0.5] });
    }
    const layer = session.renderState.baseLayer;
    const eyes = pose.views.map((view) => {
      const { x, y, width, height } = layer.getViewport(view);
      return { projection: view.projectionMatrix, view: product(view.transform.inverse.matrix, this.stage), viewport: [x, y, width, height] };
    }).filter((e) => e.viewport[2] && e.viewport[3]);
    if (eyes.length) this.draw(eyes, layer.framebuffer, { dt, share: this.pace.share, floor: this.ground, rays });
  }

  // --- a mouse, a finger and keys ---
  #mouse() {
    const { canvas, scene } = this;
    const ray = (e) => {
      const { left, top, width, height } = canvas.getBoundingClientRect();
      const { projection: p, view } = this.camera();
      const to = unit([((2 * (e.clientX - left)) / width - 1) / p[0], (1 - (2 * (e.clientY - top)) / height) / p[5], -1]);
      return { ray: { from: [-view[12], -view[13], -view[14]], to }, exact: true };
    };
    const spins = new Map();
    canvas.style.touchAction = "none";
    canvas.addEventListener("pointerdown", (e) => {
      if (e.button) return;
      this.free = false;
      canvas.setPointerCapture(e.pointerId);
      if (!this.hands.down(e.pointerId, ray(e), e.timeStamp / 1000)) spins.set(e.pointerId, [e.clientX, e.clientY]);
    });
    canvas.addEventListener("pointermove", (e) => {
      const was = spins.get(e.pointerId);
      if (was) {
        const now = [e.clientX, e.clientY];
        spins.set(e.pointerId, now);
        if (spins.size === 1) scene.spin((now[0] - was[0]) * 0.008, (now[1] - was[1]) * 0.008);
        return;
      }
      const hand = ray(e);
      this.hands.move(e.pointerId, hand);
      if (e.pointerType === "mouse" && !e.buttons) {
        const on = under(this.#grips(), hand.ray, 0.02);
        this.hot = new Set(on ? [on.id] : []);
        canvas.style.cursor = on ? "grab" : "";
      }
    });
    const up = (lost) => (e) => {
      spins.delete(e.pointerId);
      this.hands.up(e.pointerId, e.timeStamp / 1000, { lost });
    };
    canvas.addEventListener("pointerup", up(false));
    canvas.addEventListener("pointercancel", up(true));
    canvas.addEventListener("wheel", (e) => {
      if (!e.ctrlKey && !e.metaKey && document.activeElement !== canvas) return; // the page scrolls, unless the picture is in use
      e.preventDefault();
      scene.zoom(Math.exp(-0.002 * e.deltaY));
    }, { passive: false });
    canvas.addEventListener("keydown", (e) => {
      const by = { ArrowLeft: [-0.12, 0], ArrowRight: [0.12, 0], ArrowUp: [0, -0.12], ArrowDown: [0, 0.12] }[e.key];
      if (by) scene.spin(...by);
      else if (e.key === "+" || e.key === "=") scene.zoom(1.1);
      else if (e.key === "-") scene.zoom(1 / 1.1);
      else if (e.key === " ") this.play(!this.playing);
      else return;
      this.free = false;
      e.preventDefault();
    });
  }
}
