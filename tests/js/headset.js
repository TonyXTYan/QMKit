// A pretend Apple Vision Pro for tests: enough of WebXR to enter a scene, look at it with two eyes, and pinch. Both eyes land side by side
// on the page's own canvas. It copies what WebKit describes (webkit.org/blog/15162): there is no input until fingers meet; then one
// appears whose ray starts between the eyes and points where they look, and moves with the hand from there on; and it is gone when they part.
//
//     const headset = install(window);              before the page looks for navigator.xr
//     headset.head = [0, 1.6, 0];                   and headset.yaw, headset.pitch in radians
//     const hand = headset.pinch([0, 1.6, -1.4]);   fingers meet while the eyes are on that place
//     hand.move([0.1, 0, 0]); hand.open();
//     headset.step(1 / 90);                         one picture. Nothing happens between two

import { cross, direction, inverse, place, point, product, sub, turnAbout, after, unit } from "../../xr/kit/math.js";

const EYES = 0.063;
const [LEFT, RIGHT, DOWN, UP] = [1.0, 1.0, 1.05, 0.95]; // tangents of the angles at the edges, the outer and the inner side alike

const transform = (matrix) => ({
  matrix, position: { x: matrix[12], y: matrix[13], z: matrix[14], w: 1 }, orientation: {}, get inverse() { return transform(inverse(matrix)); },
});
function frustum([left, right, down, up], near, far) {
  return new Float32Array([2 / (left + right), 0, 0, 0, 0, 2 / (down + up), 0, 0, (right - left) / (left + right), (up - down) / (down + up), (far + near) / (near - far), -1,
    0, 0, (2 * far * near) / (near - far), 0]);
}

export function install(global, { width = 900, height = 900, floor = true, rate = 90 } = {}) {
  const headset = { head: [0, 1.6, 0], yaw: 0, pitch: 0, time: 0, session: null, width, height, asked: [] };
  const upright = () => after(turnAbout([0, 1, 0], headset.yaw), turnAbout([1, 0, 0], headset.pitch));
  const headAt = () => place(headset.head, upright());

  class Space extends EventTarget {
    constructor(matrix) {
      super();
      this.matrix = matrix;
    }
  }
  class Session extends EventTarget {
    visibilityState = "visible";
    renderState = {};
    inputSources = [];
    frameRate = rate;
    updateRenderState(some) {
      this.renderState = { depthNear: 0.1, depthFar: 1000, ...this.renderState, ...some };
    }
    async requestReferenceSpace(kind) {
      if (kind === "local-floor" && !floor) throw Object.assign(new Error("no floor"), { name: "NotSupportedError" });
      return new Space(() => (kind === "local" ? place([0, 1.6, 0]) : place([0, 0, 0])));
    }
    requestAnimationFrame(f) {
      headset.asked.push(f);
      return headset.asked.length;
    }
    async end() {
      headset.session = null;
      headset.asked = [];
      this.dispatchEvent(new Event("end"));
    }
  }
  const frame = (session) => ({
    session,
    getPose: (space, base) => (space.gone ? null : { transform: transform(product(inverse(base.matrix()), space.matrix())) }),
    getViewerPose(base) {
      const { depthNear, depthFar } = session.renderState;
      const views = [["left", -1], ["right", 1]].map(([eye, side]) => {
        const m = product(inverse(base.matrix()), product(headAt(), place([(side * EYES) / 2, 0, 0])));
        return { eye, projectionMatrix: frustum([LEFT, RIGHT, DOWN, UP], depthNear, depthFar), transform: transform(m) };
      });
      return { transform: transform(product(inverse(base.matrix()), headAt())), views };
    },
  });
  const tell = (name, source) => {
    if (!headset.session) return; // left, by what the event before set off
    const e = new Event(name);
    Object.assign(e, { inputSource: source, frame: frame(headset.session) });
    Object.defineProperty(e, "timeStamp", { value: headset.time });
    headset.session.dispatchEvent(e);
  };
  const changed = (added, removed) => headset.session.dispatchEvent(Object.assign(new Event("inputsourceschange"), { session: headset.session, added, removed }));

  Object.assign(headset, {
    /** `at` is a place in the room that the eyes are on. The hand rests in the lap, unless `hand` says where. */
    pinch(at, { hand = [0.15, headset.head[1] - 0.45, headset.head[2] - 0.35] } = {}) {
      const { session } = headset;
      const from = [...headset.head];
      let fingers = [...hand];
      // A ray that starts at the eyes and keeps to the hand: what it points at swings with the fingers seen from the head.
      const first = unit(sub(hand, from));
      const look = unit(sub(at, from));
      const ray = () => {
        const now = unit(sub(fingers, from));
        const axis = cross(first, now);
        const s = Math.hypot(...axis);
        const q = s > 1e-9 ? turnAbout(unit(axis), Math.asin(Math.min(s, 1))) : [0, 0, 0, 1];
        const to = direction(place([0, 0, 0], q), look);
        const yaw = Math.atan2(-to[0], -to[2]);
        return place(from, after(turnAbout([0, 1, 0], yaw), turnAbout([1, 0, 0], Math.asin(to[1]))));
      };
      const source = { handedness: "right", targetRayMode: "transient-pointer", profiles: ["generic-fixed-hand"], targetRaySpace: new Space(ray), gripSpace: new Space(() => place(fingers)) };
      session.inputSources = [...session.inputSources, source];
      changed([source], []);
      tell("selectstart", source);
      return {
        source,
        move(by) {
          fingers = fingers.map((v, i) => v + by[i]);
        },
        open() {
          tell("select", source);
          tell("selectend", source);
          if (!headset.session) return;
          source.targetRaySpace.gone = source.gripSpace.gone = true;
          session.inputSources = session.inputSources.filter((s) => s !== source);
          changed([], [source]);
        },
      };
    },
    step(dt = 1 / rate) {
      headset.time += 1000 * dt;
      const now = headset.asked;
      headset.asked = [];
      for (const f of now) f(headset.time, frame(headset.session));
    },
    /** Where a place in front of the viewer at the start is in the room: `metres` ahead, and so far right and up. */
    ahead: (metres, x = 0, y = 0) => point(headAt(), [x, y, -metres]),
  });

  const xr = new EventTarget();
  xr.isSessionSupported = async (mode) => mode === "immersive-vr";
  xr.requestSession = async (mode, more) => {
    if (mode !== "immersive-vr") throw Object.assign(new Error("only immersive-vr"), { name: "NotSupportedError" });
    headset.wanted = more;
    return (headset.session = new Session());
  };
  Object.defineProperty(global.navigator, "xr", { value: xr, configurable: true });
  global.XRWebGLLayer = class {
    framebuffer = null;
    constructor(session, gl) {
      this.gl = gl;
      Object.assign(gl.canvas, { width: 2 * headset.width, height: headset.height });
    }
  };
  global.XRWebGLLayer.prototype.getViewport = ({ eye }) => ({ x: eye === "left" ? 0 : headset.width, y: 0, width: headset.width, height: headset.height });
  return headset;
}
