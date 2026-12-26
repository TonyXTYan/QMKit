// The sheet of demos/quantum-field.js drawn by the graphics card, with WebGL 2, on a canvas of its own that the picture then takes over. It looks as the strokes of
// demos/parts/field-view.js make it, which go on wherever there is no such card, and in stills.

import { program } from "../kit/surface.js";

const PLACES = `#version 300 es
precision highp float;
precision highp sampler2D;
uniform sampler2D heights;
uniform int n;
uniform vec4 look;   // size of the sheet, how far a height of 1 goes up, points of the picture to an fm, and twice the room in depth
uniform vec4 turn;   // cosine and sine of the yaw, and of the pitch
uniform vec4 frame;  // the middle of the sheet in the picture, and the picture's size, in points
float heightAt(ivec2 p) { return texelFetch(heights, p, 0).r; }
vec4 put(ivec2 p) {
  vec2 at = (vec2(p) / float(n - 1) - 0.5) * look.x;
  float z = look.y * heightAt(p);
  float far = at.y * turn.x - at.x * turn.y;
  vec2 to = frame.xy + look.z * vec2(at.x * turn.x + at.y * turn.y, -(far * turn.w + z * turn.z));
  return vec4(2.0 * to.x / frame.z - 1.0, 1.0 - 2.0 * to.y / frame.w, (far * turn.z - z * turn.w) / look.w, 1.0);
}`;
const FACES = `${PLACES}
uniform vec2 light;  // how much a slope shows, and 1 on light paper
uniform float every;
flat out float lit;
out vec2 along;
const ivec2 CORNERS[6] = ivec2[6](ivec2(0, 0), ivec2(1, 0), ivec2(1, 1), ivec2(0, 0), ivec2(1, 1), ivec2(0, 1));
void main() {
  int cell = gl_VertexID / 6;
  ivec2 p = ivec2(cell % (n - 1), cell / (n - 1));
  ivec2 corner = p + CORNERS[gl_VertexID % 6];
  vec4 h = look.y * vec4(heightAt(p), heightAt(p + ivec2(1, 0)), heightAt(p + ivec2(0, 1)), heightAt(p + ivec2(1, 1)));
  float over = 2.0 * look.x / float(n - 1);
  float s = tanh(light.x * (0.8 * (h.y + h.w - h.x - h.z) - 0.6 * (h.z + h.w - h.x - h.y)) / over) + 0.35 * tanh(light.x * h.x);
  lit = clamp(light.y > 0.5 ? 0.16 - 0.2 * s : 0.17 + 0.3 * s, 0.02, 0.85);
  along = vec2(corner) / every;
  gl_Position = put(corner);
}`;
const FACE = `#version 300 es
precision highp float;
uniform vec3 paper;
uniform vec3 strong;
uniform float width; // of a line, in pixels
flat in float lit;
in vec2 along;
out vec4 colour;
void main() {
  vec2 off = abs(fract(along + 0.5) - 0.5) / fwidth(along);
  float line = clamp(0.5 * width + 0.5 - min(off.x, off.y), 0.0, 1.0);
  colour = vec4(mix(mix(paper, strong, lit), strong, 0.2 * line), 1.0);
}`;
const BALLS = `${PLACES}
uniform int by;
uniform vec2 ball;   // its width in pixels, and how far it comes forward
void main() {
  int side = (n - 1) / by + 1;
  gl_Position = put(by * ivec2(gl_VertexID % side, gl_VertexID / side));
  gl_Position.z -= ball.y;
  gl_PointSize = ball.x;
}`;
const BALL = `#version 300 es
precision highp float;
uniform vec3 strong;
out vec4 colour;
void main() { colour = vec4(strong * 0.6, 0.6); }`;

/** How many balls go by from one line of the lattice to the next, so that the lines are 7 points or more apart where that can be. */
export function between(n, apart) {
  let by = 1;
  while (by * apart < 7 && (n - 1) % (2 * by) === 0 && (n - 1) / (2 * by) >= 12) by *= 2;
  return by;
}

export class Glass {
  #gl;
  #made = null;
  #heights = null;
  /** `canvas` is one that nothing else draws on. Fails where there is no WebGL 2, or only one that the processor plays. */
  constructor(canvas) {
    this.canvas = canvas;
    const gl = (this.#gl = canvas.getContext("webgl2", { alpha: true, antialias: true, depth: true, powerPreference: "high-performance", failIfMajorPerformanceCaveat: true }));
    if (!gl) throw new Error("no WebGL 2 on a graphics card");
    canvas.addEventListener?.("webglcontextlost", (e) => {
      e.preventDefault();
      this.#made = null;
    });
    this.#make();
  }
  #make() {
    const gl = this.#gl;
    const texture = gl.createTexture();
    gl.bindTexture(gl.TEXTURE_2D, texture);
    for (const name of ["MIN_FILTER", "MAG_FILTER"]) gl.texParameteri(gl.TEXTURE_2D, gl[`TEXTURE_${name}`], gl.NEAREST);
    for (const name of ["WRAP_S", "WRAP_T"]) gl.texParameteri(gl.TEXTURE_2D, gl[`TEXTURE_${name}`], gl.CLAMP_TO_EDGE);
    this.#made = { texture, places: gl.createVertexArray(), faces: program(gl, FACES, FACE, "unused"), balls: program(gl, BALLS, BALL, "unused") };
    this.#heights = null;
  }
  /** Draws the sheet and says whether it could: not while the card has let go of this canvas. `eye` is of lookAt in field-view.js. */
  draw({ heights, n, size, raise, relief, eye, theme, w, h, ratio }) {
    const gl = this.#gl;
    if (gl.isContextLost()) return false;
    if (!this.#made) this.#make();
    const { canvas } = this;
    const [width, height] = [Math.round(w * ratio), Math.round(h * ratio)];
    if (canvas.width !== width || canvas.height !== height) Object.assign(canvas, { width, height });
    const { texture, places, faces, balls } = this.#made;
    gl.bindTexture(gl.TEXTURE_2D, texture);
    if (this.#heights !== heights) {
      gl.pixelStorei(gl.UNPACK_ALIGNMENT, 4);
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.R32F, n, n, 0, gl.RED, gl.FLOAT, heights);
      this.#heights = heights;
    }
    gl.viewport(0, 0, width, height);
    gl.clearColor(0, 0, 0, 0);
    gl.enable(gl.DEPTH_TEST);
    gl.depthFunc(gl.LEQUAL);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.bindVertexArray(places);
    const [paper, strong] = [0, 1].map((s) => [0, 1, 2].map((k) => theme.tone(k, s) / 255));
    const apart = (size / (n - 1)) * eye.scale;
    const by = between(n, apart);
    const share = ({ p, at }) => {
      gl.useProgram(p);
      gl.uniform1i(at("heights"), 0);
      gl.uniform1i(at("n"), n);
      gl.uniform4f(at("look"), size, raise, eye.scale, 2 * size);
      gl.uniform4f(at("turn"), ...eye.turn);
      gl.uniform4f(at("frame"), ...eye.middle, w, h);
      gl.uniform3f(at("strong"), ...strong);
      return at;
    };
    let at = share(faces);
    gl.uniform3f(at("paper"), ...paper);
    gl.uniform2f(at("light"), relief, theme.light ? 1 : 0);
    gl.uniform1f(at("every"), by);
    gl.uniform1f(at("width"), 0.8 * ratio);
    gl.disable(gl.BLEND);
    gl.drawArrays(gl.TRIANGLES, 0, 6 * (n - 1) ** 2);
    at = share(balls);
    gl.uniform1i(at("by"), by);
    gl.uniform2f(at("ball"), 2 * ratio * Math.min(Math.max(0.085 * by * apart, 0.7), 2.4), (0.3 * by) / (n - 1) / 2);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    gl.drawArrays(gl.POINTS, 0, ((n - 1) / by + 1) ** 2);
    return true;
  }
  destroy() {
    this.#made = null;
    this.#gl.getExtension("WEBGL_lose_context")?.loseContext(); // a page may only have a few of these
  }
}
