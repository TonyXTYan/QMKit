// The one place where the whole film plays: a floor, a sheet that a field lifts, points of light, glass, columns, and lines on a canvas in front. It knows no physics.

import { GLSL_COLOUR } from "../../../demos/kit/colour.js";
import { buffer, camera, program, project } from "../../../demos/kit/surface.js";

const MESH = [560, 320];
const FLOOR = `
vec3 ground(vec2 world) {
  vec2 g = abs(fract(world / 4.0 + 0.5) - 0.5) * 4.0 / max(fwidth(world), 1e-6);
  float line = 1.0 - min(min(g.x, g.y) / 1.2, 1.0);
  return vec3(0.030 * line * floorShade);
}`;

// A texel holds a height, a complex number whose phase is the colour, and how much light there is.
const SHEET_V = `#version 300 es
precision highp float;
precision highp sampler2D;
uniform sampler2D field;
uniform mat4 view;
uniform vec4 extent;
uniform float relief;
uniform float real_;   // 1: the height is a number of its own. 0: it is |ψ|
in vec2 corner;
out vec3 world;
out vec3 normal;
out vec4 value;
vec4 weights(float t) {
  return vec4(((-0.5 * t + 1.0) * t - 0.5) * t, (1.5 * t - 2.5) * t * t + 1.0, ((-1.5 * t + 2.0) * t + 0.5) * t, (0.5 * t - 0.5) * t * t);
}
vec4 smoothed(vec2 cell) {
  vec2 f = floor(cell);
  vec4 wx = weights(cell.x - f.x), wy = weights(cell.y - f.y);
  ivec2 p = ivec2(f) - 1, last = textureSize(field, 0) - 1;
  vec4 sum = vec4(0.0);
  for (int j = 0; j < 4; j++) for (int i = 0; i < 4; i++) sum += wx[i] * wy[j] * texelFetch(field, clamp(p + ivec2(i, j), ivec2(0), last), 0);
  return sum;
}
float tall(vec4 v) { return relief * mix(length(v.yz), v.x, real_); }
void main() {
  // The texture's rows are x and its columns y.
  vec2 cells = vec2(textureSize(field, 0)) - 1.0;
  vec2 at = corner.yx * cells;
  value = smoothed(at);
  vec2 step_ = extent.zw / cells.yx;
  float dx = tall(smoothed(at + vec2(0.0, 0.6))) - tall(smoothed(at - vec2(0.0, 0.6)));
  float dy = tall(smoothed(at + vec2(0.6, 0.0))) - tall(smoothed(at - vec2(0.6, 0.0)));
  normal = vec3(-dx / (1.2 * step_.x), -dy / (1.2 * step_.y), 1.0);
  world = vec3(extent.xy + corner * extent.zw, tall(value));
  gl_Position = view * vec4(world, 1.0);
}`;
const SHEET_F = `#version 300 es
precision highp float;
${GLSL_COLOUR}
uniform vec3 eye;
uniform float gain;
uniform float grey;    // how large ψ has to be to have half its colour
uniform float light;
uniform float relief;
uniform float real_;
uniform float net;     // how much of a net lies on it
uniform float floorShade;
in vec3 world;
in vec3 normal;
in vec4 value;
out vec4 colour;
${FLOOR}
void main() {
  vec3 n = normalize(normal);
  vec3 look = normalize(eye - world);
  vec3 sun = normalize(vec3(-0.35, 0.55, 0.9));
  float size = length(value.yz);
  float bright = mix(size, value.w, real_);
  float on = min(relief, 1.0);
  float lit = mix(1.0, 0.32 + 0.88 * max(dot(n, sun), 0.0), on);
  float shine = on * pow(max(dot(n, normalize(sun + look)), 0.0), 60.0);
  float glow = 1.0 - exp(-gain * bright);
  vec3 tone = mix(vec3(0.36, 0.38, 0.44), phaseColour(value.yz), grey > 0.0 ? size / (size + grey) : 1.0);
  float edge = pow(1.0 - max(dot(n, look), 0.0), 3.0) * on * 0.25;
  vec3 wave = tone * (lit + edge) + 0.4 * shine;
  if (net > 0.0) {
    vec2 g = abs(fract(world.xy + 0.5) - 0.5) / max(fwidth(world.xy), 1e-6);
    wave += net * (0.10 + 0.5 * tone) * lit * (1.0 - min(min(g.x, g.y) / 1.1, 1.0)) * 0.55;
  }
  colour = vec4(encode(light * mix(ground(world.xy), wave, glow)), 1.0);
}`;
const GROUND_V = `#version 300 es
uniform mat4 view;
in vec2 corner;
out vec2 world;
void main() { world = (corner - 0.5) * 600.0; gl_Position = view * vec4(world, -0.02, 1.0); }`;
const GROUND_F = `#version 300 es
precision highp float;
${GLSL_COLOUR}
uniform float floorShade;
uniform vec3 eye;
in vec2 world;
out vec4 colour;
${FLOOR}
void main() { colour = vec4(encode(ground(world) * exp(-0.012 * max(length(world - eye.xy) - eye.z, 0.0))), 1.0); }`;
const POINT_V = `#version 300 es
uniform mat4 view;
uniform float scale;
in vec4 place;   // x, y, z, size
in vec4 look;    // colour, light added by its share
out vec4 tint;
void main() { gl_Position = view * vec4(place.xyz, 1.0); tint = look; gl_PointSize = max(place.w * scale, 1.0); }`;
const POINT_F = `#version 300 es
precision highp float;
in vec4 tint;
out vec4 colour;
void main() {
  float r = length(gl_PointCoord - 0.5) * 2.0;
  float a = tint.a * (1.0 - smoothstep(0.45, 1.0, r));
  colour = vec4(tint.rgb * a, a);
}`;
const BOX_V = `#version 300 es
uniform mat4 view;
in vec3 corner;  // of the unit box
in vec3 face;
in vec4 place;   // x, y, half its width, half its depth
in vec4 body;    // height, re, im, light
out vec3 normal;
out vec3 world;
out vec4 tint;
void main() {
  world = vec3(place.xy + corner.xy * place.zw, corner.z * body.x);
  normal = face;
  tint = body;
  gl_Position = view * vec4(world, 1.0);
}`;
const BOX_F = `#version 300 es
precision highp float;
${GLSL_COLOUR}
uniform vec3 eye;
uniform float glass;
in vec3 normal;
in vec3 world;
in vec4 tint;
out vec4 colour;
void main() {
  if (glass > 0.0) { colour = vec4(vec3(0.72, 0.76, 0.86) * glass * tint.a, glass * tint.a); return; }
  vec3 sun = normalize(vec3(-0.35, -0.75, 0.9));
  float lit = 0.30 + 0.85 * max(dot(normal, sun), 0.0) + 0.12 * smoothstep(0.0, 1.0, world.z / max(tint.x, 0.01));
  float share = min(length(tint.yz), 1.0); // the part that has a phase has its colour, and the rest is grey
  vec3 hue = share > 0.001 ? phaseColour(tint.yz / share) : vec3(0.0);
  colour = vec4(encode(mix(vec3(0.28), hue, share * share) * lit * tint.a), 1.0);
}`;

// A cloud in a box: a texel holds ψ. Light goes through it as through fog that is thick where |ψ|² is, and falls on it from one side.
const CLOUD_V = `#version 300 es
uniform mat4 view;
uniform vec3 low;
uniform vec3 high;
in vec3 corner;  // of the unit box
out vec3 world;
void main() {
  world = mix(low, high, vec3(corner.xy * 0.5 + 0.5, corner.z));
  gl_Position = view * vec4(world, 1.0);
}`;
const CLOUD_F = `#version 300 es
precision highp float;
precision highp sampler3D;
${GLSL_COLOUR}
uniform sampler3D cloud;
uniform vec3 low;
uniform vec3 high;
uniform vec3 eye;
uniform vec3 cell;     // one step of the texture, as a share of it
uniform float light;
in vec3 world;
out vec4 colour;
vec2 wave(vec3 p) { return texture(cloud, vec3(p.x, p.z, 1.0 - p.y)).rg; } // up in the world is the cat's y, and it looks at us along −y
float thick(vec3 p) { vec2 z = wave(p); return dot(z, z); }
void main() {
  vec3 size = high - low;
  vec3 ray = normalize(world - eye);
  // From where it enters the box to this side of it, which is the far one
  vec3 a = (low - eye) / ray, b = (high - eye) / ray;
  vec3 first = min(a, b);
  float from = max(max(first.x, first.y), max(first.z, 0.0)), to = length(world - eye);
  const float STEP = 0.11;
  vec3 sun = normalize(vec3(-0.45, -0.75, 0.62));
  vec3 sum = vec3(0.0);
  float left = 1.0;
  int steps = int((to - from) / STEP);
  for (int i = 0; i < steps && left > 0.02; i++) {
    vec3 p = (eye + (from + (float(i) + 0.5) * STEP) * ray - low) / size;
    vec2 z = wave(p);
    float d = dot(z, z);
    float fog = 1.0 - exp(-STEP * (0.05 * d + 9.0 * max(d - 0.16, 0.0)));
    if (fog < 0.002) continue;
    vec3 e = 1.2 * cell;
    vec3 slope = vec3(thick(p + vec3(e.x, 0.0, 0.0)) - thick(p - vec3(e.x, 0.0, 0.0)), thick(p + vec3(0.0, e.y, 0.0)) - thick(p - vec3(0.0, e.y, 0.0)), thick(p + vec3(0.0, 0.0, e.z)) - thick(p - vec3(0.0, 0.0, e.z)));
    vec3 n = -slope / max(length(slope), 1e-4);
    float lit = 0.30 + 0.85 * max(dot(n, sun), 0.0) + 0.25 * pow(max(dot(n, normalize(sun - ray)), 0.0), 30.0);
    sum += left * fog * phaseColour(z) * lit;
    left *= 1.0 - fog;
  }
  colour = vec4(encode(sum) * light, (1.0 - left) * light);
}`;

/** Links a program with its inputs at fixed places. */
function made(gl, vertex, fragment, ...inputs) {
  const it = program(gl, vertex, fragment, inputs[0]);
  if (inputs.length > 1) {
    inputs.forEach((name, i) => gl.bindAttribLocation(it.p, i, name));
    gl.linkProgram(it.p);
  }
  return it;
}
const CUBE = (() => {
  const out = [];
  const side = (normal, a, b, c, d) => [a, b, c, a, c, d].forEach((p) => out.push(...p, ...normal));
  side([0, 0, 1], [-1, -1, 1], [1, -1, 1], [1, 1, 1], [-1, 1, 1]);
  side([0, 0, -1], [-1, 1, 0], [1, 1, 0], [1, -1, 0], [-1, -1, 0]);
  side([0, -1, 0], [-1, -1, 0], [1, -1, 0], [1, -1, 1], [-1, -1, 1]);
  side([0, 1, 0], [1, 1, 0], [-1, 1, 0], [-1, 1, 1], [1, 1, 1]);
  side([-1, 0, 0], [-1, 1, 0], [-1, -1, 0], [-1, -1, 1], [-1, 1, 1]);
  side([1, 0, 0], [1, -1, 0], [1, 1, 0], [1, 1, 1], [1, -1, 1]);
  return new Float32Array(out);
})();

export const WIDE = 160; // the canvas in front is as many units wide, as a TeXCast slide has millimetres

export class Stage {
  constructor(element) {
    const make = () => {
      const c = document.createElement("canvas");
      c.style.cssText = "position:absolute;inset:0;width:100%;height:100%;display:block";
      return element.appendChild(c);
    };
    element.style.position ||= "relative";
    this.element = element;
    this.back = make();
    this.front = make();
    const gl = (this.gl = this.back.getContext("webgl2", { antialias: true, alpha: false, preserveDrawingBuffer: true }));
    if (!gl) throw new Error("the film needs WebGL 2");
    this.c = this.front.getContext("2d");
    this.sheet = made(gl, SHEET_V, SHEET_F, "corner");
    this.ground = made(gl, GROUND_V, GROUND_F, "corner");
    this.points = made(gl, POINT_V, POINT_F, "place", "look");
    this.box = made(gl, BOX_V, BOX_F, "corner", "face", "place", "body");
    this.cloud = made(gl, CLOUD_V, CLOUD_F, "corner");
    this.fog = gl.createTexture();
    gl.bindTexture(gl.TEXTURE_3D, this.fog);
    for (const name of ["MIN_FILTER", "MAG_FILTER"]) gl.texParameteri(gl.TEXTURE_3D, gl[`TEXTURE_${name}`], gl.LINEAR);
    for (const name of ["WRAP_S", "WRAP_T", "WRAP_R"]) gl.texParameteri(gl.TEXTURE_3D, gl[`TEXTURE_${name}`], gl.CLAMP_TO_EDGE);
    const [mx, my] = MESH;
    const corners = new Float32Array(2 * (mx + 1) * (my + 1));
    for (let i = 0, q = 0; i <= mx; i++) for (let j = 0; j <= my; j++) [corners[q++], corners[q++]] = [i / mx, j / my];
    const index = new Uint32Array(6 * mx * my);
    for (let i = 0, q = 0; i < mx; i++) for (let j = 0; j < my; j++, q += 6) {
      const a = i * (my + 1) + j;
      const b = a + my + 1;
      index.set([a, b, a + 1, a + 1, b, b + 1], q);
    }
    this.corners = buffer(gl, corners);
    this.index = buffer(gl, index, gl.ELEMENT_ARRAY_BUFFER);
    this.count = index.length;
    this.quad = buffer(gl, new Float32Array([0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1]));
    this.cube = buffer(gl, CUBE);
    this.loose = gl.createBuffer();
    this.texture = gl.createTexture();
    gl.bindTexture(gl.TEXTURE_2D, this.texture);
    for (const name of ["MIN_FILTER", "MAG_FILTER"]) gl.texParameteri(gl.TEXTURE_2D, gl[`TEXTURE_${name}`], gl.NEAREST);
    for (const name of ["WRAP_S", "WRAP_T"]) gl.texParameteri(gl.TEXTURE_2D, gl[`TEXTURE_${name}`], gl.CLAMP_TO_EDGE);
  }
  /** Fits the canvases to the element, and says how many pixels they are wide. */
  size() {
    const { width, height } = this.element.getBoundingClientRect();
    const ratio = globalThis.devicePixelRatio || 1;
    const w = Math.min(Math.max(Math.round(width * ratio), 16), 3840);
    const h = Math.round((w * (height || (width * 9) / 16)) / (width || 1)) || 9;
    for (const c of [this.back, this.front]) if (c.width !== w || c.height !== h) Object.assign(c, { width: w, height: h });
    this.aspect = w / h;
    return w;
  }
  /** Where a point of the world is on the canvas in front. */
  at(x, y, z = 0) {
    const [a, b] = project(this.view.matrix, [x, y, z]);
    return [((a + 1) / 2) * WIDE, (((1 - b) / 2) * WIDE) / this.aspect];
  }
  #attribute(place, size, stride, offset, each = 0) {
    const { gl } = this;
    gl.enableVertexAttribArray(place);
    gl.vertexAttribPointer(place, size, gl.FLOAT, false, 4 * stride, 4 * offset);
    gl.vertexAttribDivisor(place, each);
  }
  /**
   * One picture. `look` is what camera() takes. `sheet` is { nx, ny, data, extent, relief, gain, real, grey, light } with four numbers a point, `points` a list of
   * [x, y, z, size, r, g, b, a], `boxes` of [x, y, half width, half depth, height, re, im, light], `glass` the same for walls that one sees through, and `cloud`
   * { n, data, low, high, light } with ψ on n[0] by n[1] by n[2] points of the box between two corners. New data has to be a new array.
   */
  draw({ look, floor = 1, sheet, cloud = null, points = [], boxes = [], glass = [], paint }) {
    const wide = this.size();
    const { gl, back, c } = this;
    this.view = camera({ ...look, aspect: this.aspect });
    gl.viewport(0, 0, back.width, back.height);
    gl.clearColor(0, 0, 0, 1);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.enable(gl.DEPTH_TEST);
    gl.disable(gl.BLEND);
    gl.depthMask(true);
    for (let i = 0; i < 4; i++) gl.disableVertexAttribArray(i);
    const start = ({ p, at }) => {
      gl.useProgram(p);
      gl.uniformMatrix4fv(at("view"), false, this.view.matrix);
      if (at("eye")) gl.uniform3fv(at("eye"), this.view.eye);
      if (at("floorShade")) gl.uniform1f(at("floorShade"), floor);
      return at;
    };
    if (floor > 0) {
      start(this.ground);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.quad);
      this.#attribute(0, 2, 2, 0);
      gl.drawArrays(gl.TRIANGLES, 0, 6);
    }
    if (sheet && sheet.light > 0.002) {
      const at = start(this.sheet);
      gl.bindTexture(gl.TEXTURE_2D, this.texture);
      gl.pixelStorei(gl.UNPACK_ALIGNMENT, 4);
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA32F, sheet.ny, sheet.nx, 0, gl.RGBA, gl.FLOAT, sheet.data);
      gl.uniform1i(at("field"), 0);
      gl.uniform4f(at("extent"), ...sheet.extent);
      for (const [name, v] of [["relief", sheet.relief], ["gain", sheet.gain], ["real_", sheet.real ? 1 : 0], ["grey", sheet.grey ?? 0], ["net", sheet.net ?? 0], ["light", sheet.light]]) gl.uniform1f(at(name), v);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.corners);
      this.#attribute(0, 2, 2, 0);
      gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, this.index);
      gl.drawElements(gl.TRIANGLES, this.count, gl.UNSIGNED_INT, 0);
    }
    const crates = (list, clear) => {
      if (!list.length) return;
      const at = start(this.box);
      gl.uniform1f(at("glass"), clear);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.cube);
      this.#attribute(0, 3, 6, 0);
      this.#attribute(1, 3, 6, 3);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.loose);
      gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(list.flat()), gl.DYNAMIC_DRAW);
      this.#attribute(2, 4, 8, 0, 1);
      this.#attribute(3, 4, 8, 4, 1);
      gl.drawArraysInstanced(gl.TRIANGLES, 0, CUBE.length / 6, list.length);
      for (const i of [2, 3]) gl.vertexAttribDivisor(i, 0);
    };
    crates(boxes, 0);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    gl.depthMask(false);
    crates(glass, 0.16);
    if (cloud && cloud.light > 0.002) {
      const at = start(this.cloud);
      gl.bindTexture(gl.TEXTURE_3D, this.fog);
      if (this.inFog !== cloud.data) {
        gl.pixelStorei(gl.UNPACK_ALIGNMENT, 4);
        gl.texImage3D(gl.TEXTURE_3D, 0, gl.RG16F, ...cloud.n, 0, gl.RG, gl.FLOAT, cloud.data);
        this.inFog = cloud.data;
      }
      gl.uniform1i(at("cloud"), 0);
      gl.uniform3f(at("low"), ...cloud.low);
      gl.uniform3f(at("high"), ...cloud.high);
      gl.uniform3f(at("cell"), 1 / cloud.n[0], 1 / cloud.n[2], 1 / cloud.n[1]);
      gl.uniform1f(at("light"), cloud.light);
      gl.disable(gl.DEPTH_TEST);
      gl.enable(gl.CULL_FACE); // only the far sides, so that each ray is followed once
      gl.cullFace(gl.FRONT);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.cube);
      this.#attribute(0, 3, 6, 0);
      gl.drawArrays(gl.TRIANGLES, 0, CUBE.length / 6);
      gl.disable(gl.CULL_FACE);
      gl.enable(gl.DEPTH_TEST);
    }
    if (points.length) {
      const at = start(this.points);
      gl.uniform1f(at("scale"), wide / WIDE);
      gl.disable(gl.DEPTH_TEST);
      gl.bindBuffer(gl.ARRAY_BUFFER, this.loose);
      gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(points.flat()), gl.DYNAMIC_DRAW);
      this.#attribute(0, 4, 8, 0);
      this.#attribute(1, 4, 8, 4);
      gl.drawArrays(gl.POINTS, 0, points.length);
    }
    gl.depthMask(true);
    c.setTransform(1, 0, 0, 1, 0, 0);
    c.clearRect(0, 0, wide, this.front.height);
    c.setTransform(wide / WIDE, 0, 0, wide / WIDE, 0, 0);
    c.lineCap = c.lineJoin = "round";
    paint?.(c, this);
  }
  destroy() {
    this.gl.getExtension("WEBGL_lose_context")?.loseContext();
    for (const c of [this.back, this.front]) c.remove();
  }
}
