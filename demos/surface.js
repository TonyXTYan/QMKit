// Draws a complex field with WebGL2: as a lit surface with the obstacles standing in it, or as a flat map.
// Takes a context and sizes, and knows nothing about the page.

import { GLSL_COLOUR } from "./colour.js";

// ψ is a two-channel half-float texture: every WebGL2 device can read one, and none needs an extension to do it.
// Catmull-Rom through 16 texels keeps the phase smooth at a few points per wavelength.
const GLSL_FIELD = `#version 300 es
precision highp float;
precision highp sampler2D;
uniform sampler2D field;
vec2 texel(ivec2 p) {
  return texelFetch(field, clamp(p, ivec2(0), textureSize(field, 0) - 1), 0).rg;
}
vec4 weights(float t) {
  return vec4(((-0.5 * t + 1.0) * t - 0.5) * t, (1.5 * t - 2.5) * t * t + 1.0,
              ((-1.5 * t + 2.0) * t + 0.5) * t, (0.5 * t - 0.5) * t * t);
}
vec2 sampleField(vec2 cell) {
  vec2 f = floor(cell);
  vec4 wx = weights(cell.x - f.x), wy = weights(cell.y - f.y);
  ivec2 p = ivec2(f) - 1;
  vec2 sum = vec2(0.0);
  for (int j = 0; j < 4; j++)
    for (int i = 0; i < 4; i++) sum += wx[i] * wy[j] * texel(p + ivec2(i, j));
  return sum;
}`;

const SURFACE_VERTEX = `${GLSL_FIELD}
uniform mat4 view;
uniform vec4 extent;   // x min, y min, x size, y size
uniform vec2 cells;    // grid points along x and y
uniform float relief;
uniform float sign_;   // 1 where the field is real and its sign goes below the floor, 0 where height is |ψ|
in vec2 corner;
out vec2 at;
void main() {
  at = corner;
  // The texture's rows are x and its columns y.
  vec2 z = sampleField(vec2(corner.y * cells.y, corner.x * cells.x));
  float height = relief * mix(length(z), z.x, sign_);
  gl_Position = view * vec4(extent.xy + corner * extent.zw, height, 1.0);
}`;

const SURFACE_FRAGMENT = `${GLSL_FIELD}
${GLSL_COLOUR}
uniform vec4 extent;
uniform vec2 cells;
uniform vec3 eye;
uniform float relief;
uniform float gain;
uniform float cut;     // nothing is drawn past this x
uniform float sign_;
uniform float lines;   // floor lines are this far apart
in vec2 at;
out vec4 colour;
vec2 field_(vec2 p) { return sampleField(vec2(p.y * cells.y, p.x * cells.x)); }
float tall(vec2 z) { return mix(length(z), z.x, sign_); }
void main() {
  vec2 world = extent.xy + at * extent.zw;
  if (world.x > cut) discard;
  vec2 z = field_(at);
  float size = length(z);
  vec2 d = 1.0 / cells;
  vec2 slope = relief * vec2(tall(field_(at + vec2(d.x, 0.0))) - tall(field_(at - vec2(d.x, 0.0))),
                             tall(field_(at + vec2(0.0, d.y))) - tall(field_(at - vec2(0.0, d.y)))) / (2.0 * d * extent.zw);
  vec3 normal = normalize(vec3(-slope, 1.0));
  vec3 look = normalize(eye - vec3(world, relief * tall(z)));
  vec3 light = normalize(vec3(-0.35, 0.55, 0.9));
  float lit = mix(1.0, mix(0.35, 0.6, sign_) + mix(0.85, 0.7, sign_) * max(dot(normal, light), 0.0), min(relief, 1.0));
  float shine = min(relief, 1.0) * pow(max(dot(normal, normalize(light + look)), 0.0), 60.0);
  float glow = 1.0 - exp(-gain * size);
  // Floor lines one pixel wide at any distance.
  vec2 g = abs(fract(world / lines + 0.5) - 0.5) * lines / fwidth(world);
  float line = 0.022 * (1.0 - min(min(g.x, g.y), 1.0));
  colour = vec4(encode(phaseColour(z) * glow * lit + vec3(0.45 * shine * glow) + line * (1.0 - glow)), 1.0);
}`;

const FLAT_VERTEX = `#version 300 es
in vec2 corner;
out vec2 at;
void main() { at = corner; gl_Position = vec4(2.0 * corner - 1.0, 0.0, 1.0); }`;

const FLAT_FRAGMENT = `${GLSL_FIELD}
${GLSL_COLOUR}
uniform vec2 cells;    // columns (across the box) and rows (time)
uniform bool upright;  // time runs down the screen instead of across
uniform bool phase;
uniform float gain;
in vec2 at;
out vec4 colour;
void main() {
  vec2 p = upright ? vec2(at.x, 1.0 - at.y) : vec2(at.y, at.x);
  vec2 z = sampleField(p * cells - 0.5);
  float glow = 1.0 - exp(-gain * dot(z, z));
  colour = vec4(encode((phase ? phaseColour(z) : vec3(0.92, 0.94, 1.0)) * glow), 1.0);
}`;

const SOLID_VERTEX = `#version 300 es
uniform mat4 view;
uniform float size;
in vec3 position;
void main() { gl_Position = view * vec4(position, 1.0); gl_PointSize = size; }`;

const SOLID_FRAGMENT = `#version 300 es
precision highp float;
uniform vec4 tint;
uniform bool round_;
out vec4 colour;
void main() {
  float a = tint.a;
  if (round_) {
    float r = length(gl_PointCoord - 0.5) * 2.0;
    a *= 1.0 - smoothstep(0.55, 1.0, r);
  }
  colour = vec4(tint.rgb * a, a);
}`;

export function program(gl, vertex, fragment, attribute) {
  const p = gl.createProgram();
  for (const [type, source] of [[gl.VERTEX_SHADER, vertex], [gl.FRAGMENT_SHADER, fragment]]) {
    const s = gl.createShader(type);
    gl.shaderSource(s, source);
    gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS) && !gl.isContextLost()) throw new Error(gl.getShaderInfoLog(s));
    gl.attachShader(p, s);
  }
  gl.bindAttribLocation(p, 0, attribute);
  gl.linkProgram(p);
  if (!gl.getProgramParameter(p, gl.LINK_STATUS) && !gl.isContextLost()) throw new Error(gl.getProgramInfoLog(p));
  const at = {};
  return { p, at: (name) => (at[name] ??= gl.getUniformLocation(p, name)) };
}

function fieldTexture(gl) {
  const t = gl.createTexture();
  gl.bindTexture(gl.TEXTURE_2D, t);
  for (const [k, v] of [["MIN_FILTER", "NEAREST"], ["MAG_FILTER", "NEAREST"], ["WRAP_S", "CLAMP_TO_EDGE"], ["WRAP_T", "CLAMP_TO_EDGE"]]) {
    gl.texParameteri(gl.TEXTURE_2D, gl[`TEXTURE_${k}`], gl[v]);
  }
  return t;
}
function upload(gl, texture, width, height, data) {
  gl.bindTexture(gl.TEXTURE_2D, texture);
  gl.pixelStorei(gl.UNPACK_ALIGNMENT, 4);
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.RG16F, width, height, 0, gl.RG, gl.FLOAT, data);
}
export function buffer(gl, data, target = gl.ARRAY_BUFFER) {
  const b = gl.createBuffer();
  gl.bindBuffer(target, b);
  gl.bufferData(target, data, gl.STATIC_DRAW);
  return b;
}

// --- a little camera ------------------------------------------------------------------------------------------------------
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const unit = (a) => a.map((v) => v / Math.hypot(...a));

/** View-projection matrix looking at `target` from `yaw`, `pitch` and `distance`; z is up. */
export function camera({ target, yaw, pitch, distance, aspect, shift = [0, 0], fov = 0.6 }) {
  const back = [Math.sin(yaw) * Math.cos(pitch), -Math.cos(yaw) * Math.cos(pitch), Math.sin(pitch)];
  const eye = target.map((v, i) => v + distance * back[i]);
  const right = [Math.cos(yaw), Math.sin(yaw), 0];
  const up = cross(back, right);
  const f = 1 / Math.tan(fov / 2);
  const near = distance * 0.05;
  const far = distance * 6;
  const rows = [
    [...right, -dot(right, eye)].map((v) => (v * f) / aspect),
    [...up, -dot(up, eye)].map((v) => v * f),
    [...back, -dot(back, eye)].map((v) => (v * (near + far)) / (near - far)),
    [...back, -dot(back, eye)].map((v) => -v),
  ];
  rows[2][3] += (2 * near * far) / (near - far);
  for (let i = 0; i < 4; i++) {
    rows[0][i] += shift[0] * rows[3][i];
    rows[1][i] += shift[1] * rows[3][i];
  }
  const m = new Float32Array(16);
  for (let r = 0; r < 4; r++) for (let c = 0; c < 4; c++) m[4 * c + r] = rows[r][c];
  return { matrix: m, eye };
}
export function project(m, [x, y, z]) {
  const w = m[3] * x + m[7] * y + m[11] * z + m[15];
  return [(m[0] * x + m[4] * y + m[8] * z + m[12]) / w, (m[1] * x + m[5] * y + m[9] * z + m[13]) / w];
}
/** The camera that just fits `points` inside the frame, from the given direction. */
export function fit(points, { yaw, pitch, aspect, margin = 0.94 }) {
  const target = [0, 1, 2].map((i) => {
    const v = points.map((p) => p[i]);
    return (Math.min(...v) + Math.max(...v)) / 2;
  });
  let distance = 60;
  let shift = [0, 0];
  for (let pass = 0; pass < 24; pass++) {
    const { matrix } = camera({ target, yaw, pitch, distance, aspect });
    const q = points.map((p) => project(matrix, p));
    const range = [0, 1].map((i) => [Math.min(...q.map((p) => p[i])), Math.max(...q.map((p) => p[i]))]);
    const span = Math.max(...range.map(([a, b]) => (b - a) / 2)) / margin;
    shift = range.map(([a, b]) => -(a + b) / 2);
    distance *= 0.5 + 0.5 * span;
  }
  return camera({ target, yaw, pitch, distance, aspect, shift });
}

// --- the surface --------------------------------------------------------------------------------------------------------------
export class Surface {
  /**
   * `mesh` is the number of quads along x and y; `cut` hides the field past that x; floor lines are `lines` apart. A `signed`
   * field is real, and rises above the floor where it is positive and sinks below it where it is negative.
   */
  constructor(gl, { mesh = [320, 220], cut = 1e9, lines = 10, signed = false } = {}) {
    Object.assign(this, { gl, lines, signed });
    this.cut = cut;
    this.surface = program(gl, SURFACE_VERTEX, SURFACE_FRAGMENT, "corner");
    this.solid = program(gl, SOLID_VERTEX, SOLID_FRAGMENT, "position");
    this.texture = fieldTexture(gl);
    const [mx, my] = mesh;
    const corners = new Float32Array(2 * (mx + 1) * (my + 1));
    for (let i = 0, q = 0; i <= mx; i++) {
      for (let j = 0; j <= my; j++) {
        corners[q++] = i / mx;
        corners[q++] = j / my;
      }
    }
    const index = new Uint32Array(6 * mx * my);
    for (let i = 0, q = 0; i < mx; i++) {
      for (let j = 0; j < my; j++) {
        const a = i * (my + 1) + j;
        const b = a + my + 1;
        index.set([a, b, a + 1, a + 1, b, b + 1], q);
        q += 6;
      }
    }
    this.corners = buffer(gl, corners);
    this.index = buffer(gl, index, gl.ELEMENT_ARRAY_BUFFER);
    this.count = index.length;
    this.solids = [];
    this.dots = { buffer: gl.createBuffer(), count: 0, room: 0 };
  }
  setField(grid, data) {
    this.grid = grid;
    upload(this.gl, this.texture, grid.ny, grid.nx, data);
  }
  /** Prisms `{ outline: [[x, y], …], height, light = 0.1 }` with convex outlines: glass walls with bright edges. */
  setSolids(prisms) {
    const { gl } = this;
    for (const s of this.solids) for (const b of [s.faces, s.rims]) gl.deleteBuffer(b);
    this.solids = prisms.map(({ outline, height, light = 0.1 }) => {
      const faces = [];
      const rims = [];
      const n = outline.length;
      outline.forEach(([x0, y0], i) => {
        const [x1, y1] = outline[(i + 1) % n];
        faces.push(x0, y0, 0, x1, y1, 0, x1, y1, height, x0, y0, 0, x1, y1, height, x0, y0, height);
        faces.push(...outline[0], height, x0, y0, height, x1, y1, height);
        rims.push(x0, y0, height, x1, y1, height, x0, y0, 0, x1, y1, 0);
        if (n <= 8) rims.push(x0, y0, 0, x0, y0, height);
      });
      return {
        light, faces: buffer(gl, new Float32Array(faces)), faceCount: faces.length / 3,
        rims: buffer(gl, new Float32Array(rims)), rimCount: rims.length / 3,
      };
    });
  }
  /** The upright detector screen at x, from y0 to y1 and up to `height`. */
  setScreen(x, y0, y1, height) {
    const quad = [x, y0, 0, x, y1, 0, x, y1, height, x, y0, 0, x, y1, height, x, y0, height];
    const rim = [x, y0, 0, x, y1, 0, x, y1, 0, x, y1, height, x, y1, height, x, y0, height, x, y0, height, x, y0, 0];
    this.screen = { quad: buffer(this.gl, new Float32Array(quad)), rim: buffer(this.gl, new Float32Array(rim)) };
  }
  /** Points as x, y, z triples. Only those past the ones already sent are uploaded. */
  setDots(xyz, count) {
    const { gl, dots } = this;
    gl.bindBuffer(gl.ARRAY_BUFFER, dots.buffer);
    if (xyz.length !== dots.room || count < dots.count) {
      gl.bufferData(gl.ARRAY_BUFFER, xyz, gl.DYNAMIC_DRAW);
      dots.room = xyz.length;
    } else if (count > dots.count) {
      gl.bufferSubData(gl.ARRAY_BUFFER, 12 * dots.count, xyz.subarray(3 * dots.count, 3 * count));
    }
    dots.count = count;
  }
  #draw(buf, mode, count, tint, round = 0) {
    const { gl, solid } = this;
    gl.bindBuffer(gl.ARRAY_BUFFER, buf);
    gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 0, 0);
    gl.uniform4fv(solid.at("tint"), tint);
    gl.uniform1i(solid.at("round_"), round);
    gl.drawArrays(mode, 0, count);
  }
  draw({ width, height, view, relief, gain = 2.2, dotSize = 3 }) {
    const { gl, grid, surface, solid } = this;
    gl.viewport(0, 0, width, height);
    gl.clearColor(0, 0, 0, 1);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.enableVertexAttribArray(0);
    if (!grid) return;
    gl.enable(gl.DEPTH_TEST);
    gl.disable(gl.BLEND);

    gl.useProgram(surface.p);
    gl.activeTexture(gl.TEXTURE0);
    gl.bindTexture(gl.TEXTURE_2D, this.texture);
    gl.uniform1i(surface.at("field"), 0);
    gl.uniformMatrix4fv(surface.at("view"), false, view.matrix);
    gl.uniform4f(surface.at("extent"), grid.x[0], grid.y[0], grid.nx * grid.dx, grid.ny * grid.dy);
    gl.uniform2f(surface.at("cells"), grid.nx, grid.ny);
    gl.uniform3fv(surface.at("eye"), view.eye);
    gl.uniform1f(surface.at("relief"), relief);
    gl.uniform1f(surface.at("gain"), gain);
    gl.uniform1f(surface.at("cut"), this.cut);
    gl.uniform1f(surface.at("sign_"), this.signed ? 1 : 0);
    gl.uniform1f(surface.at("lines"), this.lines);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.corners);
    gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, this.index);
    gl.drawElements(gl.TRIANGLES, this.count, gl.UNSIGNED_INT, 0);

    // Glass and light on top: tested against the surface, but not hiding one another.
    gl.useProgram(solid.p);
    gl.uniformMatrix4fv(solid.at("view"), false, view.matrix);
    gl.uniform1f(solid.at("size"), dotSize);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    gl.depthMask(false);
    for (const s of this.solids) {
      this.#draw(s.faces, gl.TRIANGLES, s.faceCount, [0.72 + s.light / 4, 0.76 + s.light / 4, 0.86, s.light]);
      this.#draw(s.rims, gl.LINES, s.rimCount, [0.85, 0.88, 0.95, 0.55]);
    }
    if (this.screen) {
      this.#draw(this.screen.quad, gl.TRIANGLES, 6, [0.6, 0.64, 0.75, 0.07]);
      this.#draw(this.screen.rim, gl.LINES, 8, [0.85, 0.88, 0.95, 0.45]);
    }
    if (this.dots.count) {
      gl.disable(gl.DEPTH_TEST);
      this.#draw(this.dots.buffer, gl.POINTS, this.dots.count, [1, 1, 1, 0.8], 1);
    }
    gl.depthMask(true);
  }
}

// --- the flat map --------------------------------------------------------------------------------------------------------------
export class FlatMap {
  constructor(gl) {
    this.gl = gl;
    this.flat = program(gl, FLAT_VERTEX, FLAT_FRAGMENT, "corner");
    this.texture = fieldTexture(gl);
    this.quad = buffer(gl, new Float32Array([0, 0, 1, 0, 0, 1, 1, 1]));
  }
  /** `data` holds `rows` rows (time) of `columns` complex values (position). */
  setField(columns, rows, data) {
    this.cells = [columns, rows];
    upload(this.gl, this.texture, columns, rows, data);
  }
  draw({ width, height, upright, phase, gain }) {
    const { gl, flat } = this;
    gl.viewport(0, 0, width, height);
    gl.disable(gl.DEPTH_TEST);
    gl.disable(gl.BLEND);
    gl.useProgram(flat.p);
    gl.activeTexture(gl.TEXTURE0);
    gl.bindTexture(gl.TEXTURE_2D, this.texture);
    gl.uniform1i(flat.at("field"), 0);
    gl.uniform2f(flat.at("cells"), ...this.cells);
    gl.uniform1i(flat.at("upright"), upright ? 1 : 0);
    gl.uniform1i(flat.at("phase"), phase ? 1 : 0);
    gl.uniform1f(flat.at("gain"), gain);
    gl.enableVertexAttribArray(0);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.quad);
    gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
  }
}
