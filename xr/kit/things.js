// The rest of a room: lines, balls, boards with words on them and the floor. All of it is drawn from plain lists, so a scene never touches
// WebGL. Sizes are in metres. Colours are as on a screen, [red, green, blue, how solid] from 0 to 1.

import { program } from "../../demos/kit/surface.js";

const LINE = `#version 300 es
in vec3 a;
in vec3 b;
in vec4 way;       // which end, which side, half the width, and the least width in pixels
in vec4 tint;
uniform mat4 view;
uniform vec3 eye;
uniform float pixel; // how wide a pixel is at a distance of one metre
out float side;
out float soft;
out vec4 ink;
void main() {
  vec3 p = mix(a, b, way.x);
  vec3 to = eye - p;
  float far = length(to);
  float half_ = way.z, least = 0.75 * pixel * far;
  float drawn = max(half_, least) + 0.75 * pixel * far;
  p += normalize(cross(b - a, to)) * way.y * drawn;
  side = way.y * drawn;
  soft = pixel * far;
  // Thinner than a pixel: as wide as one, and fainter.
  ink = vec4(tint.rgb, tint.a * min(1.0, half_ / least));
  side = way.y * drawn / max(half_, least);
  soft = soft / max(half_, least);
  gl_Position = view * vec4(p, 1.0);
}`;
const LINE_INK = `#version 300 es
precision highp float;
in float side;
in float soft;
in vec4 ink;
out vec4 colour;
void main() {
  float a = ink.a * clamp((1.0 + 0.5 * soft - abs(side)) / soft, 0.0, 1.0);
  colour = vec4(ink.rgb * a, a);
}`;
const BALL = `#version 300 es
in vec2 corner;
uniform mat4 view;
uniform vec3 eye, middle;
uniform float radius;
out vec2 at;
out vec3 right, up, back;
void main() {
  at = corner * 1.08;
  back = normalize(eye - middle);
  right = normalize(cross(vec3(0.0, 1.0, 0.001), back));
  up = cross(back, right);
  gl_Position = view * vec4(middle + radius * (at.x * right + at.y * up), 1.0);
}`;
const BALL_INK = `#version 300 es
precision highp float;
in vec2 at;
in vec3 right, up, back;
uniform vec4 tint;
uniform float glow;    // 0 for a solid ball, 1 for one that shines by itself
out vec4 colour;
void main() {
  float r = length(at);
  float a = tint.a * clamp((1.0 - r) / fwidth(r) + 0.5, 0.0, 1.0);
  if (a <= 0.0) discard;
  vec3 n = at.x * right + at.y * up + sqrt(max(1.0 - r * r, 0.0)) * back;
  float lit = mix(0.28 + 0.72 * max(dot(n, normalize(vec3(-0.5, 0.75, 0.45))), 0.0), 1.0, glow);
  colour = vec4(tint.rgb * lit * a, a);
}`;
const BOARD = `#version 300 es
in vec2 corner;
uniform mat4 view, model;
uniform vec2 size;
out vec2 at;
void main() {
  at = vec2(0.5 + 0.5 * corner.x, 0.5 - 0.5 * corner.y);
  gl_Position = view * model * vec4(0.5 * corner * size, 0.0, 1.0);
}`;
const BOARD_INK = `#version 300 es
precision highp float;
uniform sampler2D words;
uniform float shown;
in vec2 at;
out vec4 colour;
void main() {
  colour = texture(words, at) * shown;
  if (colour.a < 0.004) discard;
}`;
// Rings a metre apart round the place where one stands: something to stand on, and a measure of the room.
const FLOOR = `#version 300 es
in vec2 corner;
uniform mat4 view;
uniform vec3 middle;
out vec2 at;
void main() { at = 7.0 * corner; gl_Position = view * vec4(middle + vec3(at.x, 0.0, at.y), 1.0); }`;
const FLOOR_INK = `#version 300 es
precision highp float;
in vec2 at;
out vec4 colour;
void main() {
  float r = length(at);
  float w = max(fwidth(r), 1e-4);
  float ring = abs(fract(r + 0.5) - 0.5);
  float width = max(0.004, 0.5 * w);
  float line = clamp((width + 0.5 * w - ring) / w, 0.0, 1.0) * min(1.0, 0.008 / w) * step(0.5, r);
  float fade = exp(-0.16 * r * r) ;
  float a = 0.34 * line * fade + 0.05 * exp(-0.5 * r * r);
  colour = vec4(vec3(0.55, 0.54, 0.62) * a, a);
}`;

const STRIDE = 14; // numbers to a corner of a line

export class Things {
  #boards = new Map();
  constructor(gl) {
    this.gl = gl;
    this.programs = { line: program(gl, LINE, LINE_INK, "a"), ball: program(gl, BALL, BALL_INK, "corner"), board: program(gl, BOARD, BOARD_INK, "corner"), floor: program(gl, FLOOR, FLOOR_INK, "corner") };
    this.plane = gl.createVertexArray();
    gl.bindVertexArray(this.plane);
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 1, -1, -1, 1, 1, 1]), gl.STATIC_DRAW);
    gl.enableVertexAttribArray(0);
    gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
    this.lines = gl.createVertexArray();
    this.corners = gl.createBuffer();
    gl.bindVertexArray(this.lines);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.corners);
    [["a", 3], ["b", 3], ["way", 4], ["tint", 4]].reduce((offset, [name, count]) => {
      const at = gl.getAttribLocation(this.programs.line.p, name);
      gl.enableVertexAttribArray(at);
      gl.vertexAttribPointer(at, count, gl.FLOAT, false, 4 * STRIDE, 4 * offset);
      return offset + count;
    }, 0);
    gl.bindVertexArray(null);
    this.sharp = gl.getExtension("EXT_texture_filter_anisotropic");
  }
  /** Puts this moment's lines and words where the graphics card can reach them. Once, for both eyes. */
  ready(lines, boards) {
    const { gl } = this;
    const data = new Float32Array(lines.length * 6 * STRIDE);
    let q = 0;
    for (const { a, b, width = 0.002, tint } of lines) {
      for (const [end, side] of [[0, -1], [0, 1], [1, 1], [0, -1], [1, 1], [1, -1]]) {
        // Seen along its length, its two sides change over at its ends if each is measured from there. So both are measured the same way.
        data.set([...a, ...b, end, side, width / 2, 0, ...tint], q);
        q += STRIDE;
      }
    }
    gl.bindBuffer(gl.ARRAY_BUFFER, this.corners);
    gl.bufferData(gl.ARRAY_BUFFER, data, gl.DYNAMIC_DRAW);
    for (const board of boards) this.#paint(board);
  }
  #paint({ id, pixels: [width, height], key, draw }) {
    const { gl } = this;
    let it = this.#boards.get(id);
    if (it?.key === key) return;
    if (!it) {
      const canvas = Object.assign(document.createElement("canvas"), { width, height });
      it = { c: canvas.getContext("2d"), texture: gl.createTexture() };
      this.#boards.set(id, it);
      gl.bindTexture(gl.TEXTURE_2D, it.texture);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, gl.LINEAR_MIPMAP_LINEAR);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE);
      gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
      if (this.sharp) gl.texParameterf(gl.TEXTURE_2D, this.sharp.TEXTURE_MAX_ANISOTROPY_EXT, 8);
    }
    it.key = key;
    it.c.clearRect(0, 0, width, height);
    it.c.save();
    draw(it.c, width, height);
    it.c.restore();
    gl.bindTexture(gl.TEXTURE_2D, it.texture);
    gl.pixelStorei(gl.UNPACK_PREMULTIPLY_ALPHA_WEBGL, true);
    gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, it.c.canvas);
    gl.pixelStorei(gl.UNPACK_PREMULTIPLY_ALPHA_WEBGL, false);
    gl.generateMipmap(gl.TEXTURE_2D);
  }
  #start(name, eye) {
    const { gl } = this;
    const { p, at } = this.programs[name];
    gl.useProgram(p);
    gl.enable(gl.DEPTH_TEST);
    gl.depthFunc(gl.LEQUAL);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    gl.uniformMatrix4fv(at("view"), false, eye.matrix);
    gl.bindVertexArray(this.plane);
    return at;
  }
  floor(eye, middle) {
    const { gl } = this;
    const at = this.#start("floor", eye);
    gl.depthMask(false);
    gl.uniform3fv(at("middle"), middle);
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
    gl.depthMask(true);
  }
  /** Lines number `from` to `to` of those that `ready` was given. Those `inside` a cloud show through it, as balls do. */
  line(eye, from, to, pixel, { inside = false } = {}) {
    if (to <= from) return;
    const { gl } = this;
    const at = this.#start("line", eye);
    if (inside) gl.disable(gl.DEPTH_TEST);
    gl.depthMask(false);
    gl.uniform3fv(at("eye"), eye.eye);
    gl.uniform1f(at("pixel"), pixel);
    gl.bindVertexArray(this.lines);
    gl.drawArrays(gl.TRIANGLES, 6 * from, 6 * (to - from));
    gl.depthMask(true);
  }
  /** One that is `inside` a cloud shows through it: the depth that a cloud leaves behind is only that of its middle. */
  ball(eye, { at: middle, radius, tint, glow = 0, inside = false }) {
    const { gl } = this;
    const at = this.#start("ball", eye);
    if (inside) gl.disable(gl.DEPTH_TEST);
    gl.uniform3fv(at("eye"), eye.eye);
    gl.uniform3fv(at("middle"), middle);
    gl.uniform1f(at("radius"), radius);
    gl.uniform4fv(at("tint"), tint);
    gl.uniform1f(at("glow"), glow);
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
  }
  board(eye, { id, board, size, shown = 1 }) {
    const { gl } = this;
    const at = this.#start("board", eye);
    gl.activeTexture(gl.TEXTURE0);
    gl.bindTexture(gl.TEXTURE_2D, this.#boards.get(id).texture);
    gl.uniform1i(at("words"), 0);
    gl.uniform1f(at("shown"), shown);
    gl.uniformMatrix4fv(at("model"), false, board);
    gl.uniform2fv(at("size"), size);
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
  }
}
