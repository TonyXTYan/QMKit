// Clouds to walk round. A wavefunction is worked out on the graphics card into a block of values, once for both eyes, and each eye then
// looks through that block along a ray for every pixel. The rays are the costly part, so they run at a share of the full resolution,
// into a picture of their own that is laid over the rest. Knows WebGL 2, and nothing about WebXR or the page.

import { GLSL_COLOUR } from "../../demos/kit/colour.js";
import { program } from "../../demos/kit/surface.js";
import { inverse, point, product } from "./math.js";

/** Whether this device can work out a block: it has to be able to draw into half floats. */
export const able = (gl) => Boolean(gl.getExtension("EXT_color_buffer_float") ?? gl.getExtension("EXT_color_buffer_half_float"));

const PLANE = `#version 300 es
in vec2 corner;
out vec2 at;
void main() { at = corner; gl_Position = vec4(corner, 0.0, 1.0); }`;

function texture(gl, target, filter = gl.LINEAR) {
  const t = gl.createTexture();
  gl.bindTexture(target, t);
  for (const f of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(target, f, filter);
  for (const w of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T, gl.TEXTURE_WRAP_R]) if (w !== gl.TEXTURE_WRAP_R || target === gl.TEXTURE_3D) gl.texParameteri(target, w, gl.CLAMP_TO_EDGE);
  return t;
}
/** A table of `rows` curves, each `width` values long, for a shader to read between its values. */
export function table(gl, width, rows, data) {
  const t = texture(gl, gl.TEXTURE_2D);
  gl.pixelStorei(gl.UNPACK_ALIGNMENT, 4);
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.R16F, width, rows, 0, gl.RED, gl.FLOAT, data);
  return t;
}
function plane(gl) {
  const vao = gl.createVertexArray();
  gl.bindVertexArray(vao);
  gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 1, -1, -1, 1, 1, 1]), gl.STATIC_DRAW);
  gl.enableVertexAttribArray(0);
  gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
  gl.bindVertexArray(null);
  return vao;
}

/**
 * Works out blocks of ψ. `source` is GLSL with whatever uniforms it needs and `vec2 psi(vec3 p)`, where p has length 1 at the edge of
 * what there is, with y up. Each value holds ψ and how open the place is towards the lamp, which gives a cloud its body.
 */
export class Baker {
  constructor(gl, source) {
    this.gl = gl;
    const most = Math.min(gl.getParameter(gl.MAX_DRAW_BUFFERS), gl.getParameter(gl.MAX_COLOR_ATTACHMENTS));
    this.at = most >= 8 ? 8 : 4; // layers at once
    this.plane = plane(gl);
    this.program = program(gl, PLANE, `#version 300 es
precision highp float;
precision highp sampler2D;
precision highp sampler3D;
uniform float n;       // values along each side
uniform float layer;   // the first of the layers that are drawn now
uniform vec3 lamp;     // towards the lamp, as far as the shading looks
uniform float cut;
in vec2 at;
${Array.from({ length: this.at }, (_, i) => `layout(location = ${i}) out vec4 out${i};`).join("\n")}
${source}
vec4 value(float k) {
  // The outermost values lie on the edge.
  vec3 p = vec3((gl_FragCoord.xy - 0.5) / (n - 1.0), k / (n - 1.0)) * 2.0 - 1.0;
  if (dot(p, p) > 1.1) return vec4(0.0);
  vec2 z = psi(p), l = psi(p + lamp);
  float open_ = 1.0 - max(dot(l, l) - cut, 0.0) / (max(dot(z, z) - cut, 0.0) + 0.02);
  return vec4(z, clamp(0.62 + 0.55 * open_, 0.16, 1.25), 1.0);
}
void main() {
${Array.from({ length: this.at }, (_, i) => `  out${i} = value(layer + ${i}.0);`).join("\n")}
}`, "corner");
  }
  /** Room for `many` blocks of n × n × n values, one behind the other. */
  room(n, many = 1) {
    const { gl } = this;
    const deep = n * many;
    const block = texture(gl, gl.TEXTURE_3D);
    gl.texStorage3D(gl.TEXTURE_3D, 1, gl.RGBA16F, n, n, deep);
    const frames = [];
    for (let k = 0; k < deep; k += this.at) {
      const frame = gl.createFramebuffer();
      gl.bindFramebuffer(gl.FRAMEBUFFER, frame);
      for (let i = 0; i < this.at; i++) gl.framebufferTextureLayer(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0 + i, block, 0, k + i);
      gl.drawBuffers(Array.from({ length: this.at }, (_, i) => gl.COLOR_ATTACHMENT0 + i));
      frames.push(frame);
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    return { block, frames, n, many };
  }
  /** `set(at)` sets the uniforms of `source`; `which` is the block to fill. */
  bake(room, { which = 0, lamp = [0, 0, 0], cut = 0 }, set) {
    const { gl, program: { p, at } } = this;
    const { n, frames } = room;
    gl.useProgram(p);
    gl.disable(gl.BLEND);
    gl.disable(gl.DEPTH_TEST);
    gl.disable(gl.CULL_FACE);
    gl.viewport(0, 0, n, n);
    gl.uniform1f(at("n"), n);
    gl.uniform3fv(at("lamp"), lamp);
    gl.uniform1f(at("cut"), cut);
    set(at);
    gl.bindVertexArray(this.plane);
    for (let k = 0; k < n; k += this.at) {
      gl.bindFramebuffer(gl.FRAMEBUFFER, frames[(which * n + k) / this.at]);
      gl.uniform1f(at("layer"), k);
      gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
    }
    gl.bindVertexArray(null);
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
  }
}

const BOX = `#version 300 es
in vec3 corner;
uniform mat4 view, model;
out vec3 at;
void main() { at = corner; gl_Position = view * model * vec4(corner, 1.0); }`;
const MOST = 80; // steps along a ray
const THROUGH = `#version 300 es
precision highp float;
precision highp sampler3D;
uniform sampler3D block;
uniform vec3 eye;        // from inside the block, whose edge is a ball of radius 1
uniform vec3 size;       // values along a side, blocks in the texture, and which one this is
uniform float gain, cut, shown;
uniform vec2 turn;       // a phase that all of it has taken on
uniform float steps;
in vec3 at;
out vec4 colour;
${GLSL_COLOUR}
void main() {
  vec3 ray = normalize(at - eye);
  float b = dot(eye, ray);
  float d = b * b - dot(eye, eye) + 1.0;
  if (d <= 0.0) discard;
  float reach = sqrt(d);
  float from = max(-b - reach, 0.0), to = -b + reach;
  if (to <= from) discard;
  // Steps sit at fixed distances from the eye, not from the edge, so that nothing jumps where the edge does.
  float stride = 2.0 / steps;
  float s = (floor(from / stride) + 0.5) * stride;
  vec3 light = vec3(0.0);
  float clear = 1.0;     // the share of what lies behind that still shows
  float half_ = 0.5 - 0.5 / size.x;
  for (int i = 0; i < ${MOST}; i++, s += stride) {
    if (s > to || clear < 0.01) break;
    vec3 p = eye + s * ray;
    vec3 u = 0.5 + half_ * p;
    vec4 v = textureLod(block, vec3(u.xy, (u.z + size.z) / size.y), 0.0);
    float here = max(dot(v.xy, v.xy) - cut, 0.0);
    float glow = 1.0 - exp(-gain * here * stride);
    if (glow < 0.002) continue;
    vec2 z = vec2(v.x * turn.x - v.y * turn.y, v.x * turn.y + v.y * turn.x);
    light += clear * glow * phaseColour(z) * v.z;
    clear *= 1.0 - glow;
  }
  colour = vec4(light, 1.0 - clear) * shown;
}`;
const OVER = `#version 300 es
precision highp float;
uniform sampler2D picture;
uniform float deep;
in vec2 at;
out vec4 colour;
${GLSL_COLOUR}
void main() {
  vec4 c = texture(picture, 0.5 + 0.5 * at);
  if (c.a < 0.002) discard;
  colour = vec4(encode(c.rgb), c.a);
  gl_FragDepth = c.a > 0.05 ? deep : 1.0; // where the cloud is, for a headset that moves each picture with the head by its depth
}`;

export class Fogs {
  constructor(gl) {
    this.gl = gl;
    this.through = program(gl, BOX, THROUGH, "corner");
    this.over = program(gl, PLANE, OVER, "corner");
    this.plane = plane(gl);
    this.box = gl.createVertexArray();
    gl.bindVertexArray(this.box);
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([0, 1, 2, 3, 4, 5, 6, 7].flatMap((i) => [i & 1, (i >> 1) & 1, i >> 2].map((v) => 2 * v - 1))), gl.STATIC_DRAW);
    gl.enableVertexAttribArray(0);
    gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 0, 0);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, gl.createBuffer());
    // Each face's corners run anticlockwise seen from outside.
    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, new Uint16Array([[0, 4, 6, 2], [1, 3, 7, 5], [0, 1, 5, 4], [2, 6, 7, 3], [0, 2, 3, 1], [4, 5, 7, 6]].flatMap(([a, b, c, d]) => [a, b, c, a, c, d])), gl.STATIC_DRAW);
    gl.bindVertexArray(null);
    this.pictures = [];
  }
  #picture(eye, width, height) {
    const { gl } = this;
    let it = this.pictures[eye];
    if (it?.width === width && it.height === height) return it;
    if (it) {
      gl.deleteTexture(it.picture);
      gl.deleteFramebuffer(it.frame);
    }
    const picture = texture(gl, gl.TEXTURE_2D);
    gl.texStorage2D(gl.TEXTURE_2D, 1, gl.RGBA16F, width, height);
    const frame = gl.createFramebuffer();
    gl.bindFramebuffer(gl.FRAMEBUFFER, frame);
    gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, picture, 0);
    return (this.pictures[eye] = { picture, frame, width, height });
  }
  /** Draws what one eye sees of `fogs` into a picture of its own, `share` as wide and high as the eye's own. */
  look(eye, which, fogs, share) {
    const { gl, through: { p, at } } = this;
    const [width, height] = [eye.viewport[2], eye.viewport[3]].map((v) => Math.max(8, Math.round((v * share) / 8) * 8));
    const it = this.#picture(which, width, height);
    gl.bindFramebuffer(gl.FRAMEBUFFER, it.frame);
    gl.viewport(0, 0, width, height);
    gl.clearColor(0, 0, 0, 0);
    gl.clear(gl.COLOR_BUFFER_BIT);
    gl.useProgram(p);
    gl.disable(gl.DEPTH_TEST);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    gl.enable(gl.CULL_FACE);
    gl.cullFace(gl.FRONT); // the far side of the box, which is there to be drawn from inside it too
    gl.bindVertexArray(this.box);
    gl.activeTexture(gl.TEXTURE0);
    gl.uniform1i(at("block"), 0);
    gl.uniformMatrix4fv(at("view"), false, eye.matrix);
    const far = (f) => Math.hypot(...[0, 1, 2].map((i) => f.model[12 + i] - eye.eye[i]));
    for (const fog of [...fogs].sort((a, b) => far(b) - far(a))) {
      gl.bindTexture(gl.TEXTURE_3D, fog.room.block);
      gl.uniformMatrix4fv(at("model"), false, fog.model);
      gl.uniform3fv(at("eye"), point(inverse(fog.model), eye.eye));
      gl.uniform3f(at("size"), fog.room.n, fog.room.many, fog.which ?? 0);
      gl.uniform1f(at("gain"), fog.gain);
      gl.uniform1f(at("cut"), fog.cut ?? 0);
      gl.uniform1f(at("shown"), fog.shown ?? 1);
      gl.uniform2fv(at("turn"), fog.turn ?? [1, 0]);
      gl.uniform1f(at("steps"), Math.min(fog.steps ?? 64, MOST));
      gl.drawElements(gl.TRIANGLES, 36, gl.UNSIGNED_SHORT, 0);
    }
    gl.bindVertexArray(null);
    gl.disable(gl.CULL_FACE);
    return it;
  }
  /** Lays that picture over what is drawn already, at the depth of the place `middle`. */
  lay(eye, which, middle) {
    const { gl, over: { p, at } } = this;
    const m = eye.matrix;
    const [z, w] = [2, 3].map((r) => m[r] * middle[0] + m[4 + r] * middle[1] + m[8 + r] * middle[2] + m[12 + r]);
    gl.useProgram(p);
    gl.activeTexture(gl.TEXTURE0);
    gl.bindTexture(gl.TEXTURE_2D, this.pictures[which].picture);
    gl.uniform1i(at("picture"), 0);
    gl.uniform1f(at("deep"), w > 0.05 ? Math.min(Math.max(0.5 + (0.5 * z) / w, 0), 1) : 0.5);
    gl.enable(gl.DEPTH_TEST);
    gl.depthFunc(gl.ALWAYS);
    gl.enable(gl.BLEND);
    gl.blendFunc(gl.ONE, gl.ONE_MINUS_SRC_ALPHA);
    gl.bindVertexArray(this.plane);
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
    gl.bindVertexArray(null);
    gl.depthFunc(gl.LEQUAL);
  }
}
export const eyeOf = ({ projection, view, viewport }) => {
  const m = inverse(view);
  return { matrix: product(projection, view), eye: [m[12], m[13], m[14]], viewport };
};
