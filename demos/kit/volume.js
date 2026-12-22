// Draws a hydrogen state, or two superposed, as a glowing cloud: WebGL 2 walks a ray through the atom for every pixel and reads ψ
// from two small tables, one along r and one along cos θ. Takes a context, tables and sizes, and knows nothing about the page.

import { GLSL_COLOUR } from "./colour.js";
import { buffer, looks, program } from "./surface.js";

export const GAIN = 20;

const VERTEX = `#version 300 es
in vec2 corner;
out vec2 at;
void main() { at = corner; gl_Position = vec4(corner, 0.0, 1.0); }`;

const FRAGMENT = `#version 300 es
precision highp float;
precision highp sampler2D;
uniform sampler2D radial;  // R₁, R₂ against r, up to the atom's edge
uniform sampler2D polar;   // Θ₁, Θ₂ against cos θ
uniform ivec2 turns;       // m₁, m₂
uniform vec2 beat;         // e^{−i(E₂−E₁)t}
uniform vec3 eye, right, up, back; // the camera, with the atom's edge at 1
uniform vec2 lens;         // half the picture's width and height at a distance of 1
uniform float gain;
uniform vec2 paper;        // the background from 0 (black) to 1 (white), and how strong colours are on it
in vec2 at;
out vec4 colour;
${GLSL_COLOUR}
vec2 times(vec2 a, vec2 b) { return vec2(a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x); }
vec2 around(vec2 e, int m) {   // e^{imφ} from e^{iφ}
  if (m < 0) e.y = -e.y;
  vec2 z = vec2(1.0, 0.0);
  for (int i = 0; i < abs(m); i++) z = times(z, e);
  return z;
}
vec2 psi(vec3 p) {
  float r = length(p);
  // Texel centres: the tables' first and last entries sit on the ends of their ranges.
  vec2 R = texture(radial, vec2((r * 1023.0 + 0.5) / 1024.0, 0.5)).rg;
  vec2 T = texture(polar, vec2(((0.5 + 0.5 * p.z / max(r, 1e-6)) * 511.0 + 0.5) / 512.0, 0.5)).rg;
  vec2 e = p.xy / max(length(p.xy), 1e-6);
  return R.x * T.x * around(e, turns.x) + R.y * T.y * times(beat, around(e, turns.y));
}
void main() {
  vec3 ray = normalize(at.x * lens.x * right + at.y * lens.y * up - back);
  float b = dot(eye, ray);
  float d = b * b - dot(eye, eye) + 1.0;
  vec3 light = vec3(0.0);
  float clear = 1.0;           // the share of what lies behind that still shows
  if (d > 0.0) {
    const int STEPS = 72;
    float half_ = sqrt(d);
    float stride = 2.0 * half_ / float(STEPS);
    // Starting each ray at its own depth trades bands for fine grain.
    float s = -b - half_ + stride * fract(52.9829189 * fract(dot(gl_FragCoord.xy, vec2(0.06711056, 0.00583715))));
    for (int i = 0; i < STEPS && clear > 0.01; i++, s += stride) {
      vec3 p = eye + s * ray;
      if (dot(p, p) > 1.0) continue;
      vec2 z = psi(p);
      float here = dot(z, z);
      float glow = 1.0 - exp(-gain * here * stride);
      if (glow < 0.002) continue;
      // Shaded by whether the cloud thins out or thickens towards the lamp, which gives it a body.
      vec2 lamp = psi(p + 0.07 * normalize(0.55 * up + 0.35 * back - 0.75 * right));
      float open_ = 1.0 - dot(lamp, lamp) / (here + 0.02);
      light += clear * glow * paper.y * phaseColour(z) * clamp(0.62 + 0.55 * open_, 0.16, 1.25);
      clear *= 1.0 - glow;
    }
  }
  // The z axis, one pixel wide, behind everything that glows.
  vec3 side = cross(ray, vec3(0.0, 0.0, 1.0));
  float miss = abs(dot(eye, side)) / max(length(side), 1e-6);
  float along = (eye.z - ray.z * dot(eye, ray)) / max(dot(side, side), 1e-6);
  if (abs(along) < 1.0) light += mix(0.06, -0.45, paper.x) * clear * (1.0 - smoothstep(0.5, 1.5, miss / fwidth(miss)));
  colour = vec4(encode(light + clear * paper.x), 1.0);
}`;

function table(gl, width, data) {
  const t = gl.createTexture();
  gl.bindTexture(gl.TEXTURE_2D, t);
  for (const [k, v] of [["MIN_FILTER", "LINEAR"], ["MAG_FILTER", "LINEAR"], ["WRAP_S", "CLAMP_TO_EDGE"], ["WRAP_T", "CLAMP_TO_EDGE"]]) {
    gl.texParameteri(gl.TEXTURE_2D, gl[`TEXTURE_${k}`], gl[v]);
  }
  gl.pixelStorei(gl.UNPACK_ALIGNMENT, 4);
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.RG16F, width, 1, 0, gl.RG, gl.FLOAT, data);
  return t;
}

export class Cloud {
  constructor(gl) {
    this.gl = gl;
    this.program = program(gl, VERTEX, FRAGMENT, "corner");
    this.quad = buffer(gl, new Float32Array([-1, -1, 1, -1, -1, 1, 1, 1]));
  }
  setAtom(atom) {
    const { gl } = this;
    for (const t of [this.radial, this.polar]) if (t) gl.deleteTexture(t);
    // Half floats run out near 6e-8, so the radial table is sent in units of the picture's own scale.
    this.radial = table(gl, 1024, atom.radial.map((v) => v / atom.scale));
    this.polar = table(gl, 512, atom.polar);
    this.atom = atom;
  }
  /** `beat` is the phase of the second state against the first's, −(E₂ − E₁)t/ħ. */
  draw({ width, height, yaw, pitch, beat, gain = GAIN, look = looks.dark }) {
    const { gl, atom, program: { p, at } } = this;
    gl.viewport(0, 0, width, height);
    if (!atom) return;
    const back = [Math.sin(yaw) * Math.cos(pitch), -Math.cos(yaw) * Math.cos(pitch), Math.sin(pitch)];
    const right = [Math.cos(yaw), Math.sin(yaw), 0];
    const up = [-Math.sin(yaw) * Math.sin(pitch), Math.cos(yaw) * Math.sin(pitch), Math.cos(pitch)];
    const { distance, lens } = Cloud.frame(width / height);
    gl.disable(gl.DEPTH_TEST);
    gl.disable(gl.BLEND);
    gl.useProgram(p);
    [this.radial, this.polar].forEach((t, i) => {
      gl.activeTexture(gl.TEXTURE0 + i);
      gl.bindTexture(gl.TEXTURE_2D, t);
    });
    gl.uniform1i(at("radial"), 0);
    gl.uniform1i(at("polar"), 1);
    gl.uniform2i(at("turns"), atom.states[0][2], atom.states[1]?.[2] ?? 0);
    gl.uniform2f(at("beat"), Math.cos(beat), Math.sin(beat));
    gl.uniform3fv(at("eye"), back.map((v) => v * distance));
    gl.uniform3fv(at("right"), right);
    gl.uniform3fv(at("up"), up);
    gl.uniform3fv(at("back"), back);
    gl.uniform2fv(at("lens"), lens);
    gl.uniform1f(at("gain"), gain);
    gl.uniform2f(at("paper"), look.paper, look.strength);
    gl.enableVertexAttribArray(0);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.quad);
    gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
    gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
  }
  /** A camera that lets the outer sixth of the sphere, where there is next to nothing, run off the frame. */
  static frame(aspect) {
    const distance = 3.6;
    const edge = 0.84 / Math.sqrt(distance * distance - 1);
    return { distance, lens: aspect > 1 ? [edge * aspect, edge] : [edge, edge / aspect] };
  }
}
