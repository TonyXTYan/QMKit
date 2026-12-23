// evolve2d.splitStep through WebGL 2, in fragment shaders, for the benchmark page alone. It is here because browsers have had WebGL 2 for
// longer than WebGPU, and because the demos draw with it: a wave that is stepped here is already in a texture that they could draw from.
//
// The grid is a texture of ny × nx texels, so that a row of texels is a row of the grid. A fragment shader cannot write where it likes,
// so the transform is the kind (Stockham's) in which each output gathers its four inputs, and it is in order at the end. Each pass
// reads one texture and writes the other. As in js/qmkit-webgpu.js the phases are made by js/qmkit.js, in double precision, and handed
// over in two parts; here the compiler may join the two again, so the error is larger where it does.

import * as qm from "../../js/qmkit.js";
import { times, twoParts } from "../../js/qmkit-webgpu.js";

const HEAD = `#version 300 es
precision highp float; precision highp int; precision highp sampler2D;
vec2 mul(vec2 a, vec4 w) { return (a.x * w.xy + a.y * vec2(-w.y, w.x)) + (a.x * w.zw + a.y * vec2(-w.w, w.z)); }
`;
const CORNERS = `#version 300 es
void main() { gl_Position = vec4(gl_VertexID == 1 ? 3. : -1., gl_VertexID == 2 ? 3. : -1., 0., 1.); }`;

/** One pass of radix `r` along x (texture rows) or y, after passes that have done `span` points. `last` says what else goes in. */
const passShader = ({ along, n, r, span, inverse, phase, turn, take }) => {
  const at = (p, line) => (along === "x" ? `ivec2(${line}, ${p})` : `ivec2(${p}, ${line})`);
  const [mine, line] = along === "x" ? ["here.y", "here.x"] : ["here.x", "here.y"];
  const input = (s) => {
    const z = `texelFetch(psi, ${at(`j + ${(s * n) / r}`, "line")}, 0).xy`;
    if (s === 0) return `vec2 v0 = ${z};`;
    return `w = texelFetch(tw, ivec2((m * ${(s * n) / (span * r)}) & ${n - 1}, 0), 0);${inverse ? " w = vec4(w.x, -w.y, w.z, -w.w);" : ""}
  vec2 v${s} = mul(${z}, w);`;
  };
  // The twiddle factors carry the whole of e^{-2πi s·p/(span·r)}, the transform of four or two points included, so what is left is a sum.
  return `${HEAD}
uniform sampler2D psi; uniform sampler2D tw;
${phase ? "uniform sampler2D kin;" : ""} ${turn ? "uniform sampler2D turn;" : ""} ${take ? "uniform sampler2D loss; uniform sampler2D taken;" : ""}
layout(location = 0) out vec2 wave; ${take ? "layout(location = 1) out float absorbed;" : ""}
void main() {
  ivec2 here = ivec2(gl_FragCoord.xy);
  int p = ${mine}; int line = ${line};
  int m = p & ${span * r - 1};
  int j = (p / ${span * r}) * ${span} + (p & ${span - 1});
  vec4 w;
  ${Array.from({ length: r }, (_, s) => input(s)).join("\n  ")}
  vec2 sum = ${Array.from({ length: r }, (_, s) => `v${s}`).join(" + ")};
  ${phase ? `sum = mul(sum, texelFetch(kin, ivec2(p, ${phase === "each" ? "line" : "0"}), 0));` : ""}
  ${take ? "absorbed = texelFetch(taken, here, 0).x + texelFetch(loss, here, 0).x * dot(sum, sum);" : ""}
  ${turn ? "sum = mul(sum, texelFetch(turn, here, 0));" : ""}
  wave = sum;
}`;
};
const turnShader = `${HEAD}
uniform sampler2D psi; uniform sampler2D turn;
out vec2 wave;
void main() { ivec2 q = ivec2(gl_FragCoord.xy); wave = mul(texelFetch(psi, q, 0).xy, texelFetch(turn, q, 0)); }`;
// Two values of ψ to a texel, because every browser reads back four floats at a time and only some read two.
const packShader = `${HEAD}
uniform sampler2D psi;
out vec4 pair;
void main() { ivec2 q = ivec2(gl_FragCoord.xy); pair = vec4(texelFetch(psi, ivec2(2 * q.x, q.y), 0).xy, texelFetch(psi, ivec2(2 * q.x + 1, q.y), 0).xy); }`;
const paintShader = `${HEAD}
uniform sampler2D psi; uniform float peak;
out vec4 colour;
void main() {
  ivec2 n = textureSize(psi, 0);
  vec2 z = texelFetch(psi, ivec2(gl_FragCoord.yx * vec2(n) / ${"PAINT"}.), 0).xy;
  float h = atan(z.y, z.x);
  colour = vec4((0.5 + 0.5 * cos(h + vec3(0., 2.1, 4.2))) * min(length(z) / peak, 1.), 1.);
}`;

/** The radices of n points, fours first. */
const radices = (n) => [...Array(Math.floor(Math.log2(n) / 2)).fill(4), ...(Math.log2(n) % 2 ? [2] : [])];

/** A context that can hold a wave, with its name, or the reason why there is none. */
export function context(canvas) {
  let gl = null;
  try {
    gl = canvas?.getContext("webgl2", { antialias: false, depth: false, alpha: false, powerPreference: "high-performance" }) ?? null;
  } catch { /* the same as none */ }
  if (!gl) return { gl, why: "there is no WebGL 2 here" };
  if (!gl.getExtension("EXT_color_buffer_float")) return { gl: null, why: "this WebGL 2 cannot write 32-bit floats" };
  const named = gl.getExtension("WEBGL_debug_renderer_info");
  return { gl, why: null, name: String(gl.getParameter(named ? named.UNMASKED_RENDERER_WEBGL : gl.RENDERER)) };
}

/** The members of the stepper in js/qmkit-webgpu.js, on a WebGL 2 context. */
export class WebGlSplitStep2D {
  #things = [];
  #frames = new Map();
  constructor(gl, options, paint = 512) {
    const cpu = qm.evolve2d.splitStep(options);
    const { grid, _gauge: gauge, _loss: loss } = cpu;
    const { nx, ny, size } = grid;
    if (Math.max(nx, ny) > gl.getParameter(gl.MAX_TEXTURE_SIZE)) throw new Error("the grid is larger than a texture may be");
    Object.assign(this, { gl, grid, paint, masked: loss !== null });
    while (gl.getError()) { /* what others left */ }
    gl.bindVertexArray(this.#keep(gl.createVertexArray(), "deleteVertexArray"));
    gl.disable(gl.BLEND);
    gl.pixelStorei(gl.UNPACK_ALIGNMENT, 4);

    const wave = () => this.#texture(ny, nx, gl.RG32F, gl.RG, null);
    const phases = (w, h, data) => this.#texture(w, h, gl.RGBA32F, gl.RGBA, data);
    this.waves = [wave(), wave()];
    this.taken = this.masked ? [0, 1].map(() => this.#texture(ny, nx, gl.R32F, gl.RED, new Float32Array(size))) : [null, null];
    this.lost = this.masked ? this.#texture(ny, nx, gl.R32F, gl.RED, Float32Array.from(loss)) : null;
    this.packed = this.#texture(ny / 2, nx, gl.RGBA32F, gl.RGBA, null);
    this.picture = this.#texture(paint, paint, gl.RGBA8, gl.RGBA, null, gl.UNSIGNED_BYTE);

    // js/qmkit.js keeps its kinetic phases in bit-reversed order, with the axis first and then the line.
    const kinetic = (n, plan, f, lines) => {
      const place = new Uint32Array(n);
      plan.rev.forEach((k, b) => (place[k] = b));
      return phases(n, lines, twoParts(n * lines, (q) => {
        const at = place[q % n] * lines + Math.floor(q / n);
        return [f.c[at], f.s[at]];
      }, 1 / n));
    };
    const twiddles = (n) => phases(n, 1, twoParts(n, (j) => [Math.cos((2 * Math.PI * j) / n), -Math.sin((2 * Math.PI * j) / n)]));
    const turning = (f, g) => phases(ny, nx, twoParts(size, times(f, g)));
    const x = { along: "x", n: nx, kin: kinetic(nx, cpu._px, gauge?.x ?? cpu._kx, gauge ? ny : 1), tw: twiddles(nx), phase: gauge ? "each" : "same" };
    const y = { along: "y", n: ny, kin: kinetic(ny, cpu._py, gauge?.y ?? cpu._ky, gauge ? nx : 1), tw: twiddles(ny), phase: gauge ? "each" : "same" };

    const programs = new Map();
    const program = (code) => {
      if (!programs.has(code)) programs.set(code, this.#program(code));
      return programs.get(code);
    };
    /** There and back along one axis. With `turn` a last phase goes in, and with `take` the mask's share is written down before it. */
    const axis = ({ along, n, kin, tw, phase }, turn = null, take = false) => [false, true].flatMap((inverse) => {
      let span = 1;
      return radices(n).map((r) => {
        const last = span * r === n;
        const what = { along, n, r, span, inverse, phase: last && !inverse ? phase : null, turn: Boolean(last && inverse && turn), take: last && inverse && take };
        span *= r;
        return { program: program(passShader(what)), take: what.take, textures: { tw, ...(what.phase ? { kin } : {}), ...(what.turn ? { turn } : {}), ...(what.take ? { loss: this.lost } : {}) } };
      });
    });
    const turn = (f, g) => ({ program: program(turnShader), textures: { turn: turning(f, g) } });
    const close = gauge ? x : y;
    this.start = [turn(cpu._half, gauge?.on)];
    this.passes = gauge ? [...axis(x, turning(gauge.toY)), ...axis(y, turning(gauge.toX))] : axis(x);
    this.between = axis(close, turning(cpu._full), this.masked);
    this.end = axis(close, turning(cpu._last, gauge?.off), this.masked);
    this.pack = { program: program(packShader), textures: {} };
    this.colour = { program: program(paintShader.replace("PAINT", String(paint))), textures: {} };
    this.#check();
  }
  #keep(thing, way) {
    this.#things.push([thing, way]);
    return thing;
  }
  #check() {
    const wrong = this.gl.getError();
    if (this.gl.isContextLost()) throw new Error("WebGL 2 gave up");
    if (wrong) throw new Error(wrong === this.gl.OUT_OF_MEMORY ? "the graphics card has too little memory" : `WebGL 2 refused, error ${wrong}`);
  }
  #texture(width, height, inside, format, data, type = this.gl.FLOAT) {
    const { gl } = this;
    const t = this.#keep(gl.createTexture(), "deleteTexture");
    gl.bindTexture(gl.TEXTURE_2D, t);
    gl.texImage2D(gl.TEXTURE_2D, 0, inside, width, height, 0, format, type, data);
    for (const k of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(gl.TEXTURE_2D, k, gl.NEAREST);
    return t;
  }
  #program(code) {
    const { gl } = this;
    const p = this.#keep(gl.createProgram(), "deleteProgram");
    for (const [kind, text] of [[gl.VERTEX_SHADER, CORNERS], [gl.FRAGMENT_SHADER, code]]) {
      const s = this.#keep(gl.createShader(kind), "deleteShader");
      gl.shaderSource(s, text);
      gl.compileShader(s);
      gl.attachShader(p, s);
      if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error(`a shader does not compile: ${gl.getShaderInfoLog(s)}`);
    }
    gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error(`a shader does not link: ${gl.getProgramInfoLog(p)}`);
    const names = ["psi", "tw", "kin", "turn", "loss", "taken"].filter((k) => gl.getUniformLocation(p, k));
    gl.useProgram(p);
    names.forEach((k, unit) => gl.uniform1i(gl.getUniformLocation(p, k), unit));
    return { p, names, peak: gl.getUniformLocation(p, "peak") };
  }
  /** What draws into these textures. */
  #into(...targets) {
    const { gl } = this;
    let inner = this.#frames;
    for (const t of targets.slice(0, -1)) {
      if (!inner.has(t)) inner.set(t, new Map());
      inner = inner.get(t);
    }
    const last = targets.at(-1);
    if (!inner.has(last)) {
      const f = this.#keep(gl.createFramebuffer(), "deleteFramebuffer");
      gl.bindFramebuffer(gl.FRAMEBUFFER, f);
      targets.forEach((t, i) => t && gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0 + i, gl.TEXTURE_2D, t, 0));
      gl.drawBuffers(targets.flatMap((t, i) => (t ? [gl.COLOR_ATTACHMENT0 + i] : [])));
      if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) throw new Error("WebGL 2 cannot draw into these textures");
      inner.set(last, f);
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, inner.get(last));
  }
  #draw({ program: { p, names }, textures }, held) {
    const { gl } = this;
    gl.useProgram(p);
    names.forEach((k, unit) => {
      gl.activeTexture(gl.TEXTURE0 + unit);
      gl.bindTexture(gl.TEXTURE_2D, textures[k] ?? held[k]);
    });
    gl.drawArrays(gl.TRIANGLES, 0, 3);
  }
  #go(passes) {
    const { waves, taken } = this;
    for (const pass of passes) {
      this.#into(waves[1], pass.take ? taken[1] : null);
      this.#draw(pass, { psi: waves[0], taken: taken[0] });
      waves.reverse();
      if (pass.take) taken.reverse();
    }
  }
  load(psi) {
    const { gl, grid: { nx, ny, size } } = this;
    const data = new Float32Array(2 * size);
    for (let q = 0; q < size; q++) {
      data[2 * q] = psi.re[q];
      data[2 * q + 1] = psi.im[q];
    }
    gl.activeTexture(gl.TEXTURE0);
    gl.bindTexture(gl.TEXTURE_2D, this.waves[0]);
    gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, ny, nx, gl.RG, gl.FLOAT, data);
    if (!this.masked) return;
    gl.bindTexture(gl.TEXTURE_2D, this.taken[0]);
    gl.texSubImage2D(gl.TEXTURE_2D, 0, 0, 0, ny, nx, gl.RED, gl.FLOAT, new Float32Array(size));
  }
  run(steps = 1) {
    const { gl, grid: { nx, ny } } = this;
    gl.viewport(0, 0, ny, nx);
    this.#go(this.start);
    for (let s = 1; s <= steps; s++) {
      this.#go(this.passes);
      this.#go(s < steps ? this.between : this.end);
      if (s % 16 === 0) gl.flush();
    }
  }
  /** Waits until the wave is there. gl.finish() does not in every browser, and reading a value does. */
  async done() {
    const { gl } = this;
    this.#into(this.waves[0], null);
    gl.readPixels(0, 0, 1, 1, gl.RGBA, gl.FLOAT, new Float32Array(4));
    this.#check();
  }
  #read(texture) {
    const { gl, grid: { nx, ny, size } } = this;
    const out = new Float32Array(2 * size);
    gl.viewport(0, 0, ny / 2, nx);
    this.#into(this.packed, null);
    this.#draw(this.pack, { psi: texture });
    gl.readPixels(0, 0, ny / 2, nx, gl.RGBA, gl.FLOAT, out);
    this.#check();
    return out;
  }
  async interleaved() {
    return this.#read(this.waves[0]);
  }
  async absorbed() {
    return this.#read(this.taken[0]).filter((_, i) => i % 2 === 0);
  }
  /** Colours the wave by its phase into a picture that stays on the card, and waits for it. */
  async draw(peak) {
    const { gl, paint } = this;
    gl.viewport(0, 0, paint, paint);
    this.#into(this.picture, null);
    gl.useProgram(this.colour.program.p);
    gl.uniform1f(this.colour.program.peak, peak);
    this.#draw(this.colour, { psi: this.waves[0] });
    gl.readPixels(0, 0, 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, new Uint8Array(4));
    this.#check();
  }
  destroy() {
    for (const [thing, way] of this.#things) this.gl[way](thing);
  }
}
