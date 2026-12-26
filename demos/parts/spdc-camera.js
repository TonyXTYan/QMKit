// What a camera behind the crystal sees, for parts/spdc.js: the light of every colour at every point of the picture, added up. It is the slowest sum of the lab, so it is here three times over,
// in JavaScript, in Rust (rust/qmkit-rows/src/camera.rs) and for the graphics card. All three take the same job, plain numbers and nothing else, and give the same picture.

import { fallBy, matching, tableOf } from "../../js/crystals.js";

const { PI, abs, ceil, log, max, sqrt } = Math;
const REACH = 40; // how far the tables of js/crystals.js go
const FINE = 0.02;
export const EACH = 17; // numbers for an edge between two colours: what Δk is straight ahead, and eight for how each photon's kz falls, as `scaled` gives them

/**
 * A job is `{ n, rows, reach, half, profile, edges, waves, cells }`: the picture has n × n points from −reach to reach in the sines of the angles, of which `rows` rows are worked out. `waves` has
 * `EACH` numbers for each of the `edges` between the colours, for each kind of photon, and `half` is half the crystal's length. `cells` has four for each edge: how much light the colours between
 * it and the edge before it count for, or −1 where a stretch of colours begins, and red, green and blue.
 *
 * What comes back has four numbers for each point and kind: the light, and it in red, green and blue.
 */
export function expose({ n, rows, reach, half, profile, edges, waves, cells }) {
  const kinds = waves.length;
  const out = new Float64Array(4 * kinds * rows * n);
  const area = areas(profile);
  const mean = (a, b) => (abs(b - a) < 0.05 ? matching((a + b) / 2, profile) ** 2 : (area(b, 0) - area(a, 0)) / (b - a));
  const at = (i) => ((2 * (i + 0.5)) / n - 1) * reach;
  const across = Float64Array.from({ length: n }, (_, a) => at(a));
  waves.forEach((of, kind) => {
    const each = Array.from({ length: edges }, (_, e) => ({ base: of[EACH * e], here: of.slice(EACH * e + 1, EACH * e + 9), there: of.slice(EACH * e + 9, EACH * (e + 1)) }));
    const lags = [new Float64Array(edges * n), new Float64Array(edges * n)]; // of this row, and of the one above it
    const [last, before] = [new Float64Array(n), new Float64Array(n)];
    for (let b = 0; b < rows; b++) {
      const [now, above] = b % 2 ? [lags[1], lags[0]] : lags;
      const y = at(b);
      const from = 4 * n * (kind * rows + b);
      for (let e = 0; e < edges; e++) {
        const { base, here, there } = each[e];
        const [size, red, green, blue] = cells.subarray(4 * e, 4 * e + 4);
        const row = e * n;
        let left = 0;
        for (let a = 0; a < n; a++) {
          const x = across[a];
          const lag = (now[row + a] = (base + fallBy(here, x, y) + fallBy(there, x, y)) * half);
          // As coarse as the picture is: blurred over the directions of the point, and summed over the colours of each cell
          const near = 0.5 * ((a ? abs(lag - left) : 0) + (b ? abs(lag - above[row + a]) : 0));
          const next = area(lag, near);
          if (size >= 0) {
            const over = lag - before[a];
            const middle = (before[a] + lag) / 2;
            const v = size * (abs(over) > 0.05 ? max((next - last[a]) / over, 0) : mean(middle - near, middle + near));
            const i = from + 4 * a;
            out[i] += v;
            out[i + 1] += v * red;
            out[i + 2] += v * green;
            out[i + 3] += v * blue;
          }
          left = before[a] = lag;
          last[a] = next;
        }
      }
    }
  });
  return out;
}
/** `matchingArea` for one profile. */
function areas(profile) {
  const [once, twice] = tableOf(profile);
  const [all, tail] = endsOf(profile);
  const end = twice[REACH / FINE];
  const look = (table, v) => {
    const i = (v / FINE) | 0;
    return table[i] + (v / FINE - i) * (table[i + 1] - table[i]);
  };
  const under = (u) => {
    const w = abs(u);
    return w < REACH ? look(twice, w) : end + all * (w - REACH) - tail * log(w / REACH);
  };
  return (x, blur) => {
    if (blur > 0.02) return (under(x + blur) - under(x - blur)) / (2 * blur);
    const v = abs(x);
    const y = v >= REACH ? all - tail / v : look(once, v);
    return x < 0 ? -y : y;
  };
}
/** The whole area from 0 on, and what is missing of it at w, times w. */
const endsOf = (profile) => (profile === "gauss" ? [sqrt(3 * PI) / 2, 0] : [PI / 2, 1 / 2]);

// --- Rust -------------------------------------------------------------------------------------------------------------------------------
const opened = new WeakMap();
/** The same by Rust, out of `rows` as js/fluid-rust.js opens them, or by JavaScript where there is none. */
export function exposeInRust(rows, job) {
  if (!opened.has(rows)) {
    const x = rows.open();
    opened.set(rows, x && { x, start: x.free() }); // once the memory has grown, it is free from another place on
  }
  const it = opened.get(rows);
  if (!it) return expose(job);
  const { n, rows: m, reach, half, profile, edges, waves, cells } = job;
  const { x, start } = it;
  const [once, twice] = tableOf(profile);
  const lengths = [waves.length * edges * EACH, cells.length, once.length, twice.length, (2 * edges + 3) * n, 4 * waves.length * m * n];
  const short = start + 8 * lengths.reduce((a, b) => a + b) - x.memory.buffer.byteLength;
  if (short > 0) x.memory.grow(ceil(short / 65536));
  let next = start;
  const [of, light, first, second, work, out] = lengths.map((length) => {
    const a = new Float64Array(x.memory.buffer, next, length);
    next += 8 * length;
    return a;
  });
  waves.forEach((v, k) => of.set(v, k * edges * EACH));
  light.set(cells);
  first.set(once);
  second.set(twice);
  x.expose(of.byteOffset, light.byteOffset, edges, waves.length, first.byteOffset, second.byteOffset, once.length, n, m, reach, half, Number(profile === "gauss"), work.byteOffset, out.byteOffset);
  return out.slice();
}

// --- the graphics card --------------------------------------------------------------------------------------------------------------------
// It works in single precision. What `fallBy` gives is good even so. The areas under the matching are kept as what is still missing of the whole, because that is small and they are taken from
// each other. The rest of the steps are those above.
const SHADER = /* wgsl */ `
struct Job { n: u32, rows: u32, edges: u32, gauss: u32, reach: f32, half: f32, all: f32, tail: f32 }
@group(0) @binding(0) var<uniform> job: Job;
@group(0) @binding(1) var<storage, read> waves: array<f32>;
@group(0) @binding(2) var<storage, read> cells: array<vec4f>;
@group(0) @binding(3) var<storage, read> table: array<vec2f>;
@group(0) @binding(4) var<storage, read_write> out: array<vec4f>;
const REACH = ${REACH}.;
const PER = ${1 / FINE}.;
const LAST = ${REACH / FINE}u;

fn missing(v: f32) -> vec2f { // of the area from 0 to v, and the area under that
  if (v >= REACH) { return vec2f(job.tail / v, table[LAST].y + job.tail * log(v / REACH)); }
  let i = min(u32(v * PER), LAST - 1u);
  return mix(table[i], table[i + 1u], v * PER - f32(i));
}
// The area as a share of the whole that goes from -1 to 1, and the rest
fn area(x: f32, blur: f32) -> vec2f {
  if (blur > .02) {
    return vec2f(clamp(x / blur, -1., 1.), -(missing(abs(x + blur)).y - missing(abs(x - blur)).y) / (2. * blur));
  }
  let s = select(1., -1., x < 0.);
  return vec2f(s, -s * missing(abs(x)).x);
}
fn between(a: vec2f, b: vec2f) -> f32 { return job.all * (b.x - a.x) + (b.y - a.y); }
fn square(x: f32) -> f32 {
  if (job.gauss == 1u) { return exp(-x * x / 3.); }
  if (abs(x) < .01) { return 1. - x * x / 3.; }
  let v = sin(x) / x;
  return v * v;
}
fn mean(a: f32, b: f32) -> f32 {
  if (abs(b - a) < .05) { return square((a + b) / 2.); }
  return between(area(a, 0.), area(b, 0.)) / (b - a);
}
fn fall(at: u32, x: f32, y: f32) -> f32 {
  let a = waves[at + 1u]; let b = waves[at + 2u]; let c = waves[at + 3u]; let d = waves[at + 4u]; let e = waves[at + 5u];
  if (waves[at] == 0.) {
    let t = a * x * x + b * y * y;
    return (t / (d + sqrt(d * d - t)) + c * x) * e;
  }
  let f = b * y * y;
  let g = c * x * x;
  let more = 2. * a * (f - g) - (f + g) * (f + g);
  let w = waves[at + 6u] * more / (abs(a) + sqrt(max(a * a - more, 0.))) + d * y * y + e * x * x;
  let k = waves[at + 7u];
  return w / (k + sqrt(k * k - w));
}
fn lag(at: u32, x: f32, y: f32) -> f32 { return (waves[at] + fall(at + 1u, x, y) + fall(at + 9u, x, y)) * job.half; }
fn place(i: u32) -> f32 { return (2. * (f32(i) + .5) / f32(job.n) - 1.) * job.reach; }

@compute @workgroup_size(8, 8)
fn main(@builtin(global_invocation_id) id: vec3u) {
  if (id.x >= job.n || id.y >= job.rows) { return; }
  let x = place(id.x);
  let y = place(id.y);
  let left = select(x, place(id.x - 1u), id.x > 0u);
  let above = select(y, place(id.y - 1u), id.y > 0u);
  var sum = vec4f(0.);
  var before = 0.;
  var last = vec2f(0.);
  for (var e = 0u; e < job.edges; e++) {
    let at = ${EACH}u * (id.z * job.edges + e);
    let here = lag(at, x, y);
    let near = .5 * (abs(here - lag(at, left, y)) + abs(here - lag(at, x, above)));
    let next = area(here, near);
    let cell = cells[e];
    if (cell.x >= 0.) {
      let over = here - before;
      let middle = (here + before) / 2.;
      var v = 0.;
      if (abs(over) > .05) { v = max(between(last, next) / over, 0.); } else { v = mean(middle - near, middle + near); }
      sum += cell.x * v * vec4f(1., cell.yzw);
    }
    before = here;
    last = next;
  }
  out[(id.z * job.rows + id.y) * job.n + id.x] = sum;
}`;
const pipelines = new WeakMap(); // one for each device
/** The same on a graphics card, as a promise. */
export async function exposeOnCard(device, { n, rows, reach, half, profile, edges, waves, cells }) {
  if (!pipelines.has(device)) {
    pipelines.set(device, device.createComputePipelineAsync({ layout: "auto", compute: { module: device.createShaderModule({ code: SHADER }), entryPoint: "main" } }));
  }
  const pipeline = await pipelines.get(device);
  const { STORAGE, UNIFORM, COPY_DST, COPY_SRC, MAP_READ } = GPUBufferUsage;
  const made = [];
  const buffer = (usage, size) => made[made.push(device.createBuffer({ size, usage })) - 1];
  const filled = (usage, data) => {
    const b = buffer(usage | COPY_DST, data.byteLength);
    device.queue.writeBuffer(b, 0, data);
    return b;
  };
  try {
    const head = new ArrayBuffer(32);
    const [all, tail] = endsOf(profile);
    new Uint32Array(head).set([n, rows, edges, Number(profile === "gauss")]);
    new Float32Array(head).set([reach, half, all, tail], 4);
    const of = new Float32Array(waves.length * edges * EACH);
    waves.forEach((v, k) => of.set(v, k * edges * EACH));
    const [once, twice] = tableOf(profile);
    const missing = new Float32Array(2 * (REACH / FINE + 1));
    for (let i = 0; i <= REACH / FINE; i++) missing.set([all - once[i], all * i * FINE - twice[i]], 2 * i);
    const size = 16 * waves.length * rows * n;
    const [out, copy] = [buffer(STORAGE | COPY_SRC, size), buffer(COPY_DST | MAP_READ, size)];
    const entries = [filled(UNIFORM, head), filled(STORAGE, of), filled(STORAGE, Float32Array.from(cells)), filled(STORAGE, missing), out].map((b, binding) => ({ binding, resource: { buffer: b } }));
    const encoder = device.createCommandEncoder();
    const pass = encoder.beginComputePass();
    pass.setPipeline(pipeline);
    pass.setBindGroup(0, device.createBindGroup({ layout: pipeline.getBindGroupLayout(0), entries }));
    pass.dispatchWorkgroups(ceil(n / 8), ceil(rows / 8), waves.length);
    pass.end();
    encoder.copyBufferToBuffer(out, 0, copy, 0, size);
    device.queue.submit([encoder.finish()]);
    await copy.mapAsync(GPUMapMode.READ);
    return new Float32Array(copy.getMappedRange()).slice();
  } finally {
    for (const b of made) b.destroy();
  }
}
