// The sums that demos/quantum-field.js spends its time on, in JavaScript, in Rust (rust/qmkit-rows/src/field.rs) and on a graphics card: the circular waves of a poke,
// the height of every ball of the sheet, and the trail of a packet. What they mean is in demos/parts/quantum-field.js.

const { abs, ceil, floor, max, min, sqrt } = Math;

export const RADII = { step: 0.2, count: 130 }; // where a poke is worked out, in fm: out to 25.8
export const POKES = 12; // that can be there at once

/** Σₘ table[i, m]·by[m] for each of `rows` rows. Four sums at a time, since a processor can add faster than it can wait for the last sum. */
function timesRows(table, by, rows) {
  const count = by.length;
  const out = new Float64Array(rows);
  const even = count - (count % 4);
  for (let i = 0; i < rows; i++) {
    const from = i * count;
    let [a, b, c, d] = [0, 0, 0, 0];
    for (let m = 0; m < even; m += 4) {
      a += table[from + m] * by[m];
      b += table[from + m + 1] * by[m + 1];
      c += table[from + m + 2] * by[m + 2];
      d += table[from + m + 3] * by[m + 3];
    }
    for (let m = even; m < count; m++) a += table[from + m] * by[m];
    out[i] = a + b + (c + d);
  }
  return out;
}

export const IN_JS = {
  id: "js",
  times: timesRows,
  /**
   * The height of each of n by n balls on `size` fm: the sum of the pokes, each `{ x, y, end, fade, list }` with its heights at the radii of `RADII` in `list`, read
   * between them by Catmull and Rom's cubic and times `fade`. Nothing from `end` on, where the cubic would still feel what is inside.
   */
  sheet(pokes, n, size) {
    const out = new Float32Array(n * n);
    const [apart, start] = [size / (n - 1), -size / 2];
    const last = RADII.count - 3;
    for (const { x, y, end, fade, list } of pokes) {
      const reach = min(end, (last + 1) * RADII.step);
      for (let j = 0; j < n; j++) {
        const dy = start + j * apart - y;
        if (abs(dy) >= reach) continue;
        const half = sqrt(reach * reach - dy * dy); // only what the ring has got to
        const [from, to] = [max(0, ceil((x - half - start) / apart)), min(n - 1, floor((x + half - start) / apart))];
        for (let i = from; i <= to; i++) {
          const dx = start + i * apart - x;
          const r = sqrt(dx * dx + dy * dy);
          if (r >= reach) continue;
          const u = r / RADII.step;
          const k = floor(u);
          const f = u - k;
          const [p, q, s, v] = [list[k ? k - 1 : 1], list[k], list[k + 1], list[k + 2]];
          out[j * n + i] += fade * (q + 0.5 * f * (s - p + f * (2 * p - 5 * q + 4 * s - v + f * (3 * (q - s) + v - p))));
        }
      }
    }
    return out;
  },
  /** Σₘ tableₘ(x)·(cₘ − i sₘ) for each row of angles, as re, im pairs. `waves` holds the tables one after another, and `turns` cₘ and sₘ, row after row. */
  trail(waves, turns, rows, wide) {
    const count = waves.length / wide;
    const out = new Float32Array(rows * wide);
    const line = new Float64Array(wide);
    for (let row = 0; row < rows; row++) {
      line.fill(0);
      for (let m = 0; m < count; m++) {
        const [c, s, from] = [turns[2 * (row * count + m)], turns[2 * (row * count + m) + 1], m * wide];
        for (let j = 0; j < wide; j += 2) {
          line[j] += waves[from + j] * c + waves[from + j + 1] * s;
          line[j + 1] += waves[from + j + 1] * c - waves[from + j] * s;
        }
      }
      out.set(line, row * wide);
    }
    return out;
  },
};

/** The same in Rust. `module` is rows-simd.wasm, compiled. */
export class InRust {
  id = "rust";
  #x;
  #rooms = new Map();
  #there = new Map(); // the long tables that lie there already
  constructor(module) {
    this.#x = new WebAssembly.Instance(module, {}).exports;
  }
  /** Room for so many numbers, by name. A room that has become too small is left behind for a larger one. */
  #room(name, length, Kind = Float64Array) {
    let room = this.#rooms.get(name);
    if (!room || room.length < length) {
      const at = this.#x.free();
      this.#x.memory.grow(ceil((length * Kind.BYTES_PER_ELEMENT) / 65536));
      this.#rooms.set(name, (room = { at, length }));
      this.#there.delete(name);
    }
    return room.at;
  }
  #view(at, length, Kind = Float64Array) {
    return new Kind(this.#x.memory.buffer, at, length); // made each time, since the memory can move when it grows
  }
  #put(name, list) {
    const at = this.#room(name, list.length);
    this.#view(at, list.length).set(list);
    return at;
  }
  #long(name, list) {
    const at = this.#room(name, list.length);
    if (this.#there.get(name) !== list) this.#view(at, list.length).set(list);
    this.#there.set(name, list);
    return at;
  }
  times(table, by, rows) {
    const [a, b, to] = [this.#long("table", table), this.#put("by", by), this.#room("sums", rows)];
    this.#x.times_rows(a, b, to, rows, by.length);
    return this.#view(to, rows).slice();
  }
  sheet(pokes, n, size) {
    const lists = this.#room("lists", POKES * (RADII.count + 4));
    pokes.forEach(({ list, x, y, end, fade }, k) => this.#view(lists + 8 * k * (RADII.count + 4), RADII.count + 4).set([x, y, end, fade, ...list]));
    const to = this.#room("heights", n * n, Float32Array);
    this.#x.poked_sheet(lists, pokes.length, RADII.count, RADII.step, to, n, size);
    return this.#view(to, n * n, Float32Array).slice();
  }
  trail(waves, turns, rows, wide) {
    const [a, b, line, to] = [this.#long("waves", waves), this.#put("turns", turns), this.#room("line", wide), this.#room("trail", rows * wide, Float32Array)];
    this.#x.trail_rows(a, b, line, to, rows, waves.length / wide, wide);
    return this.#view(to, rows * wide, Float32Array).slice();
  }
}

const SHADER = /* wgsl */ `
struct Look { n: u32, pokes: u32, size: f32, spare: f32 }
@group(0) @binding(0) var<uniform> look: Look;
@group(0) @binding(1) var<storage, read> pokes: array<vec4f>;  // x, y, end, fade
@group(0) @binding(2) var<storage, read> lists: array<f32>;
@group(0) @binding(3) var<storage, read_write> heights: array<f32>;
@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) g: vec3u) {
  let at = vec2f(g.xy) * look.size / f32(look.n - 1u) - look.size / 2.;
  if (g.x >= look.n) { return; }
  var sum = 0.;
  for (var m = 0u; m < look.pokes; m++) {
    let poke = pokes[m];
    let r = distance(at, poke.xy);
    let u = r / ${RADII.step};
    let k = u32(u);
    if (r >= poke.z || k > ${RADII.count - 3}u) { continue; }
    let f = u - f32(k);
    let at0 = m * ${RADII.count}u;
    let p = lists[at0 + select(k - 1u, 1u, k == 0u)];
    let q = lists[at0 + k];
    let s = lists[at0 + k + 1u];
    let v = lists[at0 + k + 2u];
    sum += poke.w * (q + 0.5 * f * (s - p + f * (2. * p - 5. * q + 4. * s - v + f * (3. * (q - s) + v - p))));
  }
  heights[g.y * look.n + g.x] = sum;
}`;

/** The sheet on a graphics card. `sheet` promises the heights, and one is worked out after another. */
export class OnCard {
  id = "webgpu";
  #device;
  #pipeline;
  #given;
  #sized = null;
  #tail;
  #gone = false;
  constructor(device) {
    this.#device = device;
    device.pushErrorScope("validation"); // or what is wrong with this would come out as a flat sheet
    this.#pipeline = device.createComputePipeline({ layout: "auto", compute: { module: device.createShaderModule({ code: SHADER }), entryPoint: "main" } });
    const { STORAGE, UNIFORM, COPY_DST } = GPUBufferUsage;
    this.#given = [[16, UNIFORM], [16 * POKES, STORAGE], [4 * POKES * RADII.count, STORAGE]].map(([size, usage]) => device.createBuffer({ size, usage: usage | COPY_DST }));
    this.#tail = device.popErrorScope().then((wrong) => {
      if (wrong) throw new Error(wrong.message);
    });
  }
  #sizedFor(n) {
    if (this.#sized?.n === n) return this.#sized;
    this.#sized?.buffers.forEach((b) => b.destroy());
    const { STORAGE, COPY_SRC, COPY_DST, MAP_READ } = GPUBufferUsage;
    const buffers = [STORAGE | COPY_SRC, COPY_DST | MAP_READ].map((usage) => this.#device.createBuffer({ size: 4 * n * n, usage }));
    const entries = [...this.#given, buffers[0]].map((buffer, binding) => ({ binding, resource: { buffer } }));
    return (this.#sized = { n, buffers, group: this.#device.createBindGroup({ layout: this.#pipeline.getBindGroupLayout(0), entries }) });
  }
  sheet(pokes, n, size) {
    return (this.#tail = this.#tail.then(() => this.#sheet(pokes, n, size)));
  }
  async #sheet(pokes, n, size) {
    if (this.#gone) return new Float32Array(n * n);
    const { queue } = this.#device;
    const { buffers: [heights, copy], group } = this.#sizedFor(n);
    const [look, places, lists] = this.#given;
    const head = new ArrayBuffer(16);
    new Uint32Array(head, 0, 2).set([n, pokes.length]);
    new Float32Array(head, 8, 1).set([size]);
    queue.writeBuffer(look, 0, head);
    if (pokes.length) {
      queue.writeBuffer(places, 0, Float32Array.from(pokes.flatMap(({ x, y, end, fade }) => [x, y, end, fade])));
      pokes.forEach(({ list }, m) => queue.writeBuffer(lists, 4 * m * RADII.count, Float32Array.from(list)));
    }
    const encoder = this.#device.createCommandEncoder();
    const pass = encoder.beginComputePass();
    pass.setPipeline(this.#pipeline);
    pass.setBindGroup(0, group);
    pass.dispatchWorkgroups(ceil(n / 64), n);
    pass.end();
    encoder.copyBufferToBuffer(heights, 0, copy, 0, 4 * n * n);
    queue.submit([encoder.finish()]);
    await copy.mapAsync(GPUMapMode.READ);
    const out = new Float32Array(copy.getMappedRange()).slice();
    copy.unmap();
    return out;
  }
  destroy() {
    this.#gone = true;
    const end = () => [...this.#given, ...(this.#sized?.buffers ?? [])].forEach((b) => b.destroy());
    this.#tail.then(end, end);
  }
}
