// A particle in a lattice with a steady force along it: it swings instead of falling, unless it tunnels out of its band. The full
// Schrödinger equation in one dimension, with nothing about bands put in.

import { qm } from "./kit/qm.js";
import { css, phaseColour } from "./kit/colour.js";
import { FINENESS, STORY, define, onGrid, range } from "./kit/define.js";
import { SANS, disc, percent, pixels, polyline, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { LATTICE } from "./parts/units.js";

const N = 2048;
const SITES = 128; // lattice periods on the grid, with ħ = m = d = 1
const EDGE = 14; // width of the layer at each end that takes away what reaches it
const PERIODS = 4;
const ROWS = 240; // times kept for the map
const COLUMNS = 320;
const BANDS = 3;

export class Tilted {
  t = 0; // in Bloch periods
  end = PERIODS;
  constructor({ depth, force, width, grid = "usual", steps = 1, crowd = 0 }) {
    this.grid = qm.Grid.periodic({ n: N * FINENESS[grid], length: SITES });
    const recoil = Math.PI ** 2 / 2;
    this.lattice = qm.lattice.optical({ depth: depth * recoil });
    this.force = force * recoil;
    this.period = this.lattice.blochPeriod(this.force);
    this.swing = this.lattice.swing(this.force);
    // Room for the swing: to the right of the start, or to both sides for a packet of one well.
    this.middle = width < 0.5 ? 0 : this.swing / 2;
    const room = width < 0.5 ? 1.25 * this.swing + 1 : Math.max(1.1 * this.swing, 3.2 * width + this.swing / 2 + 1);
    this.half = Math.min(Math.max(room, 6), SITES / 2 - EDGE - this.middle);
    this.psi = this.lattice.packet({ grid: this.grid, sigma: width });
    this.peak = this.psi.re.reduce((m, v, i) => Math.max(m, v * v + this.psi.im[i] ** 2), 0);
    const V = this.lattice.potential(this.grid.x).map((v, i) => v - this.force * this.grid.x[i]);
    this.steps = Math.ceil((this.period * FINENESS[grid]) / (0.01 * steps) / ROWS) * ROWS; // to a period, so that every row falls on a step
    const mask = qm.evolve1d.absorbingMask({ grid: this.grid, width: EDGE });
    this.solver = qm.evolve1d.splitStep({ grid: this.grid, V, dt: this.period / this.steps, mask });
    // Atoms in one wave that push each other apart add g|ψ|² to the potential: `crowd` is that at the peak of the start, against F·d.
    this.turn = (crowd * this.force * this.period) / this.steps / this.peak;
    this.done = 0;
    this.map = new Uint8Array(ROWS * COLUMNS);
    this.lines = Array.from({ length: BANDS }, (_, band) => Array.from({ length: 65 }, (_, i) => this.lattice.energy(Math.PI * (i / 32 - 1), band) / recoil));
    this.held = [];
    // Where the lowest band alone would put the middle of the packet: its energy goes up as the particle goes down the slope.
    const e0 = this.lattice.energy(0);
    this.path = Array.from({ length: 65 }, (_, i) => (this.lattice.energy((2 * Math.PI * i) / 64) - e0) / this.force);
    this.#note();
  }
  advance(by) {
    this.t = Math.min(this.t + by, this.end);
    const to = Math.floor(this.t * this.steps + 1e-6);
    const each = (this.steps * PERIODS) / ROWS;
    while (this.done < to) {
      const next = Math.min(to, (Math.floor(this.done / each + 1e-9) + 1) * each);
      const steps = Math.round(next - this.done);
      if (this.turn) for (let i = 0; i < steps; i++) this.#crowded();
      else this.psi = this.solver.step(this.psi, steps);
      this.done = Math.round(next);
      if (this.done % each === 0) this.#note();
    }
  }
  /** One step in which each place also turns by the density there. */
  #crowded() {
    const { re, im } = (this.psi = this.solver.step(this.psi, 1));
    for (let i = 0; i < re.length; i++) {
      const angle = -this.turn * (re[i] * re[i] + im[i] * im[i]);
      const [c, s, a] = [Math.cos(angle), Math.sin(angle), re[i]];
      re[i] = a * c - im[i] * s;
      im[i] = a * s + im[i] * c;
    }
  }
  /** Remembers this moment: a row of the map, and what is left in the lowest band. */
  #note() {
    const row = Math.min(Math.round((this.done / this.steps / PERIODS) * ROWS), ROWS);
    if (row < ROWS) {
      const from = this.middle - this.half;
      const { x, dx } = this.grid;
      const density = (i) => this.psi.re[i] ** 2 + this.psi.im[i] ** 2;
      for (let j = 0; j < COLUMNS; j++) {
        const at = (from + ((j + 0.5) * 2 * this.half) / COLUMNS - x[0]) / dx;
        const i = Math.floor(at);
        const d = density(i) + (at - i) * (density(i + 1) - density(i));
        this.map[row * COLUMNS + j] = Math.min(255, 255 * (d / this.peak) ** 0.7);
      }
    }
    if (row % 4 === 0) this.held.push([this.done / this.steps, this.lattice.populations(this.psi, this.grid, 1)[0]]);
  }
  frame() {
    const { grid, psi, lattice, swing, middle, half, t, map, lines, path, period, held } = this;
    const shown = [];
    for (let i = 0; i < grid.n; i++) if (Math.abs(grid.x[i] - middle) <= half) shown.push([grid.x[i], psi.re[i], psi.im[i]]);
    const bands = Array.from(lattice.populations(psi, grid, BANDS));
    let [near, sum] = [0, 0];
    for (const [x, re, im] of shown) {
      sum += re * re + im * im;
      near += x * (re * re + im * im);
    }
    const copy = map.slice();
    const k = ((((t + 0.5) % 1) + 1) % 1) - 0.5; // crystal momentum, as a share of the zone
    // After the first pass of the zone's edge, and a while for the bands to settle, the share that crossed can be read off.
    const crossed = t >= 1 ? 1 - held.find(([at]) => at >= 1)[1] : null;
    return {
      shown, peak: this.peak, swing, middle, half, map: copy, rows: Math.min(Math.floor((this.done / this.steps / PERIODS) * ROWS) + 1, ROWS), lines, path, bands, k, period, t,
      place: sum > 0 ? near / sum : 0, left: held.at(-1)[1], crossed, zener: lattice.zener(this.force), spare: [copy],
    };
  }
}

export default define({
  name: "bloch-oscillations",
  title: "Bloch oscillations",
  line: "A steady push on a wave in a lattice only makes it swing to and fro.",
  thumb: { from: 0, to: 3, seconds: 7 },
  params: {
    depth: range("Depth of the lattice", [1, 10, 0.25], 2.5, { of: "energy", text: (v) => `$${v.toFixed(2)} E_R$` }),
    force: range("Force along it", [0.02, 0.5, 0.01], 0.06, { of: "force", text: (v) => `$${v.toFixed(2)} E_R/d$` }),
    width: range("Width of the packet", [0.2, 6, 0.1], 2, { of: "length", as: "width", text: (v) => `${v.toFixed(1)} $d$` }),
    crowd: range("Atoms push each other apart", [0, 3, 0.05], 0, { advanced: true, text: (v) => (v ? `${v.toFixed(2)} Fd at the peak` : "not at all"), note: "A condensate is one wave of many atoms. Where it is denser its phase turns faster, so its parts fall out of step and the swing dies away. For a clean swing experiments switch this off." }),
    ...onGrid(4),
  },
  units: LATTICE,
  presets: { "Swings": { depth: 2.5, force: 0.06, width: 2 }, "Breathes in place": { depth: 2.5, force: 0.06, width: 0.2 }, "Tunnels out": { depth: 1, force: 0.2, width: 2 } },
  clock: { unit: "Bloch periods", real: { unit: "$\\hbar/E_R$", of: "time", per: (p, run) => (run.period * Math.PI ** 2) / 2 }, quick: { grid: "coarse" }, end: PERIODS, rest: 1.5, pace: () => 1 / 6 },
  still: 2.5,
  print: PERIODS,
  heavy: true,
  simulate: (p) => new Tilted(p),
  readings: ({ place, left, zener, crossed, bands, k, period }) => ({ place, inBand: left, zener, crossed, bands, k, period }),

  pictures: {
    stage: canvas(draw, { label: "Above, a wavepacket in a lattice of wells with a force to the right, coloured by phase. Below, where it was at each moment, with time running down." }),
    chart: canvas(chart, { label: "Energy bands against crystal momentum, with a dot where the packet is" }),
  },

  words: [STORY, "The force pushes the crystal momentum along at a steady rate. At the edge of the zone the wave is as long as two wells, the lattice reflects it, and the momentum comes back in at the other edge. After each round the packet is where it started."],
  tell: ({ place, left, swing, zener, crossed, bands, k }, p, say) => ({
    story: zener > 0.12
      ? "The force is strong against the gap between the bands. At each pass of the zone's edge part of the packet jumps the gap instead of turning back, and that part falls away down the slope. This is Zener tunnelling."
      : p.width < 0.5
        ? "A packet that starts in a single well holds every momentum at once. Its parts swing in opposite directions, so it breathes in place."
        : "The force pushes to the right all the time, and yet the packet swings out and comes back. In free space it would simply fall.",
    figure: [say(place, "length", `${signed(place, 1)} $d$`), "from the start, on average"],
    key: "The lowest three bands, and the edges of the zone at the sides. Dots: the packet's share in each band.",
    rows: [
      ["Width of the swing, by the band", say(swing, "length", `${swing.toFixed(1)} $d$`)],
      ["Still in the lowest band", percent(left)],
      ["Crossed the gap in the first round", crossed === null ? "after one round" : percent(crossed)],
      ["Landau–Zener formula", percent(zener)],
    ],
  }),
  leavesOut: "One dimension, and a lattice that is even everywhere, stands still and scatters no light. Atoms feel each other on average only: what single collisions do, which ends the swinging in a laboratory, is not here.",
  notes: [
    ["Units", "Lengths are in lattice periods $d$ and energies in recoil energies $E_R = \\pi^2\\hbar^2/2md^2$. The Bloch period is $h/Fd$ and depends on nothing else. For strontium-88 in a lattice of 266 nm period that hangs under gravity, $Fd/h$ is 575 Hz."],
    ["Method", "The one-dimensional Schrödinger equation with the lattice and the force in it, by split-step evolution on 2,048 points. No band is put in by hand. The bands in the chart, and the packet's shares in them, are worked out separately from plane waves. What runs off the ends of the grid is taken away. Atoms that push each other apart, if there are any, do so in the mean field: each feels the average density."],
    ["Colour", "Colour is the phase of ψ, and brightness its size."],
    ["The formula", "Landau and Zener give the share that crosses as $e$ to the power $-\\Delta^2md/4\\hbar^2F$, with Δ the gap. It takes the bands as two straight lines that would cross, which suits weak lattices best. From the second round on, the parts in different bands can meet again and interfere, so later rounds need not repeat the first."],
  ],
});

function draw(c, { frame, params, t, w, h, theme, keep, room }) {
  const { shown, middle, half, map, rows, path } = frame;
  const small = w < 620;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 24 - room;
  const [left, right] = [gutter + (small ? 26 : 40), w - gutter];
  const top = 24;
  const split = top + (bottom - top) * 0.4;
  const x = (v) => left + ((v - middle + half) / (2 * half)) * (right - left);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;

  // The packet over the wells. The slope is drawn far too shallow, or the wells would not show.
  const rise = Math.min(34, (split - top) * 0.2);
  const deep = Math.min(16, (split - top) * 0.12);
  const floor = (v) => split - 14 - deep + (rise * (v - middle)) / half - deep * (0.5 - 0.5 * Math.cos(2 * Math.PI * v));
  const tall = (split - 14 - deep - rise - top) / (1.08 * Math.sqrt(frame.peak));
  const points = [];
  for (let v = middle - half; v <= middle + half; v += Math.min(1 / 12, half / 150)) points.push([x(v), floor(v)]);
  const crest = ([v, re, im]) => [x(v), Math.max(floor(v) - tall * Math.hypot(re, im), top)];
  for (let i = 1; i < shown.length; i++) {
    const [p, q] = [shown[i - 1], shown[i]];
    const [re, im] = [p[1] + q[1], p[2] + q[2]];
    if (Math.hypot(re, im) < 0.008) continue;
    const [[x0, y0], [x1, y1]] = [crest(p), crest(q)];
    c.beginPath(); // a slice of the packet, a little too wide so that no gap shows beside the next one
    c.moveTo(x0, floor(p[0]));
    c.lineTo(x0, y0);
    c.lineTo(x1 + 1, y1);
    c.lineTo(x1 + 1, floor(q[0]));
    c.closePath();
    c.fillStyle = css(phaseColour(re, im), theme.light ? 0.8 : 1);
    c.fill();
  }
  polyline(c, points, theme.soft, 1.5);
  const arrow = Math.min(64, (right - left) * 0.14);
  const ay = top - 8;
  c.textAlign = "left";
  c.fillStyle = theme.soft;
  c.fillText("Force", left, ay + 4);
  polyline(c, [[left + 42, ay], [left + 42 + arrow, ay]], theme.soft, 2);
  polyline(c, [[left + 36 + arrow, ay - 5], [left + 42 + arrow, ay], [left + 36 + arrow, ay + 5]], theme.soft, 2);

  // Where it has been, time running down.
  const roof = split + 12;
  c.save();
  c.beginPath();
  c.rect(left, roof, right - left, bottom - roof);
  c.clip();
  pixels(c, {
    width: COLUMNS, height: ROWS, at: [left, roof, right - left, bottom - roof], keep,
    fill: (out) => {
      for (let q = 0; q < map.length; q++) {
        const v = q < rows * COLUMNS ? map[q] : 0;
        for (let k = 0; k < 3; k++) out[4 * q + k] = theme.tone(k, v / 255);
        out[4 * q + 3] = 255;
      }
    },
  });
  const y = (s) => roof + (s / PERIODS) * (bottom - roof);
  const curve = Array.from({ length: PERIODS * 32 + 1 }, (_, i) => [x(path[(2 * i) % 64]), y(i / 32)]);
  polyline(c, curve, theme.light ? theme.soft : theme.bar, 1.5, [4, 5]);
  c.restore();
  polyline(c, [[left, y(t)], [right, y(t)]], theme.rule, 1);
  c.textAlign = "right";
  c.textBaseline = "middle";
  for (let i = 0; i <= PERIODS; i++) c.fillText(String(i), left - 8, y(i));
  c.textAlign = "left";
  c.save();
  c.translate(gutter + 2, y(PERIODS) - 4);
  c.rotate(-Math.PI / 2);
  if (!small || bottom - roof > 130) c.fillText("← Bloch periods", 0, 0);
  c.restore();
  // A ruler of whole wells.
  const ruler = [1, 2, 5, 10, 20].findLast((v) => (v / (2 * half)) * (right - left) < 130) ?? 1;
  const from = right - (ruler / (2 * half)) * (right - left);
  polyline(c, [[from, bottom + 8], [right, bottom + 8]], theme.soft, 2);
  c.textAlign = "right";
  c.fillText(ruler === 1 ? "1 well" : `${ruler} wells`, from - 8, bottom + 8);
}

function chart(c, { frame, w, h, theme }) {
  const { lines, bands, k } = frame;
  const top = Math.min(Math.max(...lines[BANDS - 1]), 11) * 1.03;
  const low = Math.min(...lines[0]) - 0.4;
  const [x, y] = [(s) => 8 + (s + 0.5) * (w - 16), (e) => h - 8 - ((e - low) / (top - low)) * (h - 16)];
  polyline(c, [[x(-0.5), 0], [x(-0.5), h]], theme.line, 1);
  polyline(c, [[x(0.5), 0], [x(0.5), h]], theme.line, 1);
  lines.forEach((band) => polyline(c, band.map((e, i) => [x(i / 64 - 0.5), y(e)]), theme.soft, 1.5));
  bands.forEach((share, b) => {
    if (share < 0.002) return;
    const at = (k + 0.5) * 64;
    const i = Math.min(Math.floor(at), 63);
    disc(c, x(k), y(lines[b][i] + (at - i) * (lines[b][i + 1] - lines[b][i])), 2 + 6 * Math.sqrt(share), theme.strong);
  });
}
