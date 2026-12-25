// Standard Model Feynman diagrams: every fundamental particle, every interaction vertex, and live QFT amplitudes from tree level to one loop.
// The physics is in demos/parts/qft.js. ħ = c = 1, energies in GeV, PDG 2024 masses.

import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, SERIF, disc, polyline } from "./kit/draw.js";
import { axes, even, legend } from "./kit/axes.js";
import { canvas } from "./kit/pictures.js";
import {
  E, G, MW, MZ, PARTICLES, PROCESSES, SECTORS, SW, SW2, VERTICES, VEV, checkVertex, evaluate, gellMannNishijima,
  particleOf, processOf, vertexOf,
} from "./parts/qft.js";
import { TRAY, dropOn, inspect, legsOf, magnet, moveVertex, preset, trayOf, without } from "./parts/feynman-sandbox.js";

const { PI, abs, cos, max, min, sin, sqrt } = Math;
const VIEWS = [["particles", "Particles"], ["vertices", "Vertices"], ["processes", "Processes"], ["sandbox", "Sandbox"]];
const onSandbox = ({ view }) => view === "sandbox";
const PARTICLE_CHOICES = PARTICLES.map((p) => [p.id, p.name]);
const VERTEX_CHOICES = VERTICES.map((v) => [v.id, v.name]);
const SECTOR_CHOICES = SECTORS.map((s) => [s.id, s.name]);
const PROCESS_CHOICES = PROCESSES.map((p) => [p.id, p.name]);
const onParticles = ({ view }) => view === "particles";
const onVertices = ({ view }) => view === "vertices";
const onProcesses = ({ view }) => view === "processes";
const collider = ({ process }) => ["mumu", "bhabha", "hadrons"].includes(process);
const scatter = ({ process }) => processOf(process).kind === "scatter";

const massText = (m, p) => (p?.kind === "neutrino" ? "massless in this model" : m === 0 ? "0" : m < 0.01 ? `${(1000 * m).toPrecision(4)} MeV` : m < 1 ? `${m.toPrecision(4)} GeV` : `${m.toPrecision(6)} GeV`);
const chargeText = (q) => (q === 0 ? "0" : q === 1 ? "+1" : q === -1 ? "−1" : q === 2 / 3 ? "+2/3" : q === -1 / 3 ? "−1/3" : String(q));
const t3Text = (t) => (t === 0 ? "0" : t === 0.5 ? "+1/2" : t === -0.5 ? "−1/2" : t === 1 ? "+1" : t === -1 ? "−1" : String(t));
const frac = (v) => (v === 0 ? "0" : v === 1 ? "1" : v === -1 ? "−1" : v === 1 / 3 ? "1/3" : v === 4 / 3 ? "4/3" : v === -2 / 3 ? "−2/3" : v === -2 ? "−2" : String(+v.toFixed(4)));
const antiName = (name) => (name.endsWith("⁻") ? `${name.slice(0, -1)}⁺` : `${name}̄`);

export class Model {
  t = 0;
  constructor(params) {
    this.diagram = preset(params.start ?? "mumu");
    this.note = "";
    this.drag = null;
    this.fly = null;
    this.pick = null;
    this.next = 3;
    this.set(params);
  }
  set(params) {
    const start = params.start ?? "mumu";
    if (this.params && start !== this.params.start) this.diagram = preset(start);
    this.params = params;
    this.result = evaluate(params);
    this.particle = particleOf(params.particle);
    this.vertex = vertexOf(params.vertex);
    this.sector = SECTORS.find((s) => s.id === params.sector) ?? SECTORS[0];
    this.check = checkVertex(params.vertex, params.particle);
    return true;
  }
  advance(by) {
    this.t += by;
    if (this.fly && this.t >= this.fly.until) this.fly = null;
  }
  seek(t) {
    this.t = t;
  }
  clear() {
    this.diagram = { placed: [], links: [] };
    this.note = "";
    this.drag = null;
    this.pick = null;
    this.fly = null;
  }
  remove(id = this.pick) {
    if (!id) return;
    this.diagram = without(this.diagram, id);
    this.pick = null;
    this.note = "Removed that vertex.";
  }
  down(x, y, box) {
    this.fly = null;
    const tray = trayHit(x, y, box);
    if (tray) {
      this.drag = { kind: tray, x, y, from: "tray", id: `v${this.next++}`, home: traySlot(tray, box) };
      this.pick = null;
      return;
    }
    const hit = this.diagram.placed.find((v) => Math.hypot(v.x - x, v.y - y) < 18);
    if (hit) {
      this.pick = hit.id;
      this.drag = { kind: hit.kind, x, y, from: "canvas", id: hit.id, home: { x: hit.x, y: hit.y }, moved: false };
    } else this.pick = null;
  }
  move(x, y) {
    if (!this.drag) return;
    this.drag = { ...this.drag, x, y, moved: true };
    if (this.drag.from === "canvas") this.diagram = moveVertex(this.diagram, this.drag.id, x, y);
  }
  up(x, y, box) {
    if (!this.drag) return;
    const drag = this.drag;
    this.drag = null;
    const tray = trayHit(x, y, box) || y >= box.tray;
    if (tray || y > box.bottom + 8 || x < box.left || x > (box.right ?? 1e9)) {
      if (drag.from === "canvas") this.diagram = without(this.diagram, drag.id);
      this.note = "Returned to the gallery.";
      this.fly = { kind: drag.kind, x0: x, y0: y, x1: drag.home.x, y1: drag.home.y, t0: this.t, until: this.t + 0.35, mode: "home" };
      this.pick = null;
      return;
    }
    if (drag.from === "canvas" && !drag.moved) return;
    const trial = { id: drag.id, kind: drag.kind, x, y };
    const held = this.diagram;
    const pull = magnet(held, trial);
    if (pull && !pull.ok) {
      this.note = pull.why;
      const back = drag.from === "canvas" ? drag.home : drag.home;
      if (drag.from === "canvas") this.diagram = moveVertex(held, drag.id, drag.home.x, drag.home.y);
      this.fly = { kind: drag.kind, x0: x, y0: y, x1: back.x, y1: back.y, t0: this.t, until: this.t + 0.45, mode: "bounce", why: pull.why };
      return;
    }
    const out = dropOn(held, trial, x, y);
    this.diagram = out.diagram;
    this.pick = drag.id;
    this.note = out.snapped ? "Snapped to a matching leg." : "";
    if (out.snapped) this.fly = { kind: drag.kind, x0: x, y0: y, x1: out.vertex.x, y1: out.vertex.y, t0: this.t, until: this.t + 0.22, mode: "snap" };
  }
  frame() {
    const diagram = this.drag?.from === "canvas" ? this.diagram : this.diagram;
    return {
      t: this.t, result: this.result, particle: this.particle, vertex: this.vertex, sector: this.sector, check: this.check,
      view: this.params.view, diagram, note: this.note, drag: this.drag, fly: this.fly, pick: this.pick,
      readout: inspect(diagram), magnet: this.drag ? magnet(diagram, this.drag) : null,
    };
  }
}

function traySlots(w, box) {
  const n = TRAY.length;
  const tw = Math.min(64, (w - 16) / n);
  return TRAY.map((v, i) => ({ ...v, x: 8 + i * tw, y: box.tray, w: tw - 4, h: 28 }));
}

function traySlot(id, box) {
  const slots = traySlots(box.w ?? 640, box);
  const slot = slots.find((s) => s.id === id) ?? slots[0];
  return { x: slot.x + slot.w / 2, y: slot.y + 14 };
}

function trayHit(x, y, box) {
  if (y < box.tray) return null;
  const slots = traySlots(box.w ?? 640, box);
  return slots.find((s) => x >= s.x && x <= s.x + s.w)?.id ?? null;
}

function inset(state) {
  const head = state.head || 0;
  const room = state.room || 0;
  const low = room && state.w < 600 ? room + 52 : room;
  return { top: head + 8, bottom: state.h - low - 12, tray: state.h - low - 44, left: 8, right: state.w - 8, w: state.w };
}

function arrow(c, x0, y0, x1, y1, theme, anti = false) {
  polyline(c, [[x0, y0], [x1, y1]], theme.ink, 1.6);
  const dx = x1 - x0;
  const dy = y1 - y0;
  const L = Math.hypot(dx, dy) || 1;
  const ux = dx / L;
  const uy = dy / L;
  const mx = anti ? (x0 + x1) / 2 + 6 * ux : (x0 + x1) / 2;
  const my = anti ? (y0 + y1) / 2 + 6 * uy : (y0 + y1) / 2;
  const s = anti ? -1 : 1;
  polyline(c, [[mx - s * 7 * ux + 4 * uy, my - s * 7 * uy - 4 * ux], [mx, my], [mx - s * 7 * ux - 4 * uy, my - s * 7 * uy + 4 * ux]], theme.ink, 1.6);
}

function wave(c, x0, y0, x1, y1, theme, phase, amp = 4.2, n = 7) {
  const dx = x1 - x0;
  const dy = y1 - y0;
  const L = Math.hypot(dx, dy) || 1;
  const px = -dy / L;
  const py = dx / L;
  const pts = [];
  for (let i = 0; i <= 48; i++) {
    const t = i / 48;
    const a = amp * sin(2 * PI * n * t + phase);
    pts.push([x0 + dx * t + px * a, y0 + dy * t + py * a]);
  }
  polyline(c, pts, theme.ink, 1.5);
}

function spring(c, x0, y0, x1, y1, theme, phase) {
  const dx = x1 - x0;
  const dy = y1 - y0;
  const L = Math.hypot(dx, dy) || 1;
  const px = -dy / L;
  const py = dx / L;
  const pts = [];
  for (let i = 0; i <= 72; i++) {
    const t = i / 72;
    const a = 4.4 * sin(2 * PI * 9 * t + phase);
    pts.push([x0 + dx * t + px * a, y0 + dy * t + py * a]);
  }
  polyline(c, pts, theme.ink, 1.5);
}

function dash(c, x0, y0, x1, y1, theme) {
  polyline(c, [[x0, y0], [x1, y1]], theme.ink, 1.6, [5, 4]);
}

function leg(c, kind, x0, y0, x1, y1, theme, phase, anti = false) {
  if (kind === "fermion") arrow(c, x0, y0, x1, y1, theme, anti);
  else if (kind === "photon" || kind === "W" || kind === "Z") wave(c, x0, y0, x1, y1, theme, phase, kind === "photon" ? 4.2 : 3.4, kind === "photon" ? 7 : 9);
  else if (kind === "gluon") spring(c, x0, y0, x1, y1, theme, phase);
  else dash(c, x0, y0, x1, y1, theme);
}

function label(c, text, x, y, theme, size = 12, align = "center") {
  c.font = `${size}px ${SANS}`;
  c.fillStyle = theme.ink;
  c.textAlign = align;
  c.fillText(text, x, y);
}

function vertexDiagram(c, vertex, cx, cy, r, theme, phase, sample) {
  const n = vertex.legs.length;
  vertex.legs.forEach((lg, i) => {
    const a = -PI / 2 + (2 * PI * i) / n + (n === 3 ? PI / 6 : PI / 4);
    const x = cx + r * cos(a);
    const y = cy + r * sin(a);
    const kind = lg.kind;
    const anti = Boolean(lg.anti);
    if (kind === "fermion") {
      // Fermion flow: the particle arrow enters the vertex, the antiparticle arrow leaves it.
      if (anti) arrow(c, cx, cy, x, y, theme);
      else arrow(c, x, y, cx, cy, theme);
    } else leg(c, kind, cx, cy, x, y, theme, phase, false);
    if (sample !== false) {
      let name = lg.label;
      if (lg.kind === "fermion" && sample) {
        const [plain, anti] = Array.isArray(sample) ? sample : [sample, sample];
        name = lg.anti ? antiName(anti) : plain;
      }
      label(c, name, cx + (r + 16) * cos(a), cy + (r + 16) * sin(a) + 4, theme, sample ? 12 : 10);
    }
  });
  disc(c, cx, cy, 3.2, theme.strong);
}

function channelDiagram(c, kind, x, y, w, h, theme, phase, names) {
  const [x0, x1] = [x + 28, x + w - 28];
  const [yt, yb] = [y + 48, y + h - 16];
  const mx = (x0 + x1) / 2;
  const my = (yt + yb) / 2;
  const gap = min(36, 0.18 * (x1 - x0));
  if (kind === "s" || kind === "s-gamma" || kind === "s-Z") {
    arrow(c, x0, yt, mx - gap, my, theme);
    arrow(c, mx - gap, my, x0, yb, theme);
    if (kind === "s-Z") wave(c, mx - gap, my, mx + gap, my, theme, phase, 3.2, 8);
    else wave(c, mx - gap, my, mx + gap, my, theme, phase, 4.4, 8);
    arrow(c, mx + gap, my, x1, yt, theme);
    arrow(c, x1, yb, mx + gap, my, theme);
    disc(c, mx - gap, my, 2.6, theme.strong);
    disc(c, mx + gap, my, 2.6, theme.strong);
    label(c, kind === "s-Z" ? "Z" : "γ", mx, my - 12, theme, 12);
    if (kind === "s-gamma" || kind === "s-Z") {
      label(c, "e⁻", x0 - 4, yt - 6, theme, 11, "right");
      label(c, "e⁺", x0 - 4, yb + 12, theme, 11, "right");
      label(c, "μ⁻", x1 + 4, yt - 6, theme, 11, "left");
      label(c, "μ⁺", x1 + 4, yb + 12, theme, 11, "left");
    }
    if (kind === "s") {
      label(c, "e⁻", x0 - 4, yt - 6, theme, 11, "right");
      label(c, "e⁺", x0 - 4, yb + 12, theme, 11, "right");
      label(c, "e⁻", x1 + 4, yt - 6, theme, 11, "left");
      label(c, "e⁺", x1 + 4, yb + 12, theme, 11, "left");
    }
  } else if (kind === "t") {
    arrow(c, x0, yt, x1, yt, theme);
    arrow(c, x1, yb, x0, yb, theme);
    wave(c, mx, yt, mx, yb, theme, phase, 4.2, 8);
    disc(c, mx, yt, 2.6, theme.strong);
    disc(c, mx, yb, 2.6, theme.strong);
    label(c, "γ", mx + 12, my, theme, 12);
  } else if (kind === "u") {
    arrow(c, x0, yt, x1, yb, theme);
    arrow(c, x1, yt, x0, yb, theme);
    wave(c, mx, yt + 10, mx, yb - 10, theme, phase);
  } else if (kind === "compton-s" || kind === "compton-u") {
    arrow(c, x0, yb, mx - 22, my, theme);
    arrow(c, mx + 22, my, x1, yb, theme);
    polyline(c, [[mx - 22, my], [mx + 22, my]], theme.ink, 1.6);
    if (kind === "compton-s") {
      wave(c, x0, yt, mx - 22, my, theme, phase);
      wave(c, mx + 22, my, x1, yt, theme, phase);
    } else {
      wave(c, x0, yt, mx + 22, my, theme, phase);
      wave(c, mx - 22, my, x1, yt, theme, phase);
    }
    disc(c, mx - 22, my, 2.6, theme.strong);
    disc(c, mx + 22, my, 2.6, theme.strong);
    label(c, "e⁻", x0 - 4, yb + 12, theme, 11, "right");
    label(c, "e⁻", x1 + 4, yb + 12, theme, 11, "left");
    label(c, "γ", x0 - 4, yt - 4, theme, 11, "right");
    label(c, "γ", x1 + 4, yt - 4, theme, 11, "left");
    label(c, "e", mx, my + 14, theme, 11);
  } else if (kind === "loop") {
    wave(c, x0, my, mx - 24, my, theme, phase);
    c.beginPath();
    c.arc(mx, my, 24, 0, 2 * PI);
    c.strokeStyle = theme.ink;
    c.lineWidth = 1.5;
    c.stroke();
    wave(c, mx + 24, my, x1, my, theme, phase);
    disc(c, mx - 24, my, 2.6, theme.strong);
    disc(c, mx + 24, my, 2.6, theme.strong);
    label(c, "γ", x0 - 4, my - 8, theme, 12, "right");
    label(c, "e", mx, my + 4, theme, 12);
    label(c, "γ", x1 + 4, my - 8, theme, 12, "left");
  } else if (kind === "Wloop" || kind === "toploop") {
    const left = [mx - 26, my];
    const top = [mx + 18, my - 28];
    const bot = [mx + 18, my + 28];
    dash(c, x0, my, left[0], left[1], theme);
    if (kind === "Wloop") {
      wave(c, left[0], left[1], top[0], top[1], theme, phase, 3.2, 5);
      wave(c, top[0], top[1], bot[0], bot[1], theme, phase, 3.2, 5);
      wave(c, bot[0], bot[1], left[0], left[1], theme, phase, 3.2, 5);
    } else {
      arrow(c, left[0], left[1], top[0], top[1], theme);
      arrow(c, top[0], top[1], bot[0], bot[1], theme);
      arrow(c, bot[0], bot[1], left[0], left[1], theme);
    }
    wave(c, top[0], top[1], x1, yt, theme, phase);
    wave(c, bot[0], bot[1], x1, yb, theme, phase);
    disc(c, left[0], left[1], 2.6, theme.strong);
    disc(c, top[0], top[1], 2.6, theme.strong);
    disc(c, bot[0], bot[1], 2.6, theme.strong);
    label(c, "H", x0 - 4, my - 8, theme, 12, "right");
    label(c, kind === "Wloop" ? "W" : kind === "toploop" ? "t" : "e", mx + 2, my + 4, theme, 12);
    label(c, "γ", x1 + 4, yt - 4, theme, 12, "left");
    label(c, "γ", x1 + 4, yb + 10, theme, 12, "left");
  } else if (kind === "tree") {
    dash(c, x0, my, mx, my, theme);
    arrow(c, mx, my, x1, yt, theme);
    arrow(c, x1, yb, mx, my, theme);
    disc(c, mx, my, 2.6, theme.strong);
    label(c, "H", x0 - 2, my - 8, theme, 12, "right");
    label(c, "b", x1 + 4, yt - 2, theme, 12, "left");
    label(c, "b̄", x1 + 4, yb + 12, theme, 12, "left");
  } else if (kind === "vertex") {
    const a = [mx - 34, my];
    const mid = [mx, my];
    const b = [mx + 34, my];
    arrow(c, x0, my, a[0], a[1], theme);
    arrow(c, a[0], a[1], mid[0], mid[1], theme);
    arrow(c, mid[0], mid[1], b[0], b[1], theme);
    arrow(c, b[0], b[1], x1, my, theme);
    const arc = [];
    for (let i = 0; i <= 48; i++) {
      const u = i / 48;
      const x = a[0] + (b[0] - a[0]) * u;
      const y = my - 28 * sin(PI * u);
      const dx = b[0] - a[0];
      const dy = -28 * PI * cos(PI * u);
      const L = Math.hypot(dx, dy) || 1;
      const amp = 3.2 * sin(2 * PI * 6 * u + phase);
      arc.push([x - (dy / L) * amp, y + (dx / L) * amp]);
    }
    polyline(c, arc, theme.ink, 1.5);
    wave(c, mid[0], mid[1], mid[0], yt, theme, phase);
    disc(c, a[0], a[1], 2.6, theme.strong);
    disc(c, mid[0], mid[1], 2.6, theme.strong);
    disc(c, b[0], b[1], 2.6, theme.strong);
    label(c, "e⁻", x0 - 4, my - 8, theme, 12, "right");
    label(c, "e⁻", x1 + 4, my - 8, theme, 12, "left");
    label(c, "γ", mx + 10, yt + 4, theme, 12, "left");
  } else if (kind === "s-qq") {
    arrow(c, x0, yt, mx - gap, my, theme);
    arrow(c, mx - gap, my, x0, yb, theme);
    wave(c, mx - gap, my, mx + gap, my, theme, phase, 4.4, 8);
    arrow(c, mx + gap, my, x1, yt, theme);
    arrow(c, x1, yb, mx + gap, my, theme);
    disc(c, mx - gap, my, 2.6, theme.strong);
    disc(c, mx + gap, my, 2.6, theme.strong);
    label(c, "γ", mx, my - 12, theme, 12);
    label(c, "e⁻", x0 - 4, yt - 6, theme, 11, "right");
    label(c, "e⁺", x0 - 4, yb + 12, theme, 11, "right");
    label(c, "q", x1 + 4, yt - 6, theme, 11, "left");
    label(c, "q̄", x1 + 4, yb + 12, theme, 11, "left");
  }
  c.font = `11px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  (names ?? []).forEach((n, i) => c.fillText(n, x + 8, y + 14 + i * 12));
}

function drawParticles(c, state) {
  const { frame, params, w, theme } = state;
  const box = inset(state);
  const pad = 12;
  const left = w * 0.56;
  const cols = 4;
  const rows = 5;
  const cw = (left - 2 * pad) / cols;
  const ch = (box.bottom - box.top - 22) / rows;
  const selected = params.particle;
  const sector = SECTORS.find((s) => s.id === params.sector);
  PARTICLES.forEach((p, i) => {
    const col = i % cols;
    const row = Math.floor(i / cols);
    const x = pad + col * cw;
    const y = box.top + 18 + row * ch;
    const on = p.id === selected;
    const lit = sector.fields.includes(p.id);
    c.fillStyle = on ? theme.well : theme.paper;
    c.strokeStyle = on ? theme.strong : lit ? theme.ink : theme.line;
    c.lineWidth = on ? 1.8 : 1;
    c.beginPath();
    c.rect(x + 3, y + 3, cw - 8, ch - 8);
    c.fill();
    c.stroke();
    c.font = `${on ? "600 " : ""}15px ${SERIF}`;
    c.fillStyle = lit ? theme.ink : theme.soft;
    c.textAlign = "center";
    c.fillText(p.name, x + cw / 2, y + ch / 2);
    c.font = `10px ${SANS}`;
    c.fillStyle = theme.soft;
    c.fillText(chargeText(p.Q), x + cw / 2, y + ch / 2 + 14);
  });
  const p = frame.particle;
  const x = left + 8;
  c.fillStyle = theme.ink;
  c.font = `600 18px ${SERIF}`;
  c.textAlign = "left";
  c.fillText(p.name, x, box.top + 28);
  c.font = `12px ${SANS}`;
  const rowsT = [
    ["mass", massText(p.mass, p)],
    ["spin", String(p.spin)],
    ["Q", chargeText(p.Q)],
    ["T₃ (L)", p.family === "higgs" ? "unbroken doublet −1/2" : t3Text(p.T3)],
    ["Y_L", p.family === "higgs" ? "unbroken doublet 1" : frac(p.YL)],
    ["Y_R", p.kind === "neutrino" ? "none" : p.family === "higgs" ? "unbroken doublet 1" : frac(p.YR)],
    ["colour", p.colour],
    ["B, L", `${frac(p.B)}, ${p.L}`],
  ];
  rowsT.forEach(([k, v], i) => {
    c.fillStyle = theme.soft;
    c.fillText(k, x, box.top + 50 + i * 16);
    c.fillStyle = theme.ink;
    c.fillText(v, x + 62, box.top + 50 + i * 16);
  });
  c.font = `12px ${SANS}`;
  wrap(c, sector.words, x, box.top + 50 + rowsT.length * 16 + 14, w - x - 12, 15, theme);
  c.fillStyle = theme.ink;
  c.font = `12px ${SERIF}`;
  wrap(c, sector.latex, x, Math.min(box.bottom - 36, box.top + 50 + rowsT.length * 16 + 78), w - x - 12, 15, theme, theme.ink);
}

function wrap(c, text, x, y, width, leading, theme, fill = theme.soft) {
  const words = text.split(" ");
  let line = "";
  let yy = y;
  c.fillStyle = fill;
  c.textAlign = "left";
  for (const word of words) {
    const next = line ? `${line} ${word}` : word;
    if (c.measureText(next).width > width && line) {
      c.fillText(line, x, yy);
      line = word;
      yy += leading;
    } else line = next;
  }
  if (line) c.fillText(line, x, yy);
}

function drawVertices(c, state) {
  const { frame, params, w, theme, t } = state;
  const box = inset(state);
  const phase = 2 * PI * t;
  const cols = w > 520 ? 5 : 4;
  const n = VERTICES.length;
  const rows = Math.ceil(n / cols);
  const gw = w * 0.46;
  const cw = gw / cols;
  const ch = (box.bottom - box.top - 28) / rows;
  VERTICES.forEach((v, i) => {
    const col = i % cols;
    const row = Math.floor(i / cols);
    const x = 6 + col * cw;
    const y = box.top + 22 + row * ch;
    const on = v.id === params.vertex;
    c.strokeStyle = on ? theme.strong : theme.line;
    c.lineWidth = on ? 1.6 : 1;
    c.strokeRect(x + 2, y + 2, cw - 6, ch - 6);
    vertexDiagram(c, v, x + cw / 2, y + ch / 2 - 6, min(cw, ch) * 0.26, theme, phase, false);
    c.font = `9px ${SANS}`;
    c.fillStyle = on ? theme.ink : theme.soft;
    c.textAlign = "center";
    c.fillText(v.name, x + cw / 2, y + ch - 8);
  });
  const v = frame.vertex;
  const x = gw + 10;
  const pair = frame.check.pair?.map((id) => particleOf(id)?.name);
  vertexDiagram(c, v, x + (w - gw) / 2 - 6, box.top + 70, 46, theme, phase, pair ?? particleOf(params.particle)?.name);
  c.textAlign = "left";
  c.font = `600 14px ${SANS}`;
  c.fillStyle = theme.ink;
  c.fillText(v.name, x, box.top + 132);
  c.font = `12px ${SANS}`;
  const lines = [
    v.factor,
    v.lorentz,
    `coupling ≈ ${v.coupling({ sample: frame.check.pair?.[0] ?? params.particle }).toPrecision(4)}`,
    frame.check.T3 == null
      ? `Q ${fmt0(frame.check.Q)}    B ${fmt0(frame.check.B)}    L ${fmt0(frame.check.L)}    T₃ not used`
      : `Q ${fmt0(frame.check.Q)}    T₃ ${fmt0(frame.check.T3)}    B ${fmt0(frame.check.B)}    L ${fmt0(frame.check.L)}`,
    frame.check.ok ? (frame.check.T3 == null ? "Q, B and L conserved" : "charges conserved") : "charge mismatch",
    `colour: ${frame.check.colour}`,
  ];
  lines.forEach((s, i) => {
    c.fillStyle = i === 4 ? theme.ink : theme.soft;
    wrap(c, s, x, box.top + 150 + i * 28, w - x - 10, 14, theme);
  });
}

const fmt0 = (v) => (abs(v) < 1e-12 ? "0" : v.toFixed(3));

function drawProcesses(c, state) {
  const { frame, w, theme, t } = state;
  const box = inset(state);
  const phase = 2 * PI * t;
  const r = frame.result;
  const chans = r.channels ?? [];
  const leftW = w * 0.56;
  const top = box.top + 18;
  const boxH = Math.max(90, (box.bottom - top) * 0.48);
  const dw = Math.min(220, (leftW - 16) / max(chans.length, 1));
  chans.forEach((ch, i) => {
    const x = 10 + i * dw;
    c.strokeStyle = theme.line;
    c.lineWidth = 1;
    c.strokeRect(x, top, dw - 10, boxH);
    channelDiagram(c, ch.id, x, top, dw - 10, boxH, theme, phase, [ch.name, ch.note ?? ""]);
  });
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.ink;
  c.textAlign = "left";
  (r.steps ?? []).forEach((s, i) => wrap(c, s, 12, top + boxH + 18 + i * 26, leftW - 20, 14, theme, theme.ink));
  chart(c, { ...state, w: w - leftW, h: box.bottom - box.top - 16, ox: leftW, oy: box.top + 16 });
}

function flyAt(fly, t) {
  if (!fly) return null;
  const u = Math.min(1, Math.max(0, (t - fly.t0) / (fly.until - fly.t0 || 1)));
  const s = fly.mode === "bounce" ? u + 0.28 * Math.sin(u * PI) : u * u * (3 - 2 * u);
  return { x: fly.x0 + (fly.x1 - fly.x0) * Math.min(s, 1.15), y: fly.y0 + (fly.y1 - fly.y0) * u, kind: fly.kind };
}

function drawOpen(c, v, leg, theme, phase) {
  const tipX = v.x + 36 * Math.cos(leg.ang);
  const tipY = v.y + 36 * Math.sin(leg.ang);
  if (leg.kind === "fermion") {
    if (leg.flow === "in") arrow(c, tipX, tipY, v.x, v.y, theme);
    else arrow(c, v.x, v.y, tipX, tipY, theme);
  } else if (leg.kind === "gluon") spring(c, v.x, v.y, tipX, tipY, theme, phase);
  else if (leg.kind === "higgs") dash(c, v.x, v.y, tipX, tipY, theme);
  else wave(c, v.x, v.y, tipX, tipY, theme, phase);
}

function drawSandbox(c, state) {
  const { frame, w, theme, t } = state;
  const box = inset(state);
  const phase = 2 * PI * t;
  const left = 10;
  const right = Math.max(left + 180, w * 0.62);
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(left, box.top + 18, right - left, box.tray - box.top - 26);
  c.font = `11px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.fillText("time →", right - 58, box.top + 34);
  c.fillText("space", left + 8, box.top + 34);
  const skip = frame.drag?.from === "canvas" ? frame.drag.id : null;
  const seen = new Map();
  for (const link of frame.diagram.links) {
    const A = frame.diagram.placed.find((v) => v.id === link.a);
    const B = frame.diagram.placed.find((v) => v.id === link.b);
    if (!A || !B) continue;
    const pair = [link.a, link.b].sort().join(":");
    const n = seen.get(pair) ?? 0;
    seen.set(pair, n + 1);
    const bend = n === 0 ? 0 : 18 * (n % 2 === 0 ? 1 : -1);
    if (bend) {
      const mx = (A.x + B.x) / 2 - bend * Math.sign(B.y - A.y || 1);
      const my = (A.y + B.y) / 2 + bend;
      c.beginPath?.();
      c.moveTo(A.x, A.y);
      c.quadraticCurveTo(mx, my, B.x, B.y);
      c.strokeStyle = theme.ink;
      c.stroke();
      continue;
    }
    if (link.kind === "fermion") {
      const fromOut = legsOf(A, frame.diagram).find((l) => l.id === link.aleg)?.flow === "out" ? A : B;
      const toIn = fromOut === A ? B : A;
      arrow(c, fromOut.x, fromOut.y, toIn.x, toIn.y, theme);
    } else if (link.kind === "gluon") spring(c, A.x, A.y, B.x, B.y, theme, phase);
    else if (link.kind === "higgs") dash(c, A.x, A.y, B.x, B.y, theme);
    else wave(c, A.x, A.y, B.x, B.y, theme, phase);
  }
  for (const v of frame.diagram.placed) {
    if (v.id === skip) continue;
    for (const leg of legsOf(v, frame.diagram)) {
      const open = !frame.diagram.links.some((l) => (l.a === v.id && l.aleg === leg.id) || (l.b === v.id && l.bleg === leg.id));
      if (open) drawOpen(c, v, leg, theme, phase);
    }
    disc(c, v.x, v.y, 7, frame.pick === v.id ? theme.well : theme.paper, theme.ink, 1.4);
    label(c, trayOf(v.kind).name, v.x, v.y - 16, theme, 11);
  }
  const ghost = frame.drag ?? flyAt(frame.fly, frame.t);
  if (ghost) {
    const trial = { id: frame.drag?.id ?? "fly", kind: ghost.kind, x: ghost.x, y: ghost.y };
    for (const leg of legsOf(trial, { placed: [trial], links: [] })) drawOpen(c, trial, leg, theme, phase);
    disc(c, ghost.x, ghost.y, 8, theme.well, theme.strong, 1.5);
  }
  if (frame.magnet?.ok) {
    const at = frame.magnet.join.other;
    disc(c, at.x, at.y, 9, null, theme.strong, 1.4);
    polyline(c, [[frame.drag.x, frame.drag.y], [at.x, at.y]], theme.strong, 1, [3, 3]);
  } else if (frame.magnet && !frame.magnet.ok) {
    const at = frame.magnet.join.other;
    disc(c, at.x, at.y, 9, null, theme.soft, 1.2);
  }
  traySlots(w, box).forEach((v) => {
    c.strokeStyle = theme.line;
    c.strokeRect(v.x, v.y, v.w, v.h);
    c.fillStyle = theme.ink;
    c.font = `10px ${SANS}`;
    c.textAlign = "center";
    c.fillText(v.name, v.x + v.w / 2, v.y + 18);
  });
  const r = frame.readout;
  const x = right + 10;
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  c.font = `600 13px ${SANS}`;
  c.fillText("Diagram", x, box.top + 22);
  c.font = `12px ${SANS}`;
  const lines = [
    frame.note || "Drag a vertex from the tray onto spacetime.",
    `Vertices ${r.vertices}, propagators ${r.internal}`,
    `Loops L = I − V + C = ${r.loops}`,
    `Drawing ${r.channel}`,
    `Coupling order ${r.order}`,
    `External ${r.external.length}: ${r.incoming.length} left, ${r.outgoing.length} right, ${r.unassigned.length} unassigned`,
    r.conserved ? "Q, B and L conserved at each vertex" : "A conservation check failed",
    `Colour: ${r.colour}`,
    r.amplitude,
  ];
  lines.forEach((s, i) => wrap(c, s, x, box.top + 42 + i * 18, w - x - 10, 14, theme, i === 0 ? theme.ink : theme.soft));
}

function draw(c, state) {
  const { w, h, theme, params } = state;
  const box = inset(state);
  c.fillStyle = theme.paper;
  c.fillRect(0, 0, w, h);
  if (params.view === "particles") drawParticles(c, state);
  else if (params.view === "vertices") drawVertices(c, state);
  else if (params.view === "sandbox") drawSandbox(c, state);
  else drawProcesses(c, state);
  c.font = `11px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  const title = params.view === "particles" ? "Standard Model particles and Lagrangian sectors"
    : params.view === "vertices" ? "Standard Model vertices"
      : params.view === "sandbox" ? "Feynman diagram sandbox"
        : processOf(params.process).name;
  c.fillText(title, 12, box.top + 12);
}

function chart(c, { frame, params, w, h, theme, ox = 0, oy = 0 }) {
  c.save?.();
  if (ox || oy) c.translate(ox, oy);
  c.fillStyle = theme.paper;
  c.fillRect(0, 0, w, h);
  const r = frame.result;
  const loop = ["vacuum", "schwinger", "hgg"].includes(params.process) && params.view === "processes";
  const againstEnergy = params.view === "processes" && ["hadrons", "hbb", "mumu"].includes(params.process);
  const series = params.view !== "processes" || againstEnergy ? r.curveS : r.curveA;
  const xName = loop ? "Feynman parameter x"
    : params.process === "hadrons" || params.process === "mumu" ? "√s (GeV)"
      : params.process === "hbb" ? "m_H (GeV)"
        : params.view === "processes" && (scatter(params) || params.process === "compton") ? "θ (degrees)"
          : "x";
  const yName = loop ? "integrand"
    : params.process === "hadrons" ? "R"
      : params.process === "mumu" ? "σ (pb)"
      : params.process === "hbb" ? "Γ (MeV)"
        : "dσ/dΩ (pb/sr)";
  if (!series?.length) {
    label(c, params.view === "processes" ? "" : "Open Processes for the live curves.", w / 2, h / 2, theme, 13);
    c.restore?.();
    return;
  }
  const pad = { l: 48, r: 16, t: 18, b: 36 };
  const x0 = pad.l;
  const y0 = pad.t;
  const cw = w - pad.l - pad.r;
  const ch = h - pad.t - pad.b;
  const xs = series.map((p) => p[0]);
  const ys = series.map((p) => p[1]).filter((v) => Number.isFinite(v));
  const xmin = Math.min(...xs);
  const xmax = Math.max(...xs);
  let ymin = Math.min(0, ...ys);
  let ymax = Math.max(...ys, 1e-12);
  if (ymax - ymin < 1e-15) ymax = ymin + 1;
  const X = (v) => x0 + ((v - xmin) / (xmax - xmin || 1)) * cw;
  const Y = (v) => y0 + ch - ((v - ymin) / (ymax - ymin)) * ch;
  axes(c, theme, [x0, y0, cw, ch], {
    bottom: { at: X, ticks: even(xmin, xmax), name: xName },
    left: { at: Y, ticks: even(ymin, ymax), name: yName },
  });
  polyline(c, series.filter((p) => Number.isFinite(p[1])).map(([x, y]) => [X(x), Y(y)]), theme.strong, 1.8);
  if (params.view === "processes" && params.process === "mumu") {
    polyline(c, [[X(params.energy), y0], [X(params.energy), y0 + ch]], theme.soft, 1, [3, 3]);
  } else if (params.view === "processes" && scatter(params) && params.process !== "hadrons" && r.theta != null) {
    const th = (r.theta * 180) / PI;
    polyline(c, [[X(th), y0], [X(th), y0 + ch]], theme.soft, 1, [3, 3]);
  }
  legend(c, theme, [[loop ? "integrand" : "curve", theme.strong]], [x0, 12, cw]);
  c.restore?.();
}

function pick(at, state, view) {
  const { w, params } = state;
  const box = inset(state);
  if (params.view === "sandbox") {
    view.act("down", at.x, at.y, box);
    return;
  }
  if (params.view === "particles") {
    const pad = 12;
    const left = w * 0.56;
    const cols = 4;
    const rows = 5;
    const cw = (left - 2 * pad) / cols;
    const ch = (box.bottom - box.top - 22) / rows;
    const col = Math.floor((at.x - pad) / cw);
    const row = Math.floor((at.y - box.top - 18) / ch);
    const i = row * cols + col;
    if (i >= 0 && i < PARTICLES.length && col >= 0 && col < cols && row >= 0) view.set({ particle: PARTICLES[i].id });
  } else if (params.view === "vertices") {
    const cols = w > 520 ? 5 : 4;
    const gw = w * 0.46;
    const cw = gw / cols;
    const rows = Math.ceil(VERTICES.length / cols);
    const ch = (box.bottom - box.top - 28) / rows;
    const col = Math.floor((at.x - 6) / cw);
    const row = Math.floor((at.y - box.top - 22) / ch);
    const i = row * cols + col;
    if (i >= 0 && i < VERTICES.length && at.x < gw) view.set({ vertex: VERTICES[i].id });
  }
}

const hand = {
  down: pick,
  move: (at, state, view) => { if (state.params.view === "sandbox") view.act("move", at.x, at.y); },
  up: (at, state, view) => { if (state.params.view === "sandbox") view.act("up", at.x, at.y, inset(state)); },
  key: (name, state, view) => {
    if (state.params.view !== "sandbox") return false;
    if (name === "Backspace" || name === "Delete") view.act("remove");
    else return false;
  },
  scroll: "free",
};

export default define({
  name: "standard-model",
  title: "Standard Model Feynman diagrams",
  tab: "Standard Model",
  line: "Every Standard Model particle, vertex and amplitude, drawn live as diagrams.",
  shape: "desk",
  modes: "view",
  thumb: { from: 0, to: 1, seconds: 6, width: 640, params: { view: "vertices", vertex: "ffg" } },
  groups: [["view", "View"], ["inspect", "Inspect"], ["process", "Process"]],
  params: {
    view: choice("View", VIEWS, "particles", { group: "view" }),
    particle: choice("Particle", PARTICLE_CHOICES, "e", { group: "inspect", when: (p) => p.view === "particles" || p.view === "vertices" }),
    start: choice("Sandbox start", [["mumu", "e⁺e⁻ → μ⁺μ⁻"], ["compton", "Compton"], ["hzz", "H → ZZ*"], ["empty", "Empty"]], "mumu", { group: "view", when: onSandbox }),
    sector: choice("Lagrangian sector", SECTOR_CHOICES, "qed", { group: "inspect", when: onParticles }),
    vertex: choice("Vertex", VERTEX_CHOICES, "ffg", { group: "inspect", when: onVertices }),
    process: choice("Process", PROCESS_CHOICES, "mumu", { group: "process", when: onProcesses }),
    energy: range("Energy", [0.001, 200, 0.001], 91.2, {
      group: "process", when: onProcesses,
      text: (v, p) => (p.process === "compton" ? `${(1000 * v).toPrecision(3)} MeV photon` : p.process === "hgg" || p.process === "hbb" ? "on the Higgs" : `${v.toFixed(1)} GeV`),
      off: ({ process }) => process === "hgg" || process === "hbb" || process === "schwinger" || process === "vacuum",
      limits: ({ process }) => (process === "compton" ? [0.001, 0.2] : process === "hadrons" ? [1, 200] : [10, 200]),
    }),
    angle: range("Scattering angle θ", [8, 172, 1], 90, {
      group: "process", when: (p) => onProcesses(p) && scatter(p), text: (v) => `${Math.round(v)}°`,
    }),
    scale: range("q² / mₑ²", [-20, 3.5, 0.1], -1, {
      group: "process", when: (p) => onProcesses(p) && p.process === "vacuum", text: (v) => v.toFixed(1),
    }),
  },
  clock: { unit: "cycles", step: 0.05, pace: () => 0.35 },
  still: 0.15,
  backends: ["js"],
  simulate: (params) => new Model(params),
  readings: ({ result, particle, check }) => ({
    mass: particle.mass, Q: particle.Q, T3: particle.T3, sigma: result.sigma ?? 0, dsig: result.dsig ?? 0,
    numeric: result.numeric ?? 0, analytic: typeof result.analytic === "number" ? result.analytic : 0,
    conserved: check.ok ? 1 : 0,
  }),
  pictures: {
    stage: canvas(draw, {
      label: "Standard Model particles, vertices as Feynman diagrams, or a process with its diagrams and the calculation.",
      hand,
    }),
    chart: canvas(chart, { label: "Angular distribution, R-ratio, or the live Feynman-parameter integrand." }),
  },
  words: [
    "The Standard Model is a quantum field theory of seventeen particles. A Feynman diagram is a term in the expansion of an amplitude: internal lines are propagators, external lines are the incoming and outgoing particles, and every meeting of lines is a vertex from the Lagrangian.",
    STORY,
    "Move the energy through the Z pole, open a quark threshold in the R-ratio, or watch the one-loop integrand of vacuum polarisation and of H → γγ. In Sandbox, drag vertices onto spacetime: matching legs snap, forbidden ones bounce, and the drawing is labelled as a schematic of s- or t-like layout.",
  ],
  tell: (frame, params) => {
    const { particle, vertex, sector, result, check } = frame;
    if (params.view === "particles") {
      return {
        story: `${particle.name} has mass ${massText(particle.mass, particle)}, charge ${chargeText(particle.Q)} and spin ${particle.spin}. ${particle.family === "higgs" ? "T₃ = −1/2 and Y = 1 are the quantum numbers of the unbroken Higgs doublet, not of the physical H after breaking." : gellMannNishijima(particle) || particle.family === "gauge" ? "Q = T₃ + Y/2 holds for this field." : ""} The ${sector.name} sector is highlighted.`,
        figure: [massText(particle.mass, particle), `mass of ${particle.name}`],
        key: "Press a particle. Boxes in ink belong to the chosen Lagrangian sector.",
        rows: [
          ["Q, T₃, Y_L", particle.family === "higgs" ? `${chargeText(particle.Q)}, unbroken doublet ${t3Text(particle.T3)}, ${particle.YL}` : `${chargeText(particle.Q)}, ${t3Text(particle.T3)}, ${particle.YL}`],
          ["Colour, spin", `${particle.colour}, ${particle.spin}`],
          ["sin²θ_W on-shell", SW2.toFixed(5)],
          ["v", `${VEV.toFixed(2)} GeV`],
        ],
      };
    }
    if (params.view === "vertices") {
      return {
        story: `${vertex.name}: ${vertex.factor}. ${vertex.words}`,
        figure: [vertex.coupling({ sample: frame.check.pair?.[0] ?? params.particle }).toPrecision(4), "numerical coupling of this vertex"],
        key: "Fermions are straight lines with arrows, photons and W/Z are waves, gluons are springs, the Higgs is dashed.",
        rows: [
          ["Lorentz / Dirac / colour", vertex.lorentz],
          ["Conservation", !check.ok ? "mismatch" : check.T3 == null
            ? `Q ${fmt0(check.Q)},  T₃ not used,  B ${fmt0(check.B)},  L ${fmt0(check.L)}`
            : `Q ${fmt0(check.Q)},  T₃ ${fmt0(check.T3)},  B ${fmt0(check.B)},  L ${fmt0(check.L)}`],
          ["Colour", check.colour],
          ["g, e, sin θ_W", `${G.toFixed(4)}, ${E.toFixed(4)}, ${SW.toFixed(4)}`],
        ],
      };
    }
    if (params.view === "sandbox") {
      const r = frame.readout;
      return {
        story: frame.note || `The diagram has ${r.vertices} vertices, ${r.external.length} external legs and ${r.loops} loops, at order ${r.order}. The ${r.channel} label is a drawing schematic, not a Mandelstam assignment.`,
        figure: [String(r.loops), "loops, L = I − V + C"],
        key: "Drag a vertex from the tray onto spacetime. A matching free leg snaps; a forbidden one bounces off. Drag a placed vertex to rearrange the drawing, or back to the tray to remove it.",
        rows: [
          ["Drawing", `${r.channel}; Mandelstam s, t or u needs assigned external momenta`],
          ["Coupling order", r.order],
          ["External legs", `${r.external.join(", ") || "none"}; left ${r.incoming.length}, right ${r.outgoing.length}, unassigned ${r.unassigned.length}`],
          ["Conservation", r.conserved ? "Q, B and L hold at each vertex" : "mismatch"],
          ["Amplitude", r.amplitude],
        ],
      };
    }
    const fig = params.process === "hgg" ? [(result.width * 1e6).toPrecision(4), "keV, Γ(H → γγ) at one loop"]
      : params.process === "hbb" ? [(result.sigma * 1e3).toPrecision(4), "MeV, Γ(H → b b̄) at tree level"]
        : params.process === "schwinger" ? [result.numeric.toPrecision(6), "aₑ from the Feynman-parameter integral"]
          : params.process === "vacuum" ? [result.sigma.toPrecision(5), "Π̂₂(q²), on-shell"]
            : params.process === "hadrons" ? [result.R.toPrecision(4), "R = σ_had / σ_μμ"]
              : [(result.sigma ?? 0).toPrecision(5), "pb, integrated cross section"];
    return {
      story: result.steps?.[0] ?? "",
      figure: fig,
      key: ["vacuum", "schwinger", "hgg"].includes(params.process) ? "The chart is the live Feynman-parameter integrand."
        : params.process === "hadrons" ? "The chart is the γ/Z R-ratio against √s. The photon-only curve stays near 4."
          : params.process === "hbb" ? "The chart is Γ(H → b b̄) against the Higgs mass."
            : params.process === "mumu" ? "The chart is σ against √s, with the Z peak."
              : "The chart is dσ/dΩ(θ). The dashed line is the chosen angle.",
      rows: (result.steps ?? []).slice(1).map((s, i) => [`Step ${i + 2}`, s]),
    };
  },
  notes: [
    ["What is computed", "The seventeen particles of the Standard Model with PDG 2024 central masses; the interaction vertices of QED, QCD, the electroweak charged and neutral currents, gauge self-couplings, Yukawa couplings and the Higgs potential; and, for a handful of flagship processes, the tree-level or one-loop amplitude, the spin-averaged |M|² in Mandelstam variables, a Gauss–Legendre phase-space integral, and the leftover Feynman-parameter integrals of the one-loop diagrams."],
    ["Units and couplings", `ħ = c = 1 and energies are in GeV. α = 1/137.035999177, α_s(m_Z) = 0.1180, G_F = 1.1663788×10⁻⁵ GeV⁻². The weak angle is the on-shell one, sin²θ_W = 1 − m_W²/m_Z² = ${SW2.toFixed(5)}, with m_W = ${MW} GeV and m_Z = ${MZ} GeV. Cross sections are in picobarn, using (ħc)² = 0.3893793721 GeV² mb.`],
    ["Feynman rules", "A fermion of charge Q has vertex −i e Q γ^μ. With D_μ = ∂_μ − i g_s T^a G^a_μ the quark–gluon vertex is +i g_s γ^μ T^a. The charged current is left-handed. The Z coupling uses sin²θ_eff. Higgs couplings are m_f/v, 2 m_W²/v and 2 m_Z²/v."],
    ["Processes", "e⁺e⁻ → μ⁺μ⁻ includes γ/Z interference and the Z width. The Z coupling uses √2 G_F m_Z² and sin²θ_eff = 0.2315. Photons radiated by the beams are left out. Bhabha scattering has γ and Z in s and t, with the forward peak cut at |cos θ| < 0.95. Compton scattering is the Klein–Nishina formula. The R-ratio sums the γ/Z quark rates over the muon rate, with 1 + α_s/π; the photon-only ratio stays near 4. H → γγ is the one-loop amplitude of Djouadi. H → b b̄ uses m_b(m_H) = 2.8 GeV and a QCD factor 1.24. Vacuum polarisation is Peskin’s Π̂₂(q²). Schwinger’s aₑ is α/(2π)."],
    ["Checks", "Away from the Z, σ(e⁺e⁻ → μ⁺μ⁻) meets 4π α² / 3s. The Z-pole cross section is of order 2 nb. Bhabha at 90° is 2.25 α²/s. Klein–Nishina meets Thomson as k → 0. The H → γγ width is 9.23 keV with W, t and b loops, and the Feynman-parameter form of A_{1/2} matches the analytic loop function. Schwinger’s integral returns α/(2π). Vacuum polarisation meets the Uehling limit −(α/15π) q²/m². Gauge and Yukawa vertices conserve Q, B and L. T₃ is checked only where it is still a charge of the unbroken theory: the physical Higgs is not assigned a conserved T₃."],
    ["Sandbox", "Drag a listed vertex from the tray onto spacetime, with time to the right. A compatible free leg snaps and draws the propagator; an incompatible one bounces off with the reason, such as a photon beside a gluon or a quark line beside a lepton. Each leg joins at most one propagator. Two QED vertices side by side or stacked are labelled as a drawing schematic of s-like or t-like layout; a Mandelstam channel needs assigned external momenta. The readout counts every open leg, loops by L = I − V + C, the coupling order, and the symbolic amplitude."],
    ["Where it stops being right", "Tree-level amplitudes, plus one-loop QED vacuum polarisation, the Schwinger vertex, and the leading H → γγ loops. No parton showers, no hadronisation, no neutrino masses, and no photons radiated by the beams. The R-ratio leaves out the resonances below 3 GeV. The sandbox checks listed couplings, W charge and fermion flow; it does not evaluate the assembled amplitude as a number. W and Z propagators are written in Feynman gauge."],
    ["Where to read more", "Particle Data Group, Review of Particle Physics (2024). M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory. A. Djouadi, Physics Reports 457, 1 (2008), for H → γγ."],
  ],
  buttons: [
    { label: "Clear", act: "clear", when: onSandbox },
  ],
  presets: {
    "The electron": { view: "particles", particle: "e", sector: "qed" },
    "A charged-current vertex": { view: "vertices", vertex: "ffW", particle: "e" },
    "On the Z pole": { view: "processes", process: "mumu", energy: 91.2, angle: 90 },
    "H → γγ": { view: "processes", process: "hgg" },
    "Schwinger’s aₑ": { view: "processes", process: "schwinger" },
  },
});
