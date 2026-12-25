// A sandbox of Standard Model vertices: which legs may join, what a diagram is made of, and how s-channel and t-channel follow from where the vertices stand.
// Time runs to the right. A fermion leg carries the direction of fermion flow: "in" enters the vertex, "out" leaves it.

export const SNAP = 32;
export const LEG = 22;
export const JOIN = 52;

const FERMION = {
  ffg: [
    { id: "in", kind: "fermion", flow: "in", field: "f", charge: "Q" },
    { id: "out", kind: "fermion", flow: "out", field: "f", charge: "Q" },
    { id: "boson", kind: "photon", field: "gamma" },
  ],
  qqg: [
    { id: "in", kind: "fermion", flow: "in", field: "q", charge: "Q", colour: true },
    { id: "out", kind: "fermion", flow: "out", field: "q", charge: "Q", colour: true },
    { id: "boson", kind: "gluon", field: "g" },
  ],
  ffW: [
    { id: "in", kind: "fermion", flow: "in", field: "f", charge: "weak" },
    { id: "out", kind: "fermion", flow: "out", field: "fprime", charge: "weak" },
    { id: "boson", kind: "W", field: "W" },
  ],
  ffZ: [
    { id: "in", kind: "fermion", flow: "in", field: "f", charge: "Z" },
    { id: "out", kind: "fermion", flow: "out", field: "f", charge: "Z" },
    { id: "boson", kind: "Z", field: "Z" },
  ],
  ffH: [
    { id: "in", kind: "fermion", flow: "in", field: "f", charge: "mass" },
    { id: "out", kind: "fermion", flow: "out", field: "f", charge: "mass" },
    { id: "boson", kind: "higgs", field: "H" },
  ],
};

const OPEN = {
  in: Math.PI,
  out: 0,
  boson: -Math.PI / 2,
  wp: Math.PI,
  wm: 0,
  h: -Math.PI / 2,
  z1: Math.PI,
  z2: 0,
};

export const TRAY = [
  { id: "ffg", name: "f f̄ γ", legs: FERMION.ffg, coupling: "e", factor: "−i e Q γ^μ", Q: 0, T3: 0, B: 0, L: 0, colour: "singlet" },
  { id: "qqg", name: "q q̄ g", legs: FERMION.qqg, coupling: "gs", factor: "+i g_s γ^μ T^a", Q: 0, T3: 0, B: 0, L: 0, colour: "octet" },
  { id: "ggg", name: "g g g", legs: [0, 1, 2].map((i) => ({ id: `g${i}`, kind: "gluon", field: "g" })), coupling: "gs", factor: "g_s f^{abc}", Q: 0, T3: 0, B: 0, L: 0, colour: "singlet" },
  { id: "ffW", name: "f f̄′ W", legs: FERMION.ffW, coupling: "g", factor: "−i (g/√2) γ^μ P_L", Q: 0, T3: 0, B: 0, L: 0, colour: "singlet" },
  { id: "ffZ", name: "f f̄ Z", legs: FERMION.ffZ, coupling: "g", factor: "−i (g/c_W) γ^μ (g_V − g_A γ⁵)", Q: 0, T3: 0, B: 0, L: 0, colour: "singlet" },
  { id: "ffH", name: "f f̄ H", legs: FERMION.ffH, coupling: "y", factor: "−i m_f / v", Q: 0, T3: null, B: 0, L: 0, colour: "singlet" },
  { id: "WWH", name: "W W H", legs: [{ id: "wp", kind: "W", field: "W", charge: 1 }, { id: "wm", kind: "W", field: "W", charge: -1 }, { id: "h", kind: "higgs", field: "H" }], coupling: "g", factor: "2 i m_W² / v", Q: 0, T3: null, B: 0, L: 0, colour: "singlet" },
  { id: "ZZH", name: "Z Z H", legs: [{ id: "z1", kind: "Z", field: "Z" }, { id: "z2", kind: "Z", field: "Z" }, { id: "h", kind: "higgs", field: "H" }], coupling: "v", factor: "2 i m_Z² / v", Q: 0, T3: null, B: 0, L: 0, colour: "singlet" },
  { id: "HHH", name: "H H H", legs: [0, 1, 2].map((i) => ({ id: `h${i}`, kind: "higgs", field: "H" })), coupling: "lam", factor: "−3 i m_H² / v", Q: 0, T3: null, B: 0, L: 0, colour: "singlet" },
];

export const trayOf = (id) => TRAY.find((v) => v.id === id);

const usedKey = (vertex, leg) => `${vertex}:${leg}`;

function partnerOf(diagram, vertex, leg) {
  const link = diagram.links.find((l) => (l.a === vertex && l.aleg === leg) || (l.b === vertex && l.bleg === leg));
  if (!link) return null;
  const other = link.a === vertex && link.aleg === leg ? { id: link.b, leg: link.bleg } : { id: link.a, leg: link.aleg };
  return diagram.placed.find((v) => v.id === other.id) ?? null;
}

function defaultAng(leg, i, n) {
  if (OPEN[leg.id] != null) return OPEN[leg.id];
  return Math.PI + (2 * Math.PI * i) / n;
}

const SAMPLE = { ffg: "e", qqg: "u", ffW: "e", ffZ: "e", ffH: "b" };

/** Particle on a fermion leg. An f line may be a quark; an f′ line from e is the neutrino. */
export function particleOn(vertex, leg) {
  const sample = vertex?.sample ?? SAMPLE[vertex?.kind] ?? "e";
  if (vertex?.kind === "ffW") return leg?.flow === "in" || leg?.id === "in" ? sample : (sample === "e" ? "nue" : sample === "u" ? "d" : "e");
  if (vertex?.kind === "qqg") return sample === "e" ? "u" : sample;
  return sample;
}

function chargeOf(id) {
  if (id === "e" || id === "mu" || id === "tau" || id === "d" || id === "s" || id === "b") return -1;
  if (id === "u" || id === "c" || id === "t") return 2 / 3;
  if (id === "nue" || id === "numu" || id === "nutau") return 0;
  return 0;
}

/** Why two open legs cannot join, or null if they can. */
export function reject(a, b, left, right) {
  if (!a || !b) return "Nothing to join.";
  if (a.kind === "fermion" || b.kind === "fermion") {
    if (a.kind !== "fermion" || b.kind !== "fermion") return "A fermion line joins two fermion legs, not a boson.";
    if (a.flow === b.flow) return "Fermion arrows must run one way through the join.";
    if ((a.colour && b.lepton) || (b.colour && a.lepton)) return "A lepton has no colour charge, so it cannot join a quark line.";
    const pa = particleOn(left, a);
    const pb = particleOn(right, b);
    if (pa && pb && pa !== pb && a.field !== "fprime" && b.field !== "fprime" && left?.kind !== "ffW" && right?.kind !== "ffW") {
      // A generic f line may carry either particle; a named mismatch is refused.
      if (left?.sample && right?.sample && left.sample !== right.sample) return "Those fermion lines are different fields.";
    }
    if ((left?.kind === "ffg" || right?.kind === "ffg") && (chargeOf(pa) === 0 || chargeOf(pb) === 0) && (left?.kind === "ffW" || right?.kind === "ffW")) {
      return "The neutrino has Q = 0, so it does not radiate a photon.";
    }
    return null;
  }
  if (a.kind === "W" && b.kind === "W" && a.charge != null && b.charge != null && a.charge === b.charge) {
    return "A W joins W⁺ to W⁻, not two W bosons of the same charge.";
  }
  if (a.field !== b.field) {
    if (a.kind === "photon" && b.kind === "gluon") return "A photon does not join a gluon.";
    if (a.kind === "gluon" && b.kind !== "gluon") return "A gluon joins only another gluon.";
    return `A ${a.kind} propagator joins two ${a.kind} legs, not a ${b.kind}.`;
  }
  if (a.kind === "photon") {
    const host = left?.kind === "ffg" ? left : right?.kind === "ffg" ? right : null;
    if (host && chargeOf(particleOn(host, { id: "in", flow: "in" })) === 0) return "The neutrino has Q = 0, so it does not radiate a photon.";
  }
  return null;
}

export function compatible(a, b, left, right) {
  return reject(a, b, left, right) == null;
}

/** Open and joined legs of a placed vertex, with canvas positions. Joined legs point at the partner. */
export function legsOf(vertex, diagram = { placed: [vertex], links: [] }) {
  const spec = trayOf(vertex.kind);
  const n = spec.legs.length;
  const joined = spec.legs.map((leg) => {
    const other = partnerOf(diagram, vertex.id, leg.id);
    return other ? Math.atan2(other.y - vertex.y, other.x - vertex.x) : null;
  });
  return spec.legs.map((leg, i) => {
    let ang = joined[i] ?? vertex.aim?.[leg.id] ?? defaultAng(leg, i, n);
    if (joined[i] == null) {
      for (const taken of joined) {
        if (taken == null) continue;
        let d = ang - taken;
        while (d > Math.PI) d -= 2 * Math.PI;
        while (d < -Math.PI) d += 2 * Math.PI;
        if (Math.abs(d) < (25 * Math.PI) / 180) ang = taken + (d >= 0 ? 1 : -1) * (55 * Math.PI) / 180;
      }
    }
    return { ...leg, vertex: vertex.id, x: vertex.x + LEG * Math.cos(ang), y: vertex.y + LEG * Math.sin(ang), ang };
  });
}

export function openLegs(diagram) {
  const used = new Set(diagram.links.flatMap((l) => [usedKey(l.a, l.aleg), usedKey(l.b, l.bleg)]));
  return diagram.placed.flatMap((v) => legsOf(v, diagram).filter((leg) => !used.has(usedKey(v.id, leg.id))).map((leg) => ({ ...leg, host: v })));
}

/** Nearest open leg within reach of a point, other than those of the vertex being dragged. */
export function nearestLeg(diagram, x, y, skip, reach = SNAP) {
  let best = null;
  let far = reach;
  for (const leg of openLegs(diagram)) {
    if (leg.vertex === skip) continue;
    const d = Math.hypot(leg.x - x, leg.y - y);
    if (d < far) {
      far = d;
      best = leg;
    }
  }
  return best;
}

function withVertex(diagram, vertex) {
  const placed = diagram.placed.some((v) => v.id === vertex.id)
    ? diagram.placed.map((v) => (v.id === vertex.id ? vertex : v))
    : [...diagram.placed, vertex];
  return { placed, links: diagram.links };
}

function joinsOf(diagram, vertex) {
  const trial = { ...vertex };
  const live = withVertex(diagram, trial);
  const legs = openLegs(live).filter((leg) => leg.vertex === vertex.id);
  let best = null;
  let bad = null;
  for (const leg of legs) {
    for (const other of openLegs(live)) {
      if (other.vertex === vertex.id) continue;
      const d = Math.min(Math.hypot(leg.x - other.x, leg.y - other.y), Math.hypot(trial.x - other.x, trial.y - other.y) - LEG);
      if (d >= SNAP) continue;
      const why = reject(leg, other, trayOf(vertex.kind), trayOf(other.host.kind));
      if (!why && (!best || d < best.d)) best = { leg, other, d };
      if (why && (!bad || d < bad.d)) bad = { why, d, other };
    }
  }
  return { best, bad };
}

const endsOf = (links) => links.flatMap((l) => [usedKey(l.a, l.aleg), usedKey(l.b, l.bleg)]);

/** True when every vertex leg is used at most once. */
export function simple(diagram) {
  const ends = endsOf(diagram.links);
  return ends.length === new Set(ends).size;
}

/** Where the dragged vertex sits if it snaps to `join`. */
export function seat(vertex, join) {
  const host = join.other.host;
  const dx = vertex.x - host.x;
  const dy = vertex.y - host.y;
  const L = Math.hypot(dx, dy) || 1;
  return { ...vertex, x: host.x + (JOIN * dx) / L, y: host.y + (JOIN * dy) / L };
}

export function channelOf(placed, links) {
  if (placed.length !== 2 || links.length !== 1) return placed.length > 2 ? "loop or tree" : "open";
  const dx = Math.abs(placed[0].x - placed[1].x);
  const dy = Math.abs(placed[0].y - placed[1].y);
  return dx >= dy ? "s" : "t";
}

export function loopsOf(diagram) {
  const V = diagram.placed.length;
  const I = diagram.links.length;
  if (!V) return 0;
  const parent = Object.fromEntries(diagram.placed.map((v) => [v.id, v.id]));
  const find = (id) => (parent[id] === id ? id : (parent[id] = find(parent[id])));
  for (const link of diagram.links) {
    if (parent[link.a] == null || parent[link.b] == null) continue;
    parent[find(link.a)] = find(link.b);
  }
  const C = new Set(diagram.placed.map((v) => find(v.id))).size;
  return Math.max(0, I - V + C);
}

const POW = { 1: "", 2: "²", 3: "³", 4: "⁴" };
const NAME = { e: "e", gs: "g_s", g: "g", y: "y", v: "v", lam: "λ" };

function orderOf(placed) {
  if (!placed.length) return "none";
  const n = {};
  for (const v of placed) n[trayOf(v.kind).coupling] = (n[trayOf(v.kind).coupling] ?? 0) + 1;
  return Object.entries(n).map(([k, c]) => `${NAME[k] ?? k}${POW[c] ?? `^${c}`}`).join(" ");
}

function propagatorOf(kind) {
  if (kind === "fermion") return "i(p̸ + m)/(p² − m²)";
  if (kind === "higgs") return "i/(p² − m_H²)";
  if (kind === "gluon") return "−i δ^{ab} g_μν / p²";
  if (kind === "W") return "−i g_μν / (p² − m_W²)";
  if (kind === "Z") return "−i g_μν / (p² − m_Z²)";
  return "−i g_μν / p²";
}

export function inspect(diagram) {
  const open = openLegs(diagram);
  const incoming = open.filter((leg) => Math.cos(leg.ang) < -0.2);
  const outgoing = open.filter((leg) => Math.cos(leg.ang) > 0.2);
  const unassigned = open.filter((leg) => Math.abs(Math.cos(leg.ang)) <= 0.2);
  const loops = loopsOf(diagram);
  const layout = loops > 0 ? "loop" : channelOf(diagram.placed, diagram.links);
  const channel = layout === "s" || layout === "t" ? `schematic ${layout}` : layout;
  const checks = diagram.placed.map((v) => {
    const spec = trayOf(v.kind);
    let Q = 0;
    for (const leg of spec.legs) {
      if (leg.kind === "fermion") {
        const q = chargeOf(particleOn(v, leg));
        Q += leg.flow === "in" ? q : -q;
      } else if (leg.kind === "W") Q += leg.charge ?? 0;
    }
    return { vertex: spec.name, Q, T3: spec.T3, B: 0, L: 0, colour: spec.colour, ok: Math.abs(Q) < 1e-9 };
  });
  const factors = diagram.placed.map((v) => trayOf(v.kind).factor);
  const props = diagram.links.map((l) => propagatorOf(l.kind));
  const amplitude = diagram.placed.length
    ? `ℳ ∼ ${[...factors, ...props].join(" · ")}`
    : "empty";
  return {
    vertices: diagram.placed.length,
    internal: diagram.links.length,
    loops,
    channel,
    incoming: incoming.map((l) => l.kind),
    outgoing: outgoing.map((l) => l.kind),
    unassigned: unassigned.map((l) => l.kind),
    external: open.map((l) => l.kind),
    layout,
    order: orderOf(diagram.placed),
    amplitude,
    checks,
    conserved: checks.every((c) => c.ok),
    colour: diagram.placed.some((v) => trayOf(v.kind).colour === "octet")
      ? "octet at each QCD vertex, singlet overall if the colours close"
      : "singlet",
  };
}

export function preset(name) {
  if (name === "mumu") {
    return {
      placed: [
        { id: "v1", kind: "ffg", x: 150, y: 168, aim: { in: Math.PI + 0.7, out: Math.PI - 0.7 } },
        { id: "v2", kind: "ffg", x: 250, y: 168, aim: { in: -0.7, out: 0.7 } },
      ],
      links: [{ a: "v1", aleg: "boson", b: "v2", bleg: "boson", kind: "photon" }],
    };
  }
  if (name === "compton") {
    return {
      placed: [
        { id: "v1", kind: "ffg", x: 140, y: 168 },
        { id: "v2", kind: "ffg", x: 250, y: 168 },
      ],
      links: [{ a: "v1", aleg: "out", b: "v2", bleg: "in", kind: "fermion" }],
    };
  }
  if (name === "hzz") {
    return {
      placed: [{ id: "v1", kind: "ZZH", x: 200, y: 168, aim: { h: Math.PI, z1: -0.6, z2: 0.6 } }],
      links: [],
    };
  }
  return { placed: [], links: [] };
}

export function without(diagram, id) {
  return {
    placed: diagram.placed.filter((v) => v.id !== id),
    links: diagram.links.filter((l) => l.a !== id && l.b !== id),
  };
}

export function moveVertex(diagram, id, x, y) {
  return { ...diagram, placed: diagram.placed.map((v) => (v.id === id ? { ...v, x, y } : v)) };
}

/** Magnetic target while dragging: the nearest compatible join, if any. */
export function magnet(diagram, vertex) {
  const { best, bad } = joinsOf(diagram, vertex);
  if (best) return { ok: true, join: best, seat: seat(vertex, best) };
  if (bad) return { ok: false, why: bad.why, join: bad };
  return null;
}

/** Try to join the dragged vertex to a nearby leg. Returns the updated diagram, or a bounce and the reason. */
export function dropOn(diagram, vertex, x, y) {
  const trial = { ...vertex, x, y };
  const live = withVertex(diagram, trial);
  const { best, bad } = joinsOf(diagram, trial);
  if (!best && !bad) return { diagram: live, placed: true, vertex: trial };
  if (!best) return { diagram, bounce: true, why: bad.why, vertex: trial };
  const seated = seat(trial, best);
  const link = { a: vertex.id, aleg: best.leg.id, b: best.other.vertex, bleg: best.other.id, kind: best.leg.kind === "fermion" ? "fermion" : best.leg.kind };
  const next = withVertex(diagram, seated);
  const links = [...next.links, link];
  const out = { placed: next.placed, links };
  if (!simple(out)) return { diagram: live, placed: true, vertex: trial };
  return { diagram: out, snapped: true, vertex: seated };
}
