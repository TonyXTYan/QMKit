// The picture of a galaxy that turns as it was measured, beside one that turns as a theory says, over a chart of both; and what can be said about each choice of settings.
// `drawGalaxy` takes the frame of galaxy-run.js and can stand on any canvas.

import { axes, even, legend } from "../kit/axes.js";
import { SANS, disc, pixels, polyline } from "../kit/draw.js";
import { THIN, TIGHT } from "./galaxy.js";
import { orbitAt } from "./galaxy-run.js";

const { PI, abs, floor, hypot, log10, max, min, sqrt } = Math;

/** Where the two discs and the chart stand: { discs: [[x, y, radius], …], plot, small }, with the chart under the discs, or beside them where there is little height. */
export function placed({ w, h, head = 0, room = 0 }) {
  const small = w < 560;
  const [top, high] = [head + (small ? 6 : 10), h - head - room - (small ? 10 : 18)];
  const words = small ? 34 : 38;
  const [pad, gap] = small ? [8, 10] : [18, 22];
  const [left, under] = [small ? 38 : 50, small ? 32 : 36]; // what the axes need
  const row = (wide, r, y) => { const from = (wide - 4 * r - gap) / 2; return [[from + r, y + words + r, r], [from + 3 * r + gap, y + words + r, r]]; };
  if (w > 2.1 * high && high < 420) {
    const r = min((0.56 * w - 2 * pad - gap) / 4, (high - words) / 2);
    const wide = 4 * r + gap + 2 * pad;
    return { small, discs: row(wide, r, top + (high - words - 2 * r) / 2), plot: [wide + left, top + 26, w - wide - left - pad, high - 26 - under] };
  }
  const r = min((w - 2 * pad - gap) / 4, max((high - words) * 0.31, (high - words - 330) / 2));
  const from = top + words + 2 * r + (small ? 30 : 40);
  const wide = min(w - left - pad - (small ? 0 : 20), 860);
  return { small, discs: row(w, r, top), plot: [(w - wide + left - pad) / 2, from, wide, max(top + high - from - under, 20)] };
}
/** The distance from the middle that a point of the picture stands for, or null. */
export function distanceAt(state, [x, y]) {
  const { galaxy } = state.frame;
  if (!galaxy) return null;
  const { discs, plot: [px, py, pw, ph] } = placed(state);
  if (x >= px && x <= px + pw && y >= py && y <= py + ph) return max(((x - px) / pw) * galaxy.edge * WIDER, galaxy.edge * 0.02);
  for (const [cx, cy, r] of discs) { const d = hypot(x - cx, y - cy); if (d <= r) return max((d / r) * galaxy.edge * FULLER, galaxy.edge * 0.02); }
  return null;
}
const [WIDER, FULLER] = [1.03, 1.05]; // how much further than the last point the chart and the discs go

function fits(c, text, wide) {
  if (c.measureText(text).width <= wide) return text;
  let end = text.length;
  while (end > 1 && c.measureText(`${text.slice(0, end)}…`).width > wide) end--;
  return `${text.slice(0, end).trimEnd()}…`;
}
const between = (radii, list, r) => { const k = min(max(radii.findIndex((it) => it >= r), 1), radii.length - 1); const s = min(max((r - radii[k - 1]) / (radii[k] - radii[k - 1]), 0), 1); return list[k - 1] + s * (list[k] - list[k - 1]); };

const parts = (hex) => [1, 3, 5].map((k) => parseInt(hex.slice(k, k + 2), 16));
/** One galaxy, seen from straight above. */
function turning(c, g, which, [cx, cy, r], { theme, hues, keep, small, at }) {
  const scale = r / (g.edge * FULLER);
  const X = (x) => cx + x * scale;
  const Y = (y) => cy - y * scale;
  if (which === "made" && g.column && !g.gone) {
    const n = 72;
    const shade = (d) => { const k = min((d / g.edge) * (g.column.length - 1), g.column.length - 1); const a = floor(min(k, g.column.length - 2)); return log10(g.column[a][1]) * (1 - (k - a)) + log10(g.column[a + 1][1]) * (k - a); };
    pixels(c, {
      width: n, height: n, at: [cx - r, cy - r, 2 * r, 2 * r], keep: (keep.shade ??= {}), key: `${theme.name} ${hues?.dark} ${g.galaxy} ${g.column.map(([, v]) => v.toPrecision(3)).join()}`,
      fill: (data) => {
        const halo = hues?.dark ? parts(hues.dark) : null;
        for (let j = 0; j < n; j++) for (let i = 0; i < n; i++) {
          const d = hypot((i + 0.5) / n - 0.5, (j + 0.5) / n - 0.5) * 2;
          const o = 4 * (j * n + i);
          const s = min(max(0.13 * (shade(d * g.edge * FULLER) - 0.6), 0), 0.42) * min(max((1 - d) * 12, 0), 1); // each factor of ten is a step
          for (let q = 0; q < 3; q++) data[o + q] = halo ? theme.tone(q, 0) * (1 - 1.5 * s) + halo[q] * 1.5 * s : theme.tone(q, s);
          data[o + 3] = 255;
        }
      },
    });
  }
  c.save();
  c.beginPath();
  c.arc(cx, cy, r, 0, 2 * PI);
  c.clip();
  for (const gas of [true, false]) { // the gas is fainter and lies under the stars
    c.beginPath();
    for (const s of g.stars) {
      if (s.gas !== gas || s[which] === null) continue;
      const [x, y, a, b] = s[which];
      if (hypot(x, y) > g.edge * 1.2) continue;
      c.moveTo(X(a), Y(b));
      c.lineTo(X(x) + 0.8, Y(y));
    }
    c.setLineDash([]);
    c.strokeStyle = hues?.shines ?? (gas ? theme.rule : theme.soft);
    c.globalAlpha = hues ? (gas ? 0.4 : 0.85) : 1;
    c.lineWidth = gas ? 1 : small ? 1.1 : 1.5;
    c.stroke();
  }
  c.globalAlpha = 1;
  if (at !== null) disc(c, cx, cy, at * scale, null, theme.rule, 1);
  c.globalAlpha = max(g.age, 0.05);
  if (which === "made") {
    for (const m of g.marks) disc(c, X(m.seen.at(-1)[0]), Y(m.seen.at(-1)[1]), small ? 2.6 : 3.6, null, theme.soft, 1);
  }
  for (const m of g.marks) {
    if (m[which] === null) continue;
    const [x, y] = m[which].at(-1);
    polyline(c, m[which].map(([a, b]) => [X(a), Y(b)]), theme.strong, small ? 1.2 : 1.8);
    disc(c, X(x), Y(y), small ? 2.4 : 3.3, theme.strong);
  }
  c.globalAlpha = 1;
  c.restore();
  disc(c, cx, cy, r, null, theme.line, 1);
}

export function drawGalaxy(c, state) {
  const { frame: { galaxy: g }, theme, hues = null, keep = {} } = state;
  const [shines, dark] = [hues?.shines ?? theme.soft, hues?.dark ?? theme.soft];
  if (!g) return;
  const { discs, plot, small } = placed(state);
  const at = keep.at ?? null;
  const [title, line] = [named(g.given), small ? 11 : 12];
  [["seen", "As measured", `${g.words}, ${g.kind}`], ["made", title, g.gone ? "nothing holds it" : g.invalidRadii || g.invalidMeasured ? "gaps: no circular orbit" : !Number.isFinite(g.off) ? "no valid fit" : `off by ${rounded(g.off)} km/s`]].forEach(([which, name, more], k) => {
    const [x, y, r] = discs[k];
    turning(c, g, which, discs[k], { theme, hues, keep, small, at });
    const wide = 2 * r + (small ? 4 : 12);
    c.textAlign = "center";
    c.font = `${small ? 12 : 14}px ${SANS}`;
    c.fillStyle = theme.ink;
    c.fillText(fits(c, name, wide), x, y - r - (small ? 20 : 22));
    c.font = `${line}px ${SANS}`;
    c.fillStyle = theme.soft;
    c.fillText(fits(c, more, wide), x, y - r - 6);
  });

  const [px, py, pw, ph] = plot;
  if (ph < 50 || pw < 90) return;
  const wide = g.edge * WIDER;
  const high = max(g.top, ...g.theory.filter((v) => v !== null), ...g.shines) * 1.06;
  const X = (r) => px + (r / wide) * pw;
  const Y = (v) => py + ph - (v / high) * ph;
  c.font = `${small ? 10 : 12}px ${SANS}`;
  axes(c, theme, plot, {
    bottom: { at: X, ticks: even(0, wide, small ? 4 : 7), name: small ? "kpc from the middle" : "Distance from the middle, in kpc (1 kpc is 3262 light years)" },
    left: { at: Y, ticks: even(0, high, ph < 120 ? 3 : 5), name: ph > 110 ? "Speed, km/s" : null },
  });
  c.save();
  c.beginPath();
  c.rect(px, py, pw, ph);
  c.clip();
  const curve = (list, ...style) => polyline(c, g.radii.map((r, k) => [X(r), Y(list[k])]), ...style);
  const alone = g.dark || g.given.gravity !== "einstein";
  if (alone) curve(g.shines, shines, hues ? 2 : 1.5, DASHED);
  if (g.dark) curve(g.dark, dark, hues ? 2 : 1.5, DOTTED);
  if (!g.gone) {
    // Never join two valid runs across a missing circular orbit, or show a missing speed at zero.
    let run = [];
    const flush = () => { if (run.length > 1) polyline(c, run, theme.strong, 2.5); else if (run.length === 1) disc(c, ...run[0], 1.8, theme.strong); run = []; };
    g.theory.forEach((v, k) => { if (v === null) flush(); else run.push([X(g.radii[k]), Y(v)]); });
    flush();
  }
  if (g.invalidRadii) {
    c.font = `${line}px ${SANS}`;
    c.fillStyle = theme.ink;
    c.textAlign = "right";
    c.fillText(fits(c, "Gaps: no circular orbit in this approximation", pw - 8), px + pw - 4, py + 13);
  }
  for (const [r, v, e] of g.points) {
    if (g.points.length < 40 || !small) polyline(c, [[X(r), Y(v - e)], [X(r), Y(v + e)]], theme.ink, 1);
    disc(c, X(r), Y(v), small ? 1.6 : 2.3, theme.paper, theme.ink, 1.1);
  }
  if (at !== null) {
    polyline(c, [[X(at), py], [X(at), py + ph]], theme.rule, 1);
    const [seen, made] = [between(g.radii, g.seen, at), g.gone ? 0 : orbitAt(g, at)];
    if (at <= g.edge) {
      disc(c, X(at), Y(seen), 4, null, theme.ink, 1.5);
      if (!g.gone && made !== null) disc(c, X(at), Y(made), 4, theme.strong);
      const text = [`${at.toFixed(at < 10 ? 1 : 0)} kpc: ${Math.round(seen)} km/s measured${g.gone ? "" : made === null ? ", no circular orbit here" : `, ${Math.round(made)} here`}`];
      c.font = `${line}px ${SANS}`;
      const long = c.measureText(text[0]).width;
      c.textAlign = "left";
      c.fillStyle = theme.ink;
      c.fillText(fits(c, text[0], pw - 8), max(px + 4, min(max(X(at) + 8, px + 4), px + pw - long - 6)), py + ph - 8);
    }
  }
  c.restore();
  c.font = `${line}px ${SANS}`;
  const list = [["this theory", theme.strong, 2.5], ...(alone ? [["stars and gas alone", shines, hues ? 2 : 1.5, DASHED]] : []), ...(g.dark ? [["dark matter alone", dark, hues ? 2 : 1.5, DOTTED]] : [])];
  c.textAlign = "left";
  disc(c, px + 4, py - 13, small ? 1.8 : 2.3, theme.paper, theme.ink, 1.1);
  c.fillStyle = theme.ink;
  c.fillText("measured", px + 12, py - 9);
  const from = px + 12 + c.measureText("measured").width + 12;
  legend(c, theme, g.gone ? list.slice(1) : list, [from, py - 9, px + pw - from]);
}
const [DASHED, DOTTED] = [[7, 5], [2, 4]];

// --- in words --------------------------------------------------------------------------------------------------------------------------------------------------
const SHORT = {
  gravity: { einstein: "Einstein's gravity", none: "No gravity", massive: "Massive graviton", scalar: "A scalar field besides", extra: "Extra dimensions", mond: "MOND" },
  dark: { none: "stars and gas alone", triplet: "a heavy triplet", doublet: "heavy doublets", sterile: "sterile neutrinos", axion: "axions", portal: "the Higgs portal", hidden: "a dark force" },
};
const named = ({ dark, gravity }) => (gravity === "none" ? SHORT.gravity.none : gravity === "einstein" ? (dark === "none" ? "Only what shines" : `With ${SHORT.dark[dark]}`) : `${SHORT.gravity[gravity]}${dark === "none" ? "" : ` and ${SHORT.dark[dark]}`}`);
export const rounded = (v) => (v < 10 ? v.toFixed(1) : String(Math.round(v)));
const UP = "⁰¹²³⁴⁵⁶⁷⁸⁹";
/** 5.3 × 10¹¹, and for a power below one 5.7 × 10⁻⁶. */
export const scientific = (v, digits = 2) => { let e = floor(log10(v) + 1e-12); let m = Number((v / 10 ** e).toPrecision(digits)); if (m >= 10) { m /= 10; e++; } const p = [...String(abs(e))].map((d) => UP[d]).join(""); return `${m === 1 ? "" : `${m} × `}10${e < 0 ? "⁻" : ""}${p}`; };
/** A distance in kpc, as it is read. */
export const far = (kpc) => {
  const [unit, name] = [[1000, "Mpc"], [1, "kpc"], [1e-6, "pc"], [3.2408e-17, "km"], [0, "m"]].find(([v]) => kpc >= 0.95 * v);
  const v = Number((kpc / (name === "pc" ? 1e-3 : unit || 3.2408e-20)).toPrecision(2));
  return `${v < 1 ? v : v < 1e5 ? v.toLocaleString("en-AU") : scientific(v)} ${name}`;
};

/** How the choice does in this galaxy: a sentence or two on what comes out, and one on what else is known about it. */
export function gist(g) {
  const { given: { dark, gravity, light, scatter, range, extra, screen }, outer: [seen, made], off } = g;
  if (g.gone) return "Without gravity nothing holds a galaxy together. Each star goes straight on with the speed that it had.";
  if (g.invalidRadii || g.invalidMeasured) {
    const fit = g.invalidMeasured || !Number.isFinite(off) ? "No valid fit residual is quoted." : "The residual only compares the measured radii, not the gaps between them.";
    const ends = made === null ? "The outermost speed is unavailable." : `At the outermost measured point the model predicts ${Math.round(made)} km/s.`;
    const model = gravity === "massive" ? "The massive-graviton shell approximation can give an outward net pull." : "This model has no defined inward circular speed at some radii.";
    const halo = g.none ? " The chosen halo also has no valid solution; do not trust its curve." : "";
    return `${model} There is no inward circular orbit at the missing points in this approximation. Missing stars and gaps in the theory curve mark those radii, not zero rotation speed. ${fit} ${ends} This does not establish that the real flattened galaxy lacks circular orbits.${halo}`;
  }
  if (g.none && dark === "axion") return "Waves of so light an axion are too long for so light a halo: one lump of them would be wider than all of it. The sum here has no answer, so don't trust the curve.";
  if (g.none) return "With so much scattering the middle of this halo would have fallen in long ago, and the sum here has no answer. The curve is only the closest one that there is.";
  const close = off / max(...g.points.map(([, v]) => v));
  const well = close < 0.065 ? "follows the measured speeds closely" : close < 0.14 ? "follows the measured speeds roughly" : "doesn't follow the measured speeds";
  const ends = `The outermost gas of ${g.words} goes round at ${Math.round(seen)} km/s, and here it would at ${Math.round(made)}.`;
  const more = [];
  if (gravity === "massive") more.push(`A graviton with a mass makes gravity fade, here beyond about ${far(range)}, so inward circular orbits can only get slower in this approximation. ${range < TIGHT ? "Clusters of galaxies hold together over far greater distances, so a pull that fades this soon is ruled out." : "Lensing by galaxies over hundreds of millions of light years leaves only a reach so long that no galaxy would notice."}`);
  if (gravity === "scalar") more.push(`A scalar field pulls as well, at most ${Math.round(100 * extra)}% as strongly as gravity, so orbits get ${Math.round(100 * (sqrt(1 + extra) - 1))}% faster at the very most${screen > 0 ? `, and only further out than ${far(screen)}` : ""}. In the solar system it would have been seen, unless it hides there, and galaxies show next to nothing of it either.`);
  if (gravity === "extra") more.push("Rolled-up dimensions are smaller than a thirtieth of a millimetre. A galaxy doesn't notice them, so all is as with Einstein's gravity.");
  if (gravity === "mond" && dark === "none") more.push("Nothing was fitted here: the speeds follow from what shines alone. Clusters of galaxies still lack matter with MOND, and it is hard to square with the orbit of Saturn.");
  if (gravity === "mond" && dark !== "none") more.push("MOND is meant to do without dark matter, and with both there is little left for the halo to do.");
  if (dark !== "none") {
    const ruled = dark !== "axion" ? "" : light < 2e-20 ? " Gas between the galaxies shows structure that such long waves would have washed out, so this mass is ruled out for all of dark matter." : light < 3e-19 ? " The calm stars of the faintest dwarf galaxies speak against this mass." : "";
    if (dark === "axion" && g.wave > THIN) more.push(`Waves of so light an axion are ${far(g.wave)} long here, so they pile up into one soft lump in the middle.${ruled}`);
    else if (dark === "hidden") more.push(`Its particles bounce off each other, which evens out the middle, inside ${far(g.soft)}. ${scatter > 0.13 ? "Clusters of galaxies allow no more than 0.13 cm²/g, so it must scatter less at their higher speeds." : "Clusters of galaxies allow this much."}`);
    else more.push(`${dark === "axion" ? `Its waves are only ${far(g.wave)} long, so from afar it acts like heavy particles.` : "It is heavy, slow and hardly touches anything."} A galaxy can't tell this from any other cold dark matter: the curve is the same.${ruled}`);
    if (gravity === "einstein" || gravity === "extra") more.push(g.fits ? `Only the mass of the halo was fitted, to ${scientific(g.halo)} suns.` : "");
    return `The curve ${well}. ${more.filter(Boolean).join(" ")}`;
  }
  if (gravity === "einstein") return `${ends} ${close < 0.14 ? "" : "So either most of a galaxy is matter that we don't see, or gravity isn't what we think. Try both."}`.trim();
  return `The curve ${well}. ${gravity === "mond" ? "" : `${ends} `}${more.join(" ")}`;
}
/** The figures beside the picture. */
export function figures(g) {
  const { given } = g;
  const rows = [["Outermost speed, measured", `${Math.round(g.outer[0])} km/s`], ["Outermost speed here", g.gone ? "nothing goes round" : g.outer[1] === null ? "no circular orbit in this approximation" : `${Math.round(g.outer[1])} km/s`]];
  if (g.invalidRadii || g.invalidMeasured) rows.push(["No circular speed (model gaps)", `${g.invalidRadii} plotted, ${g.invalidMeasured} measured radii`]);
  if (g.halo) rows.push([g.fits ? Number.isFinite(g.off) ? "Mass of the halo, fitted" : "Mass of the halo, trial (no valid fit)" : "Mass of the halo", `${scientific(g.halo)} suns${g.fits && (g.halo > 9.9e12 || g.halo < 1.1e7) ? ", the end of the search" : ""}`], ["Dark inside the last point", `${Math.round(100 * g.share)}%`]);
  if (g.wave) rows.push(["Length of the axion's waves", far(g.wave)]);
  if (g.soft) rows.push(["Evened out inside", far(g.soft)]);
  if (given.gravity === "mond") rows.push(["MOND's acceleration", "1.2 × 10⁻¹⁰ m/s², not fitted"]);
  rows.push(["One second here", `${Math.round(g.pace)} million years`]);
  return rows;
}
