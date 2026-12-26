// What the pictures of teleporting a cat and of swapping entanglement share.

import { SANS, disc, glow } from "../kit/draw.js";

/** The steps of a run in a row, `[[number, words], …]`, with the one that is on in bright. Where there is no room for all, that one alone. */
export function step(c, { w, y, theme, list, now }) {
  c.font = `13px ${SANS}`;
  c.textBaseline = "middle";
  const words = list.map(([n, text]) => (n ? `${n}  ${text}` : text));
  const wide = words.map((text) => c.measureText(text).width);
  const gap = 26;
  const all = wide.reduce((a, b) => a + b, 0) + gap * (list.length - 1);
  if (all > w - 24) {
    c.textAlign = "center";
    c.fillStyle = theme.ink;
    c.fillText(list.length > 1 ? `${list[now][0]} of ${list.length}: ${list[now][1]}` : list[now][1], w / 2, y);
    return;
  }
  c.textAlign = "left";
  let x = (w - all) / 2;
  words.forEach((text, i) => {
    c.fillStyle = i === now ? theme.strong : theme.rule;
    c.fillText(text, x, y);
    x += wide[i] + gap;
  });
}

/** How large a gate is drawn this many seconds after it acted: it grows at once, springs back and swings out. It is 1 at rest. */
export const bounce = (since) => {
  if (!(since > 0 && since < 1)) return 1;
  return 1 + 0.45 * (since < 0.1 ? Math.sin(5 * Math.PI * since) : Math.exp(-5.5 * (since - 0.1)) * Math.cos(6 * Math.PI * (since - 0.1)));
};
/** The flash of a measurement, this many seconds after it: a light that goes out, and a ring that runs out to the radius `r`. */
export function flash(c, x, y, r, theme, since) {
  const u = since / 0.55;
  if (!(u >= 0 && u < 1)) return;
  c.save();
  c.globalAlpha *= (1 - u) ** 2;
  glow(c, x, y, r * 1.1, theme);
  disc(c, x, y, r * (0.35 + 0.65 * Math.sqrt(u)), null, theme.strong, 1.5);
  c.restore();
}
/** From 0 to 1 with a soft start and end, over `lasts` seconds. */
export const ease = (since, lasts) => {
  const u = Math.min(Math.max(since / lasts, 0), 1);
  return u * u * (3 - 2 * u);
};

/** Whether two qubits with this share of an entangled pair's correlation, and white noise for the rest, are entangled. */
export const bound = (share) => 3 * share > 1 + 1e-9;
