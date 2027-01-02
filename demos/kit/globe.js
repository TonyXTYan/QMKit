// A ball seen from an angle, for pictures drawn in 2D: where its points fall, its circles, its shaded skin and an arrow in it.

import { css, phaseColour } from "./colour.js";
import { SERIF, disc, pixels, polyline } from "./draw.js";
import { word } from "./words.js";

const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const POLE = 0.02; // nearer the axis than this, there is no phase to speak of
const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * v : 1.055 * Math.min(v, 1) ** (1 / 2.4) - 0.055);

export class Globe {
  /** `angle` is the picture's own { yaw, pitch }; the ball's middle is at `[x, y]` on the picture. */
  constructor({ yaw, pitch }, [x, y], radius) {
    const [cy, sy, cp, sp] = [Math.cos(yaw), Math.sin(yaw), Math.cos(pitch), Math.sin(pitch)];
    Object.assign(this, { yaw, pitch, x, y, radius, right: [cy, sy, 0], up: [-sy * sp, cy * sp, cp], back: [sy * cp, -cy * cp, sp] });
  }
  put(p) {
    return [this.x + this.radius * dot(p, this.right), this.y - this.radius * dot(p, this.up)];
  }
  near(p) {
    return dot(p, this.back) >= 0;
  }
  /** A closed curve on the ball, `f(angle)`: the far half faint, the near half clear. */
  circle(c, theme, f, [clear, faint] = [0.32, 0.1]) {
    let side = this.near(f(0));
    let points = [this.put(f(0))];
    for (let i = 1; i <= 96; i++) {
      const p = f((i * Math.PI) / 48);
      points.push(this.put(p));
      if (this.near(p) !== side || i === 96) {
        polyline(c, points, theme.veil(side ? clear : faint), 1);
        points = [this.put(p)];
        side = this.near(p);
      }
    }
  }
  circles(c, theme) {
    this.circle(c, theme, (a) => [Math.cos(a), Math.sin(a), 0]);
    this.circle(c, theme, (a) => [Math.cos(a), 0, Math.sin(a)]);
    this.circle(c, theme, (a) => [0, Math.cos(a), Math.sin(a)]);
  }
  /** Letters just outside the ball: `[[text, point, how far out, name], …]`. The name is for words.js, the text itself if left out. */
  letters(c, theme, list, size = 17) {
    c.textAlign = "center";
    c.textBaseline = "middle";
    c.font = `${size}px ${SERIF}`;
    for (const [text, p, gap = 1.16, name = text] of list) {
      c.fillStyle = this.near(p) ? theme.ink : theme.bar;
      word(c, name, text, ...this.put(p.map((q) => q * gap)), { clear: this.near(p) ? 1 : 0.5 });
    }
  }
  /**
   * The ball's face as pixels. `colour(n)` gives linear light for the point `n` of the unit ball, and with `own` that is all; without
   * it the ball is lit from above, as glass. `keep` and `key` are as in `pixels`.
   */
  skin(c, { theme, colour = byPhase, own = false, keep, key = "", most = 300 }) {
    const { radius, right, up, back } = this;
    const size = Math.max(1, Math.round(Math.min(2 * radius, most)));
    const light = [-0.4, 0.62, 0.67];
    const paper = [0, 1, 2].map((k) => theme.tone(k, 0));
    const { ground } = theme;
    const fill = (out) => {
      for (let j = 0, q = 0; j < size; j++) {
        for (let i = 0; i < size; i++, q += 4) {
          for (let k = 0; k < 3; k++) out[q + k] = paper[k];
          out[q + 3] = 255;
          const a = (2 * i + 1) / size - 1;
          const b = 1 - (2 * j + 1) / size;
          const r2 = a * a + b * b;
          if (r2 >= 1) continue;
          const d = Math.sqrt(1 - r2);
          const n = [0, 1, 2].map((k) => a * right[k] + b * up[k] + d * back[k]);
          const edge = Math.min(1, (1 - Math.sqrt(r2)) * size * 0.5);
          const lit = Math.max(a * light[0] + b * light[1] + d * light[2], 0);
          const linear = colour(n, lit, d);
          for (let k = 0; k < 3; k++) {
            const shade = own ? linear[k]
              : theme.light ? ground[k] - (0.16 + 0.3 * (1 - lit) + 0.3 * (1 - d) ** 2) * (1 - 0.8 * linear[k]) : ground[k] + (0.05 + 0.16 * lit + 0.34 * (1 - d) ** 2) * linear[k];
            out[q + k] = paper[k] + (encode(shade) - paper[k]) * edge;
          }
        }
      }
    };
    pixels(c, { width: size, height: size, at: [this.x - radius, this.y - radius, 2 * radius, 2 * radius], keep, key: [this.yaw, this.pitch, size, theme.name, key].join(), fill });
  }
  /** A qubit's arrow. Its tip has the colour of its phase. */
  arrow(c, theme, v, { strength = 1, tip = 9, width = 3 } = {}) {
    const end = this.put(v);
    const was = c.globalAlpha;
    c.globalAlpha = was * strength;
    polyline(c, [[this.x, this.y], end], theme.strong, width);
    disc(c, ...end, tip, Math.hypot(v[0], v[1]) < POLE ? theme.strong : css(phaseColour(v[0], v[1])), theme.strong, 2);
    c.globalAlpha = was;
  }
}

/** Hue is the angle round the equator, which is the phase between a qubit's two states. A pole has no phase, so it has no colour. */
function byPhase(n) {
  const round = n[0] * n[0] + n[1] * n[1];
  return phaseColour(n[0], n[1]).map((v) => v * round + 0.5 * (1 - round));
}
