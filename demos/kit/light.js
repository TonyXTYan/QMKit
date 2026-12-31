// The colours of light itself, for a picture that shows light and not a phase or a kind of thing: of one wavelength, and of what glows at a temperature.

const { exp, max, min } = Math;
const bell = (v, at, left, right) => exp(-0.5 * ((v - at) / (v < at ? left : right)) ** 2);
/** What the eye makes of one wavelength: the fit of Wyman, Sloan and Shirley to the CIE curves, JCGT 2 (2), 1 (2013). */
const eye = (nm) => [
  1.056 * bell(nm, 599.8, 37.9, 31) + 0.362 * bell(nm, 442, 16, 26.7) - 0.065 * bell(nm, 501.1, 20.4, 26.2),
  0.821 * bell(nm, 568.8, 46.9, 40.5) + 0.286 * bell(nm, 530.9, 16.3, 31.1),
  1.217 * bell(nm, 437, 11.8, 36) + 0.681 * bell(nm, 459, 26, 13.8),
];
const screen = ([x, y, z]) => [3.2406 * x - 1.5372 * y - 0.4986 * z, -0.9689 * x + 1.8758 * y + 0.0415 * z, 0.0557 * x - 0.204 * y + 1.057 * z];
const bright = ([r, g, b]) => 0.2126 * r + 0.7152 * g + 0.0722 * b;
/**
 * The colour of a wavelength on a screen, as linear-light RGB. Brightness is evened out, so that a line shows as well in the violet as in
 * the green, which is far from how the eye sees them, with yellow a little brighter, or it would be olive. White is mixed in where a
 * screen has no such colour. Beyond the ends given here the hue hardly changes for the eye.
 */
export function light(nm) {
  const level = 0.2 + 0.28 * bell(nm, 576, 32, 24);
  let c = screen(eye(min(max(nm, 430), 660)));
  const under = min(...c, 0);
  c = c.map((v) => v - under);
  const k = level / bright(c);
  c = c.map((v) => v * k);
  const over = max(...c);
  return over > 1 ? c.map((v) => level + ((v - level) * (1 - level)) / (over - level)) : c;
}
/** The colour of something that glows at a temperature, as bright as a screen can show it. */
export function glowing(kelvin) {
  const sum = [0, 0, 0];
  for (let nm = 380; nm <= 720; nm += 10) {
    const power = 1 / (nm ** 5 * (exp(1.438777e7 / (nm * kelvin)) - 1));
    eye(nm).forEach((v, i) => (sum[i] += v * power));
  }
  const c = screen(sum).map((v) => max(v, 0));
  return c.map((v) => v / max(...c));
}
