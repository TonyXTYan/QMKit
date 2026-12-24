// Colour maps for a picture of one number at each place, where hue is not wanted for a phase: ink on paper, and two that people know from elsewhere.

const read = (text) => {
  const n = text.length / 6;
  return Array.from({ length: n }, (_, i) => [0, 2, 4].map((c) => parseInt(text.slice(6 * i + c, 6 * i + c + 2), 16)));
};
/**
 * Stops from low to high, as bytes of red, green and blue.
 *   lipari   one of the Scientific colour maps of Fabio Crameri, https://doi.org/10.5281/zenodo.1243862, here in 18 of its 256 steps, which is within 2 of
 *            255 of it in between. MIT licence, copyright (c) 2020 Fabio Crameri
 *   heat     `heat` of Plots.jl: light yellow, orange, dark red. PlotUtils.jl, MIT licence, copyright (c) 2016 Thomas Breloff
 */
const STOPS = {
  lipari: read("031326082642153b5e2f4e734c5a7a605e78715f7483606f98616ab06364ca675fe07460ea8a69e89e77e5b186e8c69cf1ddb9fdf5da"),
  heat: read("ffffe0ffa5008b0000"),
};
const LEVELS = 256;
const made = new Map();
/** 256 colours from low to high, three bytes each: a map by its name, or from the paper of `theme` to its strongest ink for any other name. */
export function mapOf(name, theme) {
  const stops = STOPS[name] ?? [0, 1].map((s) => [0, 1, 2].map((k) => theme.tone(k, s)));
  const key = stops.flat().join();
  if (!made.has(key)) {
    const out = new Uint8ClampedArray(3 * LEVELS);
    for (let i = 0; i < LEVELS; i++) {
      const at = (i / (LEVELS - 1)) * (stops.length - 1);
      const a = Math.min(Math.floor(at), stops.length - 2);
      for (let k = 0; k < 3; k++) out[3 * i + k] = stops[a][k] + (at - a) * (stops[a + 1][k] - stops[a][k]);
    }
    made.set(key, out);
  }
  return made.get(key);
}
