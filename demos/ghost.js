// Ghost imaging, one simulated pair at a time: an object in one beam with a detector behind it that only clicks, and a camera in the
// other beam. Drawn on a 2D canvas everywhere, in greys, because nothing here is a phase.

import { $, chartOn, count, picked, playButton, polyline, resize, still, whileVisible } from "./page.js";
import { GHOST, GhostRun } from "./sim.js";
import { demo } from "./tabs.js";

const DRAWN = 6; // pairs drawn each second at most; the rest are only counted
const SHOWN = 0.45; // seconds a drawn pair stays
const SANS = "13px -apple-system, 'Segoe UI', Roboto, sans-serif";

const STORIES = {
  entangled: {
    position: "Here the two photons of a pair always turn up at almost the same place, so a click behind the object marks its shape on the camera.",
    momentum: "In the far field the same pairs turn up opposite each other, and the image is upside down. It is as sharp as before. Pairs that are sharp both ways like this have to be entangled.",
  },
  classical: {
    position: "These pairs also turn up side by side, but with no entanglement. In this plane they make the very same image, so an image here proves nothing quantum.",
    momentum: "Here the same pairs head off in unrelated directions. The clicks still come, but they say nothing about the camera, and the image is gone.",
  },
  thermal: {
    position: "Photons from a hot source tend to arrive in bunches, so a click makes a photon at the same place a little likelier. The image is there on top of many chance coincidences. Take those away, send plenty of pairs, and it shows. A larger distance between the two places brings it out sooner.",
    momentum: "Thermal light keeps its faint image in the far field too, and the right way up. The chance coincidences stay with it, and that is what sets it apart from entangled pairs.",
  },
};

demo("ghost", () => {
  const canvas = $("g-view");
  const { pixels, reach } = GHOST;
  let run;
  let playing = !still;
  let dirty = true;
  let owed = 0;
  let sinceDrawn = 0;
  let shown = null; // the pair drawn last, with its age
  let lit = 1; // seconds since the last click
  const tiles = [0, 1].map(() => Object.assign(document.createElement("canvas"), { width: pixels, height: pixels }));

  const show = () => {
    const [source, plane] = [picked("g-source"), picked("g-plane")];
    $("g-delta-o").value = `${(+$("g-delta").value).toFixed(2)} mm`;
    $("g-story").textContent = STORIES[source][plane];
    $("g-blur").textContent = run.blur ? `${run.blur.toFixed(2)} mm` : "no image";
    $("g-genuine").textContent = `${(100 * run.genuine).toFixed(run.genuine > 0 && run.genuine < 0.1 ? 1 : 0)}%`;
    $("g-product").textContent = run.pairs.product.toFixed(2);
    $("g-verdict").textContent = run.pairs.product < 0.995 ? "below 1, so entangled" : run.pairs.product < 1.005 ? "at the limit of 1" : "above 1";
    $("g-key").textContent = picked("g-show") === "less"
      ? "Bars: kept photons in each column of the camera, less those expected by chance. Line: what they tend to."
      : "Bars: kept photons in each column of the camera. Line: what they tend to. Dashed: what chance alone would give.";
  };
  const restart = () => {
    run = new GhostRun({ source: picked("g-source"), plane: picked("g-plane"), object: picked("g-object"), delta: +$("g-delta").value });
    owed = 0;
    shown = null;
    if (still) run.fire(100000);
    show();
    dirty = true;
  };

  /** One picture of the camera, a tile with a pixel for each of the camera's, scaled to its brightest pixels. */
  const paint = (tile, picture) => {
    const c = tile.getContext("2d");
    const image = c.createImageData(pixels, pixels);
    const top = Math.max(Float64Array.from(picture).sort()[Math.floor(0.997 * picture.length)], 1);
    for (let i = 0; i < pixels; i++) {
      for (let j = 0; j < pixels; j++) {
        const v = Math.min(Math.max(picture[i * pixels + j] / top, 0), 1);
        const q = 4 * ((pixels - 1 - j) * pixels + i);
        image.data[q] = image.data[q + 1] = image.data[q + 2] = Math.round(255 * v ** 0.8);
        image.data[q + 3] = 255;
      }
    }
    c.putImageData(image, 0, 0);
  };
  const place = (w, h) => {
    const small = w < 620;
    const gutter = small ? 16 : Math.min(48, 0.04 * w);
    const room = h - 70; // above the buttons
    if (small) {
      const gap = 14;
      const lower = Math.min(room * 0.56 - 26, w - 2 * gutter);
      const upper = Math.min(room * 0.44 - 26, (w - 2 * gutter - gap) / 2);
      const middle = (w - gap) / 2;
      return { small, object: [middle - upper, 28, upper], every: [middle + gap, 28, upper], kept: [(w - lower) / 2, 28 + upper + 30, lower] };
    }
    const side = Math.min(room - 44, (w - 2 * gutter) / 3.35);
    const spare = w - 2 * gutter - 3 * side;
    const top = 32 + (room - 44 - side) / 2;
    const gap = Math.min(spare * 0.3, 40);
    const between = Math.min(spare - gap, side * 0.6);
    const left = (w - 3 * side - gap - between) / 2;
    return { small, object: [left, top, side], every: [left + side + between, top, side], kept: [left + 2 * side + between + gap, top, side] };
  };

  const draw = () => {
    dirty = false;
    $("g-kept").textContent = count(run.clicks);
    $("g-sent").textContent = count(run.sent);
    const { c, w, h } = chartOn(canvas);
    c.fillStyle = "#000";
    c.fillRect(0, 0, w, h);
    const at = place(w, h);
    const less = picked("g-show") === "less";
    const inside = ([x0, y0, side], [x, y]) => [x0 + ((x + reach) / (2 * reach)) * side, y0 + ((reach - y) / (2 * reach)) * side];
    const arrived = shown && shown.age < SHOWN ? shown : null;

    // The source stands between the object and the camera, where there is room to show it.
    if (!at.small) {
      const y = at.object[1] + at.object[2] / 2;
      const [from, to] = [at.object[0] + at.object[2], at.every[0]];
      const middle = (from + to) / 2;
      polyline(c, [[from, y], [to, y]], "#34323f", 1);
      const glow = c.createRadialGradient(middle, y, 0, middle, y, 22);
      glow.addColorStop(0, "rgb(255 255 255 / 0.9)");
      glow.addColorStop(0.25, "rgb(255 255 255 / 0.35)");
      glow.addColorStop(1, "rgb(255 255 255 / 0)");
      c.fillStyle = glow;
      c.fillRect(middle - 22, y - 22, 44, 44);
    }
    // The object is a plate with openings. Behind it, one detector takes whatever comes through.
    const [ox, oy, side] = at.object;
    c.fillStyle = "#26242f";
    c.fillRect(ox, oy, side, side);
    c.fillStyle = "#b9b5c6";
    for (const [x0, x1, y0, y1] of run.object) {
      const [a, b] = [inside(at.object, [x0, y1]), inside(at.object, [x1, y0])];
      c.fillRect(a[0] - 0.25, a[1] - 0.25, b[0] - a[0] + 0.5, b[1] - a[1] + 0.5); // touching openings leave no seam
    }
    c.imageSmoothingEnabled = false;
    [[tiles[0], at.every, run.every], [tiles[1], at.kept, run.picture(less)]].forEach(([tile, [x, y, size], picture]) => {
      paint(tile, picture);
      c.drawImage(tile, x, y, size, size);
      polyline(c, [[x, y], [x + size, y], [x + size, y + size], [x, y + size], [x, y]], "#34323f", 1);
    });
    if (arrived) {
      const mark = (box, spot, bright) => {
        const [x, y] = inside(box, spot);
        if (x < box[0] || x > box[0] + box[2] || y < box[1] || y > box[1] + box[2]) return;
        c.beginPath();
        c.arc(x, y, 5, 0, 2 * Math.PI);
        for (const [style, width] of [["#000", 5], [bright ? "#fff" : "#8b8798", 2]]) {
          c.strokeStyle = style;
          c.lineWidth = width;
          c.stroke();
        }
      };
      mark(at.object, arrived.first, arrived.click);
      mark(at.every, arrived.second, arrived.click);
      if (arrived.click) mark(at.kept, arrived.second, true);
    }
    c.font = SANS;
    c.textBaseline = "alphabetic";
    c.textAlign = "left";
    c.fillStyle = "#f1eff6";
    const names = at.small ? ["The object", "Camera, every photon", "Camera, with a click"] : ["The object, and a detector behind it", "The camera, every photon", "The camera, with a click"];
    [at.object, at.every, at.kept].forEach(([x, y, size], i) => {
      c.fillText(i === 2 && less ? `${names[i]}, less chance` : names[i], x, y - 9);
      if (i !== 0) return;
      c.beginPath(); // the lamp lights with each click
      c.arc(x + size - 6, y - 13, 5, 0, 2 * Math.PI);
      c.fillStyle = lit < 0.12 ? "#fff" : "#34323f";
      c.fill();
      c.fillStyle = "#f1eff6";
    });
    chart(less);
  };
  const chart = (less) => {
    const { c, w, h } = chartOn($("g-chart"));
    const { counted, expected } = run.columns();
    const every = run.columns(run.every).counted;
    const chance = every.map((v) => (v * run.clicks) / Math.max(run.sent, 1));
    const bars = less ? counted.map((v, i) => v - chance[i]) : counted;
    const line = less ? expected.map((v, i) => v - run.byChance[i] * run.sent) : expected;
    const top = Math.max(...bars, ...line, 1) * 1.06;
    const low = Math.min(0, less ? Math.max(Math.min(...bars, ...line), -top) : 0);
    const y = (v) => h - 2 - ((Math.max(v, low) - low) / (top - low)) * (h - 6);
    const step = w / pixels;
    c.fillStyle = "#8b8798";
    bars.forEach((v, i) => c.fillRect(i * step + 0.5, Math.min(y(v), y(0)), step - 1, Math.abs(y(v) - y(0))));
    polyline(c, [[0, y(0)], [w, y(0)]], "#5d5a6b", 1);
    if (!less) polyline(c, Array.from(run.byChance, (v, i) => [(i + 0.5) * step, y(v * run.sent)]), "#a9a6b6", 1.5, [4, 4]);
    polyline(c, Array.from(line, (v, i) => [(i + 0.5) * step, y(v)]), "#fff", 2);
  };

  playButton($("g-play"), playing, (p) => (playing = p));
  $("g-again").addEventListener("click", restart);
  $("g-form").addEventListener("submit", (e) => e.preventDefault());
  $("g-form").addEventListener("input", (e) => {
    if (e.target.name === "g-rate") return;
    if (e.target.name !== "g-show") return restart();
    show();
    dirty = true;
  });
  restart();
  whileVisible(canvas, (seconds) => {
    if (resize(canvas)) dirty = true;
    if (playing) {
      owed += seconds * +picked("g-rate");
      const n = Math.floor(owed);
      owed -= n;
      sinceDrawn += seconds;
      lit += seconds;
      if (shown) shown.age += seconds;
      if (n > 0) {
        const was = run.clicks;
        const pair = run.fire(n);
        if (run.clicks > was) lit = 0;
        if (sinceDrawn >= 1 / DRAWN) {
          shown = { ...pair, age: 0 };
          sinceDrawn = 0;
        }
      }
      dirty = true;
    }
    if (dirty) draw();
  });
});
