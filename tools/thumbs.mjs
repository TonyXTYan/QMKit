// Records the moving thumbnails of the demos' grid: demos/thumbs/<name>.webp, and <name>.still.webp for readers who want less motion.
// They are recorded ahead so that the grid runs no simulation at all. Run it for a new demo, or when a demo's look changes, and commit
// what it writes:
//
//     npm install --prefix /tmp/thumbs @resvg/resvg-js @expo-google-fonts/inter @expo-google-fonts/stix-two-text
//     node tools/thumbs.mjs --with /tmp/thumbs hydrogen bell      or --missing for those that have none
//
// It also needs ffmpeg with libwebp. Neither is needed for anything else here: a demo without a thumbnail gets a still in the grid.
//
// A demo can say what its thumbnail shows, as `thumb`, all of it optional:
//   from, to       times in the demo's own unit, or (params, end) => time. From 0 to twice its still if left out
//   log            true to spread the times evenly in their logarithm, for counts
//   params         settings that differ from the demo's own
//   seconds        how long it lasts, 5 if left out; `hold`, seconds more to stay on the last picture
//   fade           seconds over which the end turns into the beginning, 0.7 if left out, and 0 where the end is the beginning
//   width          how many points wide it is laid out, 400 if left out. More makes words and lines smaller

import { spawn } from "node:child_process";
import { existsSync, globSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { demos, find } from "../demos/all.js";
import { themes } from "../demos/kit/draw.js";
import { draw } from "../demos/kit/pictures.js";
import { Run } from "../demos/kit/run.js";
import { stillTime } from "../demos/kit/still.js";

const FPS = 10;
const [WIDTH, HEIGHT] = [512, 320]; // pixels
const out = join(dirname(fileURLToPath(import.meta.url)), "../demos/thumbs");

const args = process.argv.slice(2);
const at = args.indexOf("--with");
if (at < 0 || !args[at + 1]) throw new Error("say where the packages are: --with /tmp/thumbs (see the top of this file)");
const packages = join(resolve(args.splice(at, 2)[1]), "node_modules");
const { Resvg } = createRequire(join(packages, "x.js"))("@resvg/resvg-js");
const font = {
  loadSystemFonts: true, defaultFontFamily: "Inter", sansSerifFamily: "Inter", serifFamily: "STIX Two Text",
  fontFiles: globSync(join(packages, "@expo-google-fonts/*/400Regular*/*.ttf")),
};

/** The pictures, pixels all, as WebP files of one picture each. */
async function encode(frames, quality) {
  const folder = mkdtempSync(join(tmpdir(), "qmkit-thumb-"));
  try {
    await new Promise((done, fail) => {
      const it = spawn("ffmpeg", ["-v", "error", "-f", "rawvideo", "-pix_fmt", "rgba", "-s", `${WIDTH}x${HEIGHT}`, "-i", "-", "-pix_fmt", "yuv420p",
        "-c:v", "libwebp", "-quality", String(quality), "-compression_level", "6", "-f", "image2", join(folder, "%05d.webp")], { stdio: ["pipe", "inherit", "inherit"] });
      it.on("error", fail);
      it.on("close", (code) => (code ? fail(new Error(`ffmpeg stopped with ${code}`)) : done()));
      it.stdin.end(Buffer.concat(frames));
    });
    return readdirSync(folder).sort().map((file) => readFileSync(join(folder, file)));
  } finally {
    rmSync(folder, { recursive: true });
  }
}
const u24 = (v) => Buffer.from([v & 255, (v >> 8) & 255, v >> 16]);
const chunk = (name, ...parts) => {
  const data = Buffer.concat(parts);
  const size = Buffer.alloc(4);
  size.writeUInt32LE(data.length);
  return Buffer.concat([Buffer.from(name), size, data, Buffer.alloc(data.length % 2)]);
};
/**
 * One moving WebP that loops, with every picture whole. Encoders of moving WebP leave out what has changed little since the picture
 * before, and a phase that turns slowly then breaks into blocks.
 */
function moving(pictures) {
  const size = [u24(WIDTH - 1), u24(HEIGHT - 1)];
  const shown = [];
  for (const it of pictures) {
    if (shown.at(-1)?.it.equals(it)) shown.at(-1).n++;
    else shown.push({ it, n: 1 });
  }
  let at = 0;
  let ms = 0;
  const parts = shown.map(({ it, n }) => {
    if (it.toString("latin1", 12, 16) !== "VP8 ") throw new Error("a picture that is not plain lossy WebP");
    const lasts = Math.round((1000 * (at += n)) / FPS) - ms;
    ms += lasts;
    return chunk("ANMF", u24(0), u24(0), ...size, u24(lasts), Buffer.from([2]), it.subarray(12)); // 2: paint over what is there
  });
  return chunk("RIFF", Buffer.from("WEBP"), chunk("VP8X", Buffer.from([2, 0, 0, 0]), ...size), chunk("ANIM", Buffer.from([0, 0, 0, 255, 0, 0])), ...parts);
}
const mix = (a, b, s) => Buffer.from(a.map((v, i) => Math.round(v + (b[i] - v) * s)));

async function record(demo) {
  const { params, from = 0, to, log = false, seconds = 5, hold = 0, fade = 0.7, width = 400 } = demo.thumb;
  const run = new Run(demo, params, { seed: 1 });
  const value = (v) => (typeof v === "function" ? v(run.params, run.end) : v);
  const best = Math.min(stillTime(demo, run.params), run.end);
  const [start, end] = [value(from), Math.min(value(to) ?? 2 * best, run.end)];
  const n = Math.round(seconds * FPS);
  const time = (s) => (log ? start * (end / start) ** s : start + (end - start) * s);
  const picture = () => {
    const svg = draw(demo, run, { width, height: (width * HEIGHT) / WIDTH, theme: themes.dark });
    return Buffer.from(new Resvg(svg, { fitTo: { mode: "width", value: WIDTH }, font }).render().pixels);
  };
  const frames = [];
  const faded = Math.round(fade * FPS);
  // Where the end turns into the beginning it needs a few frames more than it shows. Where it is the beginning, one fewer.
  for (let i = 0; i < n; i++) {
    run.seek(time(fade ? i / (n - 1) : i / n));
    frames.push(picture());
  }
  for (let i = 0; i < Math.round(hold * FPS); i++) frames.push(frames[n - 1]);
  for (let i = 1; i <= faded; i++) frames.push(mix(frames[n - 1], frames[0], i / (faded + 1)));
  mkdirSync(out, { recursive: true });
  const nearest = log ? Math.log(best / start) / Math.log(end / start) : (best - start) / (end - start);
  const still = frames[Math.round(Math.min(Math.max(nearest, 0), 1) * (n - 1))];
  const file = moving(await encode(frames, 45));
  writeFileSync(join(out, `${demo.name}.webp`), file);
  writeFileSync(join(out, `${demo.name}.still.webp`), (await encode([still], 75))[0]);
  console.log(`${demo.name}: ${frames.length} pictures, ${Math.round(file.length / 1024)} KB`);
}

const wanted = args.includes("--missing") ? demos.filter((d) => !existsSync(join(out, `${d.name}.webp`))) : args.map((name) => {
  const demo = find(name);
  if (!demo) throw new RangeError(`no demo called "${name}"`);
  return demo;
});
for (const demo of wanted) await record(demo);
