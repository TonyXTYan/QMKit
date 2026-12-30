// Records the moving picture on a WebXR scene's card: xr/thumbs/<name>.mp4 at 1024 × 640 and 60 pictures a second, and <name>.webp, a
// still of it. The clouds are worked out on a graphics card, so a browser with WebGL 2 has to draw them:
//
//     tools/build_site.sh /tmp/site && node tools/xr_film.mjs /tmp/site sculptor
//
// serves the site, prints an address, and once that is open in a browser takes the pictures from it and stops. It needs ffmpeg with
// libx264 and libwebp. The two files go on the branch assets-only: docs/demos.md, "Writing a lab". What the film shows is the scene's
// `film`: { seconds, start(scene), step(scene, share of the way) }.

import { spawn } from "node:child_process";
import { mkdirSync, readFileSync } from "node:fs";
import { createServer } from "node:http";
import { dirname, extname, join, normalize } from "node:path";
import { fileURLToPath } from "node:url";
import { find } from "../xr/all.js";

const [site, name, port = 8099] = process.argv.slice(2);
const scene = find(name);
if (!scene) throw new Error("usage: node tools/xr_film.mjs SITE SCENE [PORT]");
const [WIDTH, HEIGHT, FPS] = [1024, 640, 60];
const out = join(dirname(fileURLToPath(import.meta.url)), "../xr/thumbs");
mkdirSync(out, { recursive: true });

function encoder(file, ...options) {
  const it = spawn("ffmpeg", ["-y", "-v", "error", "-f", "rawvideo", "-pix_fmt", "rgba", "-s", `${WIDTH}x${HEIGHT}`, "-r", String(FPS), "-i", "-", "-vf", "vflip", ...options, file], { stdio: ["pipe", "inherit", "inherit"] });
  const closed = new Promise((done, fail) => it.on("error", fail).on("close", (code) => (code ? fail(new Error(`ffmpeg stopped with ${code}`)) : done())));
  return { add: (picture) => new Promise((done) => (it.stdin.write(picture) ? done() : it.stdin.once("drain", done))), end: () => (it.stdin.end(), closed) };
}
// As in tools/thumbs.mjs, apart from the picture being the other way up as it comes out of WebGL.
const film = encoder(join(out, `${name}.mp4`), "-vf", "vflip,scale=out_color_matrix=bt709:out_range=tv,format=yuv420p", "-c:v", "libx264", "-preset", "slower", "-crf", "21", "-refs", "4",
  "-colorspace", "bt709", "-color_primaries", "bt709", "-color_trc", "iec61966-2-1", "-color_range", "tv", "-movflags", "+faststart");
const many = Math.round(scene.film.seconds * FPS);
const typical = Math.round(many * (scene.film.still ?? 0.4));

const PAGE = `<!DOCTYPE html><meta charset="utf-8"><body style="margin:0;background:#000">
<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=STIX+Two+Text:ital,wght@0,400;0,500;1,400&display=swap">
<script type="module">
import { find } from "/xr/all.js";
import { Room } from "/xr/kit/room.js";
const { make, film } = find(${JSON.stringify(name)});
await document.fonts.load('20px "STIX Two Text"').catch(() => {});
await document.fonts.ready;
const canvas = Object.assign(document.createElement("canvas"), { width: ${WIDTH}, height: ${HEIGHT} });
document.body.append(canvas);
const scene = make();
const room = new Room(canvas, scene, { still: true });
room.playing = true;
film.start?.(scene);
const { gl } = room;
for (let i = 0; i < ${many}; i++) {
  film.step?.(scene, i / ${many});
  room.draw([room.camera()], null, { dt: i ? 1 / ${FPS} : 0, share: 1 });
  const picture = new Uint8Array(${4 * WIDTH * HEIGHT});
  gl.readPixels(0, 0, ${WIDTH}, ${HEIGHT}, gl.RGBA, gl.UNSIGNED_BYTE, picture);
  await fetch("/picture", { method: "POST", body: picture });
}
document.title = "done";
</script>`;
const KINDS = { ".js": "text/javascript", ".css": "text/css", ".html": "text/html" };
let n = 0;
const server = createServer((ask, answer) => {
  if (ask.method === "POST") {
    const parts = [];
    ask.on("data", (d) => parts.push(d)).on("end", async () => {
      const picture = Buffer.concat(parts);
      await film.add(picture);
      if (n++ === typical) {
        const still = encoder(join(out, `${name}.webp`), "-frames:v", "1", "-pix_fmt", "yuv420p", "-c:v", "libwebp", "-quality", "80", "-compression_level", "6");
        await still.add(picture);
        await still.end();
      }
      answer.end("ok");
      if (n < many) return;
      await film.end();
      console.log(`${name}: ${n} pictures`);
      server.close();
      server.closeAllConnections();
    });
    return;
  }
  const path = normalize(new URL(ask.url, "http://localhost").pathname);
  if (path === "/") return void answer.setHeader("content-type", "text/html").end(PAGE);
  try {
    answer.setHeader("content-type", KINDS[extname(path)] ?? "application/octet-stream").end(readFileSync(join(site, path)));
  } catch {
    answer.writeHead(404).end();
  }
}).listen(port, "127.0.0.1", () => console.log(`open http://localhost:${port}/ in a browser`));
