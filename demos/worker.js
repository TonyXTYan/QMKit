// Runs one 2D scene off the page's own thread. The page asks for some steps and gets one frame back.

import { scenes } from "./sim.js";

export function engine(send) {
  let kind;
  let scene;
  let run;
  const frame = (data) => {
    const message = { run, t: scene.t, data: scene.texture(data), done: scene.t >= scene.tEnd };
    if (kind === "tunnelling") message.shares = scene.shares();
    else message.clicks = scene.clicks();
    send(message, [message.data.buffer]);
  };
  return ({ start, steps, data, run: id }) => {
    if (start) {
      run = id;
      kind = start.kind;
      scene = new scenes[kind](start.params);
      const { x, y, nx, ny, dx, dy } = scene.grid;
      const { edges, slits, expected, fringe, dt, tEnd } = scene;
      send({ run, scene: { grid: { x, y, nx, ny, dx, dy }, edges, slits, expected, fringe, dt, tEnd } }, []);
      frame();
    } else if (scene && id === run) {
      scene.advance(steps);
      frame(data);
    }
  };
}

// In a worker, wire it to messages. Imported by a page, this does nothing.
if (typeof WorkerGlobalScope !== "undefined" && globalThis instanceof WorkerGlobalScope) {
  const receive = engine((message, transfer) => postMessage(message, transfer));
  onmessage = (e) => receive(e.data);
}
