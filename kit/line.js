// The way from a page to a demo's run: messages go in and frames come back, as engine() in run.js has them. It makes no difference to
// the page whether the run is on its own thread or in a worker.

import { engine } from "./run.js?v=a605257e84";
import { worker } from "./thread.js?v=a605257e84";

/** The run at the other end: in a worker for a demo that says it is heavy, where workers can be had, and otherwise right here. */
export function connect(demo, receive, allowed) {
  const here = engine(() => demo, receive);
  const post = (message) => here(message);
  post.close = () => {};
  if (!demo.heavy) return post;
  let closed = false;
  const later = Object.assign((message) => setTimeout(() => closed || here(message)), { close: () => (closed = true) });
  const thread = allowed && worker(demo);
  if (!thread) return later;
  let first = null; // the message that starts the run, until something answers
  let to = (message) => thread.postMessage(message);
  thread.onmessage = (e) => {
    first = null;
    receive(e.data);
  };
  thread.onerror = (e) => {
    e.preventDefault?.();
    if (!first) return receive({ failed: e.message });
    to = later; // workers do not start here, on a page opened from a folder for one
    later(first);
    first = null;
  };
  return Object.assign((message) => {
    if (message.open) first = message;
    to(message);
  }, { close: () => (thread.terminate(), later.close()) });
}
