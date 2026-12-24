// The physics library as the demos call it, with the one that does the work left open. A demo imports `qm` from here and uses it as it would
// js/qmkit.js. What stands behind it while a run is at work is that run's own: see backends.js.

import * as js from "../../js/qmkit.js";

let now = js;
/** Every member of js/qmkit.js, from whichever library is at work. One that a library does not have comes from JavaScript. */
export const qm = Object.freeze(Object.defineProperties({}, Object.fromEntries(
  Object.keys(js).map((name) => [name, { enumerable: true, get: () => now[name] ?? js[name] }]),
)));
/** Calls `f` with `library` at work behind `qm`. Only until it returns: what it leaves for later is done by JavaScript. */
export function within(library, f) {
  const before = now;
  now = library ?? js;
  try {
    return f();
  } finally {
    now = before;
  }
}
