// Where a demo's worker comes from when the demos are loaded as modules. In a bundle, tools/bundle.mjs puts another in its place, which
// starts the worker from the bundle's own text.

import { find } from "../all.js?v=a605257e84";

/** A worker that runs demos by name, or null where there can be none or it would not know this one. */
export function worker(demo) {
  if (typeof Worker === "undefined" || find(demo.name) !== demo) return null;
  try {
    return new Worker(new URL("./worker.js?v=a605257e84", import.meta.url), { type: "module" });
  } catch {
    return null;
  }
}
