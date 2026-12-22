// The entry of dist/qmkit-demos.js, which tools/bundle.mjs makes: everything in index.js as window.QMKitDemos, and on a TeXCast deck
// every demo registered as a component.

import { register } from "./index.js";

export * from "./index.js";
if (typeof globalThis.TeXCast?.component === "function") register();
