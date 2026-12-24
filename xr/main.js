// The script of every scene's own page, which names its scene on <body data-scene="…">. tools/xr_pages.mjs writes those pages.

import { page } from "./page.js";

// Only this page's own scene, by the address that an import of it written out would have: tools/fresh.mjs marks this file with it too.
const { scene } = document.body.dataset;
try {
  page((await import(new URL(`./${scene}.js${new URL(import.meta.url).search}`, import.meta.url).href)).default, document.querySelector(".demo"));
} catch (e) {
  document.querySelector(".failed").hidden = false; // what the page says too when this script itself does not come
  throw e;
}
