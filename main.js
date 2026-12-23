// The script of every demo's own page, which names its demo on <body data-demo="…">. tools/pages.mjs writes those pages.

import { find } from "./all.js?v=a605257e84";
import { place } from "./page.js?v=a605257e84";

place(find(document.body.dataset.demo), document.querySelector(".demo"));
