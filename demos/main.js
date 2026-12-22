// The script of every demo's own page, which names its demo on <body data-demo="…">. tools/pages.mjs writes those pages.

import { find } from "./all.js";
import { place } from "./page.js";

place(find(document.body.dataset.demo), document.querySelector(".demo"));
