// The script of every scene's own page, which names its scene on <body data-scene="…">. tools/xr_pages.mjs writes those pages.

import { find } from "./all.js";
import { page } from "./page.js";

page(find(document.body.dataset.scene), document.querySelector(".demo"));
