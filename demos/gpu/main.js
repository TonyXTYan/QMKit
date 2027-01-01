// The script of the benchmark page. What it does is in page.js and ramp.js, which the tests start by themselves.

import { begin } from "./page.js";
import { ramp } from "./ramp.js";

begin();
ramp(document.getElementById("ramp"), document.getElementById("ramped"));
