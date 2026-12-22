// Every demo, in the order of the gallery's tabs. A new one is a file of its own and a line in each list here.

import bell from "./bell.js";
import blochOscillations from "./bloch-oscillations.js";
import hongOuMandel from "./hong-ou-mandel.js";
import pathIntegral from "./path-integral.js";
import referenceFrames from "./reference-frames.js";
import tunnelling from "./tunnelling.js";
import zeno from "./zeno.js";

export const demos = [tunnelling, bell, pathIntegral, hongOuMandel, referenceFrames, blochOscillations, zeno];
export const find = (name) => demos.find((demo) => demo.name === name);
