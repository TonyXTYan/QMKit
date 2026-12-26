// What js_side.mjs does for polarisers.py.
import { chance, ladder, light, stages } from "../../../demos/parts/polarisers.js";

const real = (all) => [all.map(Number), all.map(() => 0)];

export default () => ({
  row: ({ start, pieces }) => { const all = stages(start, pieces); return real([...all.flat(), ...pieces.map((it, i) => chance(all[i], it))]); },
  steps: ({ between }) => real(stages(light("plain"), ladder(between)).slice(1).map(([power]) => power)),
});
