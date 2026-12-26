// What js_side.mjs does for cooling.py.
import { Light, balance } from "../../../demos/parts/mot.js";

const real = (all) => [Array.from(all, Number), Array.from(all, () => 0)];
export default ({ qm, wasm }) => ({
  cooling: ({ setting, position, velocity }) => {
    const t = qm.cooling.trap(setting), best = qm.cooling.coldest(setting);
    return real([...t.rates(position, velocity), ...t.force(position, velocity), t.damping, t.stiffness, t.kT, best.detuning, best.kT]);
  },
  mot: ({ detuning, power, waist, doppler, zeeman, x, v }) => {
    if (wasm) return null;
    const light = new Light({ k: doppler, rate: 1 }, { detuning, power, gradient: 1, waist });
    light.zeeman = zeeman;
    light.at(...x, ...v);
    return real([...light.beams, balance({ coldest: 1 }, { detuning, power })]);
  },
});
