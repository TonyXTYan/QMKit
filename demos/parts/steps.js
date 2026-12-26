// A lab in several steps, each a small lab of its own that hands over its simulation, its picture, its chart, its words and its hand. The setting `chapter` picks one of them, and a
// frame says in `chapter` which one it is from.

import { canvas } from "../kit/pictures.js";

/**
 * `all` has for each step
 *   simulate(params, { random }), draw(c, state), course(c, box, theme, frame, params), tell(frame, params), readings(frame)
 *   hand      what a hand can do in its picture, if anything: `down`, `move`, `up`, `cancel`, `key`, `lift`
 */
export function steps(all, { label, chart }) {
  const of = (state) => all[state.frame.chapter];
  const hand = { cursor: "grab", scroll: "free" };
  for (const name of ["down", "move", "up", "cancel", "over", "leave", "lift", "key"]) hand[name] = (what, state, own) => of(state).hand?.[name]?.(what, state, own) ?? false;
  return {
    simulate: (params, tools) => all[params.chapter].simulate(params, tools),
    readings: (frame) => all[frame.chapter].readings(frame),
    tell: (frame, params) => all[frame.chapter].tell(frame, params),
    pictures: {
      stage: canvas((c, state) => of(state).draw(c, state), { hand, label }),
      chart: canvas((c, { frame, params, w, h, theme }) => all[frame.chapter].course(c, [6, 4, w - 12, h - 8], theme, frame, params), { label: chart }),
    },
  };
}
export const only = (...names) => ({ chapter }) => names.includes(chapter);
export const within = ([x, y, w, h], p) => p.x >= x && p.x <= x + w && p.y >= y && p.y <= y + h;
