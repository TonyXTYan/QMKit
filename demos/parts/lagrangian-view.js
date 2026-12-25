// The Lagrangian in the views that have no board to draw on: where it stands beside or under the picture, and what a hand does there. lagrangian.js says what is lit. The sandbox and the levels have
// it on their sheet, which grows with the drawing: see equation-sheet.js.

import { FERMIONS, VERTICES, kindOf, vertexOf } from "./standard-model.js";
import { alike, drawTerms } from "./equation-sheet.js";
import { keyHigh } from "./diagram-colours.js";
import { inside, room } from "./standard-model-view.js";

const { max, min } = Math;

/** The room that is left to the picture, as a state of its own, and where the sheet stands: { inner, box, beside }. `box` is null if there is no room for it. */
export function besides(state) {
  const [x, y, w, h] = room(state);
  if (!state.frame.lagrangian) return { inner: state, box: null };
  const key = keyHigh(state.params.colours, w); // under both
  if (w >= 900 && h >= 330) {
    const wide = min(max(0.31 * w, 300), 460);
    return { inner: { ...state, key, w: state.w - wide }, box: [x + w - wide + 2, y, wide - 10, h], beside: true };
  }
  const high = min(max(0.15 * h, 44), 96);
  if (h - high - 6 < 300) return { inner: state, box: null };
  return { inner: { ...state, key, room: (state.room || 0) + high + 6 }, box: [x + 8, y + h - high, w - 16, high], beside: false };
}
const isOpen = (state) => state.keep.open === state.params.view;

/** Draws a view with `picture(c, state)` in the room that is left to it, and the Lagrangian beside it. */
export function withTerms(c, state, picture) {
  const { inner, box, beside } = besides(state);
  const { keep, theme } = state;
  if (!box) {
    keep.sheet = null;
    return picture(c, state);
  }
  const open = !beside && isOpen(state);
  if (!open) picture(c, inner);
  const [x, y, w, h] = room(state);
  const place = open ? [x + 8, y, w - 16, h] : box;
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(...place);
  const over = keep.over ?? {};
  const lit = { ...alike(null), terms: new Set(over.terms ?? (over.term ? [over.term] : [])) };
  keep.sheet = drawTerms(c, place, theme, { ...state.frame.lagrangian, lit, beside, open });
  return undefined;
}
/** The hand of such a view, from its own: a press on a term shows its vertex or its particle, and pointing at one lights up what has it. `pointed(p, state)` gives the terms of a thing. */
export function termsHand(own, pointed) {
  const on = (p, state) => [...(state.keep.sheet ?? [])].reverse().find(([box]) => inside(p, box))?.[1] ?? null;
  const covers = (p, state) => {
    const { box, beside } = besides(state);
    return box && (inside(p, box) || (!beside && isOpen(state)));
  };
  return {
    down(p, state, view) {
      if (!covers(p, state)) return own(p, besides(state).inner, view);
      const of = on(p, state);
      if (of?.page) state.keep.open = of.page === "open" ? state.params.view : null;
      else if (["A", "g", "W", "Z", "H"].includes(of?.term)) view.set({ view: "particles", particle: of.term });
      else if (VERTICES.some((v) => v.id === of?.term)) {
        const fits = FERMIONS.includes(state.params.particle) && state.params.view === "particles" && vertexOf(of.term).lines.some((l) => l.some((code) => kindOf(code).id === state.params.particle));
        view.set({ view: "vertices", vertex: of.term, ...(fits ? { matter: state.params.particle } : {}) });
      }
      return true;
    },
    over(p, state) {
      const { keep } = state;
      const of = covers(p, state) ? on(p, state) : null;
      const now = of?.term ? { term: of.term } : state.frame.lagrangian && !covers(p, state) ? pointed(p, besides(state).inner) : null;
      if (JSON.stringify(now ?? null) === JSON.stringify(keep.over ?? null)) return false;
      keep.over = now ?? null;
      return true;
    },
  };
}
