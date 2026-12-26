// What writes files for other programs, fetched when somebody first opens that part of the page: most visits never do. In a bundle, which is
// one file by itself, tools/bundle.mjs puts another in its place.

/** A promise of handoff-view.js. */
export const inside = () => import("./handoff-view.js");
