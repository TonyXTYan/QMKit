---
date: 2026-12-24
status: settled
---
All labs share one look, which comes from `demos/kit/style.js` and from nowhere else.

- Tony asked for the same themes throughout. Before, eight files set colours and fonts.
- Dark is what a visitor meets first, whatever their system prefers. A button on each page switches to light, and the browser remembers it.
- A new style is one entry in that file. Which looks to add is Tony's choice.
- Phase keeps its colours in every style, because there a colour is a meaning. The other exceptions are listed in [The look](../../../docs/demos.md#the-look).
- `tests/js/style.test.mjs` fails if another file sets a colour or a font.
