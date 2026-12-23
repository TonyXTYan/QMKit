// QMKit's demos as TeXCast components, qmkit-tunnelling and so on. In a slide:
//
//   \Component[in=figure,align=center,script=qmkit-demos.js,width=100,height=56,
//     params={energy=4.5,height=6,time=0.2},at={2}{time=0.6,duration=5}]{qmkit-tunnelling}
//
// The params are the demo's own settings and a few that every demo has (OWN below). TeXCast moves them between steps, draws the demo
// live in the player, and asks for the same picture as SVG for the PDF, which needs no browser.

import { demos } from "./all.js";
import { mount } from "./kit/mount.js";
import { still } from "./kit/still.js";

const DEGREE = Math.PI / 180;
const POINTS = 4.4; // points to the slide's millimetre: with 13-point words in a picture, about 8.5 pt on the slide
const OWN = ["time", "play", "seed", "theme", "picture", "points", "yaw", "pitch", "above", "sound"];
const yes = (v) => !["off", "false", "no", "0"].includes(String(v));

/** What a slide gives, sorted into the demo's settings and the rest. */
function sort(demo, values) {
  const params = { ...values };
  const own = {};
  for (const name of OWN) {
    if (name === "sound" && demo.params.sound) continue; // the eigenstate sandbox has a setting of that name
    if (params[name] !== undefined && params[name] !== "") own[name] = params[name];
    delete params[name];
  }
  const number = (name, by = 1) => (own[name] === undefined ? undefined : +own[name] * by);
  return {
    params, own, time: number("time") ?? null, seed: number("seed") ?? 1, theme: own.theme ?? "light", picture: own.picture ?? "stage",
    points: number("points") ?? POINTS,
    angles: Object.fromEntries([["yaw", number("yaw", DEGREE)], ["pitch", number("pitch", DEGREE)], ["above", number("above")]].filter(([, v]) => v !== undefined)),
  };
}

export const component = (demo) => ({
  svg(values, box) {
    const { params, time, seed, theme, picture, points, angles } = sort(demo, values);
    return still(demo, { params, seed, theme, picture, ...angles, time: time ?? undefined, width: box.width * points, height: box.height * points })
      .replace(/ width="[^"]*" height="[^"]*"/, ` width="${box.width}mm" height="${box.height}mm"`);
  },
  mount(element, values, box) {
    let was = sort(demo, values);
    const start = (it) => mount(element, demo, {
      params: it.params, time: it.time, seed: it.seed, theme: it.theme, picture: it.picture, units: box.width * it.points,
      play: it.own.play === undefined ? undefined : yes(it.own.play), hands: false, notices: false, sound: it.own.sound !== undefined && yes(it.own.sound), ...it.angles,
    });
    let view = start(was);
    return {
      update(values) {
        const now = sort(demo, values);
        if (["seed", "picture", "points"].some((k) => now[k] !== was[k])) {
          view.destroy();
          view = start(now);
        } else {
          if (now.own.sound !== was.own.sound) view.sound = now.own.sound !== undefined && yes(now.own.sound);
          if (now.theme !== was.theme) view.theme = now.theme;
          if (JSON.stringify(now.angles) !== JSON.stringify(was.angles)) view.look(now.angles);
          const moved = now.time !== was.time;
          if (moved && now.time !== null) view.pause();
          if (moved || JSON.stringify(now.params) !== JSON.stringify(was.params)) view.set(now.params, { time: moved ? now.time : null });
          if (now.own.play !== was.own.play && now.time === null) yes(now.own.play) ? view.play() : view.pause();
        }
        was = now;
      },
      destroy: () => view.destroy(),
      // The player sends a drag on the figure here, as shares of its size, and does not step the deck.
      ...(demo.pictures[was.picture]?.home && {
        drag: ({ phase, dx, dy }) => phase === "move" && view.turn(-dx * element.clientWidth * 0.006, dy * element.clientHeight * 0.005),
      }),
      view, // for tests, and for a deck's own scripts
    };
  },
});

/** Registers every demo with a TeXCast, the one on the page unless another is given. */
export function register(texcast = globalThis.TeXCast) {
  for (const demo of demos) texcast.component(`qmkit-${demo.name}`, component(demo));
}

