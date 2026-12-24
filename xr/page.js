// Puts a scene on its page: the picture with the way into the headset on it, and below it the words, the buttons and the figures.

import { controls } from "../demos/kit/controls.js";
import { SPEEDS, form, part } from "../demos/kit/advanced.js";
import { choice } from "../demos/kit/define.js";
import { Room } from "./kit/room.js";
import { usual } from "./settings.js";

const make = (parent, tag, more = {}) => {
  const e = Object.assign(document.createElement(tag), more);
  parent.append(e);
  return e;
};

export function page(scene, section) {
  const stage = make(section, "div", { className: "stage tall xr" });
  stage.dataset.theme = "dark";
  const canvas = make(stage, "canvas", { tabIndex: 0 });
  canvas.setAttribute("role", "img");
  canvas.setAttribute("aria-label", `${scene.title}. ${scene.flat}`);
  const door = make(stage, "div", { className: "door" });
  const enter = make(door, "button", { type: "button", className: "enter", textContent: "Enter VR", hidden: true });
  const news = make(door, "p", { className: "news" });
  news.setAttribute("role", "status");

  const panel = make(section, "div", { className: "panel" });
  const words = make(panel, "div", { className: "words" });
  make(words, "h1", { textContent: scene.title });
  make(words, "p", { textContent: scene.words[0] });
  const story = make(words, "p");
  for (const text of scene.words.slice(1)) make(words, "p", { textContent: text });
  const how = make(panel, "div", { className: "controls" });
  const buttons = make(how, "div", { className: "buttons inline" });
  for (const [title, text] of [["In a headset", scene.headset], ["On this page", scene.flat]]) {
    make(how, "h3", { textContent: title });
    make(how, "p", { textContent: text });
  }
  const out = make(panel, "div", { className: "readout" });
  const figure = make(out, "div", { className: "figure" });
  const [big, small] = [make(figure, "b"), make(figure, "span")];
  const list = make(out, "dl");

  let room;
  try {
    room = new Room(canvas, scene.make());
  } catch (e) {
    canvas.remove();
    news.textContent = e.message;
    how.remove();
    out.remove();
    return null;
  }

  // The advanced part, which starts out closed: the scene's own settings, its speed, how finely clouds are drawn, and a picture to keep.
  const follow = new Set();
  const onto = (parent, params, get, set) => controls(form(params, get, set, (_, f) => follow.add(f)), parent);
  const more = part(make(panel, "div", { className: "more" }), "advanced", "Advanced", (box) => {
    const mine = make(box, "div");
    make(mine, "h3", { textContent: "This scene's own" });
    const own = Object.fromEntries(Object.entries(scene.settings).map(([name, p]) => [name, { ...p, advanced: false }]));
    onto(mine, own, () => room.scene.given, (v) => room.scene.tune(v));
    make(mine, "button", { type: "button", textContent: "Back to the usual values" }).addEventListener("click", () => (room.scene.tune(usual(scene.settings)), follow.forEach((f) => f())));
    make(mine, "small", { textContent: "They hold in the headset as well." });

    const time = make(box, "div");
    make(time, "h3", { textContent: "Time" });
    onto(time, { speed: choice("Speed", SPEEDS.filter(([v]) => v <= 4), 1) }, () => ({ speed: room.speed }), ({ speed }) => (room.speed = speed));

    const look = make(box, "div");
    make(look, "h3", { textContent: "The picture" });
    if (room.cloudy) {
      onto(look, { sharp: choice("Clouds are drawn", [["auto", "As finely as keeps it smooth"], [0.4, "Coarsely"], [1, "At full resolution"]], "auto") }, () => ({ sharp: room.sharp ?? "auto" }), ({ sharp }) => (room.sharp = sharp === "auto" ? null : sharp));
      make(look, "small", { textContent: "On this page only. In a headset the picture has to keep up with your head." });
    }
    const said = make(look, "p", { className: "key" });
    said.setAttribute("role", "status");
    const keep = make(look, "button", { type: "button", textContent: "Save this picture" });
    keep.addEventListener("click", async () => {
      try {
        const file = await room.picture();
        const link = Object.assign(document.createElement("a"), { href: URL.createObjectURL(file), download: `qmkit-${scene.name}.png` });
        link.click();
        setTimeout(() => URL.revokeObjectURL(link.href), 1e4);
        said.textContent = `Saved, ${room.canvas.width} × ${room.canvas.height} pixels.`;
      } catch (e) {
        said.textContent = e.message;
      }
    });
    return () => follow.forEach((f) => f());
  });

  // The words and figures follow the scene, a few times a second.
  let shown = 0;
  let laid = "";
  const tell = () => {
    const now = performance.now();
    if (now - shown < 200) return;
    shown = now;
    more.follow();
    const { story: text = "", figure: [a = "", b = ""] = [], rows = [] } = room.scene.tell();
    for (const [e, v] of [[story, text], [big, a], [small, b]]) if (e.textContent !== v) e.textContent = v;
    const offered = room.buttons();
    const names = offered.map((it) => it.label).join("\n") + rows.map(([name]) => name).join("\n");
    if (names !== laid) {
      laid = names;
      const at = document.activeElement?.parentNode === buttons ? document.activeElement.textContent : null;
      buttons.replaceChildren(...offered.map((it) => Object.assign(document.createElement("button"), {
        // By its name: there may be more or fewer buttons since these were laid out, and one that is gone does nothing.
        type: "button", textContent: it.label, onclick: () => (room.buttons().find((b) => b.label === it.label)?.act(), (shown = 0)),
      })));
      if (at) [...buttons.children].find((b) => b.textContent === at)?.focus();
      list.replaceChildren(...rows.map(([name]) => {
        const row = document.createElement("div");
        make(row, "dt", { textContent: name });
        make(row, "dd");
        return row;
      }));
    }
    offered.forEach((it, i) => it.on !== undefined && buttons.children[i].setAttribute("aria-pressed", String(it.on)));
    rows.forEach(([, v], i) => {
      const cell = list.children[i].lastChild;
      if (cell.textContent !== v) cell.textContent = v;
    });
  };
  room.on("change", tell);

  const WITHOUT = "To stand inside this, open the page in a headset's browser, such as Safari on Apple Vision Pro.";
  const offer = async () => {
    const offered = await Room.offered();
    enter.hidden = !offered;
    if (!room.visit) news.textContent = offered ? "" : WITHOUT;
  };
  offer();
  navigator.xr?.addEventListener?.("devicechange", offer);
  enter.addEventListener("click", async () => {
    enter.disabled = true;
    try {
      await room.enter();
      news.textContent = "";
    } catch (e) {
      news.textContent = e.name === "NotAllowedError" ? "The headset was not allowed to open this. Press the button to try again." : `This did not open in the headset: ${e.message}`;
    }
    enter.disabled = Boolean(room.session);
  });
  room.on("session", () => {
    enter.disabled = Boolean(room.session);
    stage.classList.toggle("away", Boolean(room.session));
    if (room.session) return;
    const { rate, share, seconds } = room.visit;
    if (seconds > 2) news.textContent = `That was ${Math.round(rate)} pictures a second on average${share ? `, with the clouds drawn at ${Math.round(100 * share)}% of full resolution at the end` : ""}.`;
  });
  return room;
}
