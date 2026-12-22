// Puts a demo on the gallery's page: its picture with its buttons, the panel below, its notes, and its tab. The demo itself knows
// nothing of this page, and this file knows nothing about any one demo.

import { mount } from "./kit/mount.js";
import { panel } from "./kit/panel.js";
import { demo as register } from "./tabs.js";

/** Settings survive a reload in this tab. */
const store = {
  read(name) {
    try {
      return JSON.parse(sessionStorage.getItem(`qmkit-${name}`) ?? "{}");
    } catch {
      return {}; // no storage here, so the defaults stand
    }
  },
  write(name, params) {
    try {
      sessionStorage.setItem(`qmkit-${name}`, JSON.stringify(params));
    } catch { /* as above */ }
  },
};

export const views = new Map();
export function place(demo) {
  const { name } = demo;
  const tab = Object.assign(document.createElement("a"), { id: `tab-${name}`, href: `#${name}`, textContent: demo.tab ?? demo.title });
  tab.setAttribute("role", "tab");
  tab.setAttribute("aria-controls", `demo-${name}`);
  tab.setAttribute("aria-selected", "false");
  document.querySelector('[role="tablist"]').append(tab);
  const section = Object.assign(document.createElement("section"), { id: `demo-${name}`, className: "demo", hidden: true });
  section.setAttribute("role", "tabpanel");
  section.setAttribute("aria-labelledby", `tab-${name}`);
  document.getElementById("notes").before(section);
  for (const [title, text] of demo.notes) {
    const note = Object.assign(document.createElement("div"), { hidden: true });
    note.dataset.for = name;
    note.append(Object.assign(document.createElement("h3"), { textContent: title }), Object.assign(document.createElement("p"), { textContent: text }));
    document.querySelector(".columns").append(note);
  }
  register(name, () => {
    const stage = document.createElement("div");
    stage.className = ["stage", demo.shape].filter(Boolean).join(" ");
    section.append(stage);
    const options = { buttons: !demo.bare, watch: section };
    let view;
    try {
      view = mount(stage, demo, { ...options, params: store.read(name) });
    } catch {
      stage.replaceChildren(); // settings kept from another version of the page
      view = mount(stage, demo, options);
    }
    panel(view, section);
    section.addEventListener("change", () => store.write(name, view.params));
    views.set(name, view);
  });
}
