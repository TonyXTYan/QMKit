// What a page can put beside a demo's picture: what it means, what to change and what comes out, made from the demo's own words and
// settings. Plain elements with class names and no styles; the gallery's style.css is one way to dress them.

import { STORY } from "./define.js";
import { playButton } from "./mount.js";

const make = (tag, name, parent, text) => {
  const e = document.createElement(tag);
  if (name) e.className = name;
  if (text !== undefined) e.textContent = text;
  parent?.append(e);
  return e;
};
/** Sets a text only where it changed, so that a selection in it survives. */
const put = (e, text) => e.textContent !== text && (e.textContent = text);
const follow = (view, show) => {
  view.on("frame", show);
  if (view.shown) show();
};

/** The title and a few sentences, one of which follows what is going on. */
export function words(view, parent, { heading = "h2" } = {}) {
  const box = make("div", "words", parent);
  make(heading, "", box, view.demo.title);
  for (const text of view.demo.words) {
    const p = make("p", "", box, text === STORY ? "" : text);
    if (text === STORY) follow(view, () => put(p, view.caption));
  }
  return box;
}

const tidy = (v) => String(+v.toPrecision(5));
/** A field for a number, with its unit after it. */
function box(parent, p) {
  const wrap = make("span", "exact", parent);
  const field = make("input", "", wrap);
  Object.assign(field, { type: "number", min: p.min, max: p.max, step: "any", inputMode: p.min < 0 ? "text" : "decimal" });
  if (p.unit) make("span", "", wrap, p.unit);
  return field;
}
let forms = 0;
/** A form with a control for each setting. It follows the settings when something else changes them. */
export function controls(view, parent) {
  const { demo } = view;
  const form = make("form", "controls", parent);
  const id = `qmkit${++forms}`;
  form.addEventListener("submit", (e) => e.preventDefault());
  const rows = Object.entries(demo.params).map(([name, p]) => {
    const label = () => (typeof p.label === "function" ? p.label(view.params) : p.label);
    const off = () => Boolean(p.off?.(view.params));
    const gone = () => Boolean(p.when && !p.when(view.params));
    if (p.kind === "choice") {
      const set = make("fieldset", "choice", form);
      const legend = make("legend", "", set, label());
      const inputs = p.options.map(([value, text]) => {
        const l = make("label", "", set);
        const input = Object.assign(make("input", "", l), { type: "radio", name: `${id}-${name}`, value: String(value) });
        input.dataset.param = name;
        make("span", "", l, text);
        input.addEventListener("input", () => change({ [name]: value }));
        return [input, value];
      });
      return () => {
        put(legend, label());
        set.disabled = off();
        set.hidden = gone();
        for (const [input, value] of inputs) input.checked = view.params[name] === value;
      };
    }
    const row = make("label", "slide", form);
    const words = make("span", "", row);
    const field = p.exact ? box(row, p) : null;
    const output = field ? null : make("output", "", row);
    const input = make("input", "", row);
    const scale = p.log ? { min: 0, max: 1000, step: 1 } : p;
    Object.assign(input, { type: "range", min: scale.min, max: scale.max, step: scale.step });
    input.dataset.param = name;
    // On a slider that goes by ratios, three digits are as fine as a hand is.
    const from = (s) => (p.log ? Math.min(Math.max(+(p.min * (p.max / p.min) ** (s / 1000)).toPrecision(3), p.min), p.max) : s);
    const to = (v) => (p.log ? Math.round((1000 * Math.log(v / p.min)) / Math.log(p.max / p.min)) : v);
    input.addEventListener("input", () => change({ [name]: from(+input.value) }));
    if (field) {
      field.dataset.exact = name;
      input.setAttribute("aria-label", label());
      field.addEventListener("change", () => {
        const v = Number(field.value);
        if (field.value !== "" && Number.isFinite(v)) change({ [name]: v });
        field.value = tidy(view.params[name]);
      });
    }
    return () => {
      const v = view.params[name];
      put(words, label());
      if (output) output.value = p.text(v, view.params);
      else if (document.activeElement !== field) field.value = tidy(v);
      if (+input.value !== to(v)) input.value = to(v);
      input.disabled = off();
      if (field) field.disabled = off();
      row.hidden = gone();
      row.classList.toggle("off", input.disabled);
    };
  });
  const show = () => rows.forEach((f) => f());
  const change = (params) => {
    view.set(params);
    show();
  };
  const presets = Object.entries(demo.presets);
  if (presets.length) {
    const row = make("div", "buttons inline", form);
    for (const [text, params] of presets) {
      const b = make("button", "", row, text);
      b.type = "button";
      b.addEventListener("click", () => change(params));
    }
  }
  show();
  view.on("frame", show);
  return form;
}

/** The result in large, a chart where there is one, the time where it can be chosen, and a list of figures. */
export function numbers(view, parent) {
  const { demo } = view;
  const box = make("div", "numbers", parent);
  const figure = make("div", "figure", box);
  const [value, unit] = [make("b", "", figure), make("span", "", figure)];
  figure.insertBefore(document.createTextNode(" "), unit);
  let bar = null;
  if (demo.pictures.chart) view.show(make("div", "chart", box), "chart");
  const key = make("p", "key", box);
  let time = null;
  if (demo.scrub) {
    const row = make("label", "slide", box);
    make("span", "", row, demo.scrub.label ?? "Time");
    const output = make("output", "", row);
    const input = make("input", "", row);
    Object.assign(input, { type: "range", min: 0, step: demo.scrub.step });
    input.dataset.param = "time";
    input.addEventListener("input", () => view.seek(+input.value));
    input.addEventListener("pointerdown", () => view.hold(true));
    for (const end of ["pointerup", "pointercancel", "change"]) input.addEventListener(end, () => view.hold(false));
    time = () => {
      output.value = demo.scrub.text(view.t, view.params);
      input.max = view.end;
      input.value = view.t;
    };
  }
  if (demo.bare) playButton(view, make("div", "buttons inline", box));
  const list = make("dl", "", box);
  const rows = new Map();
  follow(view, () => {
    const { frame, params } = view.shown;
    const told = demo.tell(frame, params);
    put(value, told.figure?.[0] ?? "");
    put(unit, told.figure?.[1] ?? "");
    if (told.bar) {
      if (!bar) {
        const e = make("div", "bar");
        e.setAttribute("aria-hidden", "true");
        figure.after(e);
        bar = [make("i", "", e), make("u", "", e)];
      }
      const share = (v) => `${(100 * Math.min(Math.max(v, 0), 1)).toFixed(1)}%`;
      bar[0].style.width = share(told.bar.value);
      bar[1].hidden = told.bar.mark === null;
      bar[1].style.left = share(told.bar.mark ?? 0);
    }
    key.hidden = !told.key;
    put(key, told.key ?? "");
    const now = told.rows ?? [];
    const named = new Set(now.map(([name]) => name));
    for (const [name, [row]] of rows) if (!named.has(name)) row.hidden = true; // a row whose name has changed, for one
    let above = null;
    for (const [name, text] of now) {
      if (!rows.has(name)) {
        const row = make("div", "", list);
        if (above) above.after(row);
        else list.prepend(row);
        make("dt", "", row, name);
        rows.set(name, [row, make("dd", "", row)]);
      }
      const [row, dd] = rows.get(name);
      row.hidden = text === null;
      put(dd, text ?? "");
      above = row;
    }
    time?.();
  });
  return box;
}

/** All three side by side. `heading` is the element of the title, "h2" unless told otherwise. */
export function panel(view, parent, options) {
  const box = make("div", "panel", parent);
  words(view, box, options);
  controls(view, box);
  numbers(view, box);
  return box;
}
