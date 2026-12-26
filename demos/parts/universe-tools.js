// The controls of demos/universe.js that settings and buttons can't be: a row for each force and each particle, with everything about it to choose, the strengths of the forces,
// and the numbers and the file for those who want them. Plain elements, in the site's own style. Only the site calls this, so it is also what keeps a universe over a reload.

import { GROUPS, FORCES_MOST, FIELDS, abelianOf, choices, fate, file, forceOf, isU1, latex, simpleOf } from "./universe.js";
import { massText } from "./universe-dark.js";
import { power } from "../kit/axes.js";
import { make, put, typing } from "../kit/controls.js";

/** 10^v with one digit, as 3 × 10¹⁶. */
const energy = (v) => {
  const [digit, e] = (10 ** (v - Math.floor(v))).toExponential(0).split("e").map(Number);
  return `${digit} × ${power(Math.floor(v) + e)}`;
};

const SLOT = "qmkit-universe-made";
const capital = (text) => text[0].toUpperCase() + text.slice(1);
const nameOf = (name) => capital(forceOf(name).words);

function button(parent, text, press, label) {
  const b = make("button", "", parent, text);
  b.type = "button";
  if (label) b.setAttribute("aria-label", label);
  b.addEventListener("click", press);
  return b;
}
/** A list that opens. `options` are `[value, words]`; it is made anew only when they change. */
function picker(parent, label, press) {
  const e = make("select", "", parent);
  e.setAttribute("aria-label", label);
  let now = "";
  e.addEventListener("change", () => press(e.value, e));
  return (options, value) => {
    const key = JSON.stringify(options);
    if (key !== now) {
      now = key;
      e.replaceChildren(...options.map(([v, words]) => Object.assign(document.createElement("option"), { value: v, textContent: words })));
    }
    if (e.value !== value) e.value = value;
  };
}

export function bench(view, parent) {
  parent.classList.add("bench");
  const act = (...what) => { view.act(...what); if (!view.playing) view.act("settle"); };
  const keep = keeper(act);

  const forces = part(parent, "Forces");
  const list = make("div", "rows", forces);
  const more = make("div", "line", forces);
  const kind = picker(more, "Kind of the new force", () => {});
  kind(GROUPS.map((g) => [g, g === "U(1)" ? "U(1), like electric charge" : g]), "U(1)");
  const adds = button(more, "Add a force", () => act("force", "add", more.querySelector("select").value));

  const matter = part(parent, "Particles");
  const chips = make("div", "chips", matter);
  const editor = make("div", "rows editor", matter);
  const lines = make("div", "line", matter);
  button(lines, "Add matter", () => act("put", {}, false));
  button(lines, "Add a scalar", () => act("put", {}, true));

  const deep = make("details", "", parent);
  make("summary", "", deep, "The numbers and the file");
  const inner = make("div", "sheet", deep);
  const show = [forceRows(list, act), chipRow(chips, act), fieldRows(editor, act), numbers(inner), filed(inner, view, act)];
  const follow = () => {
    const { frame } = view.shown;
    adds.disabled = Object.keys(frame.universe.group).length >= FORCES_MOST;
    for (const b of lines.children) b.disabled = Object.keys(frame.universe.fermions).length + Object.keys(frame.universe.scalars).length >= FIELDS;
    for (const f of show.slice(0, 3)) f(frame);
    if (deep.open) for (const f of show.slice(3)) f(frame);
    keep(frame);
  };
  deep.addEventListener("toggle", () => view.shown && follow());
  view.on("frame", follow);
  if (view.shown) follow();
}
function part(parent, title) {
  const e = make("section", "", parent);
  make("h3", "", e, title);
  return e;
}

/** A row for each force: its group, and how strong it is where the lines start. */
function forceRows(parent, act) {
  const rows = new Map();
  let gesture = 0;
  return ({ universe: { group, start }, forces }) => {
    for (const [name, it] of rows) if (!Object.hasOwn(group, name)) { it.row.remove(); rows.delete(name); }
    for (const [name, is] of Object.entries(group)) {
      if (!rows.has(name)) {
        const row = make("div", "force", parent);
        const head = make("div", "line", row);
        make("span", "name", head, nameOf(name));
        const pick = isU1(is) ? null : picker(head, `Group of the ${forceOf(name).words}`, (v) => act("force", "change", name, v));
        if (!pick) make("span", "fixed", head, is);
        const out = button(head, "×", () => act("force", "remove", name), `Take away the ${forceOf(name).words}`);
        out.className = "out-of";
        const slide = make("label", "slide", row);
        make("span", "", slide, "Weakness 1/α");
        const said = make("output", "", slide);
        const input = make("input", "", slide);
        Object.assign(input, { type: "range", min: 1, max: 160, step: 0.1 });
        input.setAttribute("aria-label", `1/α of the ${forceOf(name).words}`);
        input.addEventListener("pointerdown", () => gesture++);
        input.addEventListener("input", () => act("strength", name, +input.value, `slider ${name} ${gesture}`));
        rows.set(name, { row, pick, input, said, out });
      }
      const { pick, input, said, out } = rows.get(name);
      pick?.(GROUPS.filter((g) => !isU1(g)).concat(GROUPS.includes(is) ? [] : [is]).map((g) => [g, g]), is);
      const v = start.inverse[name];
      if (Math.abs(+input.value - v) > 0.05) input.value = v;
      const own = forces.find((f) => f.name === name);
      put(said, `${v.toFixed(1)}`);
      input.setAttribute("aria-valuetext", `${v.toFixed(1)}${own ? `, ${fate(own)}` : ""}`);
      out.disabled = Object.keys(group).length < 2;
    }
  };
}

/** A button for each particle, to pick it. */
function chipRow(parent, act) {
  let now = "";
  return ({ universe: u, picked }) => {
    const ids = [...Object.keys(u.fermions), ...Object.keys(u.scalars)];
    if (now !== ids.join()) {
      now = ids.join();
      parent.replaceChildren();
      for (const id of ids) button(parent, id, (e) => act("pick", e.currentTarget.getAttribute("aria-pressed") === "true" ? null : id), Object.hasOwn(u.scalars, id) ? `Scalar ${id}` : `Particle ${id}`).dataset.id = id;
    }
    for (const b of parent.children) b.setAttribute("aria-pressed", String(b.dataset.id === picked));
  };
}

/** Everything about the particle that is picked. */
function fieldRows(parent, act) {
  let now = "";
  let rows = [];
  const hint = make("p", "key", parent, "Pick a particle to change what it feels.");
  const box = make("div", "rows", parent);
  return ({ universe: u, picked, touched }) => {
    const spec = u.fermions[picked] ?? u.scalars[picked];
    const own = touched && spec;
    hint.hidden = Boolean(own);
    box.hidden = !own;
    if (!own) return;
    const key = JSON.stringify([picked, u.group]);
    if (key !== now) {
      now = key;
      box.replaceChildren();
      rows = [];
      const row = (words) => { const l = make("label", "line", box); make("span", "name", l, words); return l; };
      for (const name of simpleOf(u)) {
        const set = picker(row(nameOf(name)), `${picked} under the ${forceOf(name).words}`, (v) => act("alter", picked, { [name]: v === "1" ? null : v.startsWith("[") ? JSON.parse(v) : v }));
        rows.push((s) => {
          const all = choices(u.group[name]).map(([w, text]) => [typeof w === "string" ? w : JSON.stringify(w), w === "1" ? "doesn't feel it" : `as a ${text}`]);
          const is = s[name] === undefined ? "1" : typeof s[name] === "string" ? s[name] : JSON.stringify(s[name]);
          set(all.some(([w]) => w === is) ? all : [...all, [is, `as ${is}`]], is);
        });
      }
      for (const name of abelianOf(u)) {
        const l = row(`Charge ${forceOf(name).short}`);
        const wrap = make("span", "exact", l);
        const step = (k) => act("nudge", picked, name, k);
        button(wrap, "−", (e) => (e.preventDefault(), step(-1)), `Less charge ${forceOf(name).short}`);
        const field = make("input", "", wrap);
        Object.assign(field, { type: "text", inputMode: "text", autocomplete: "off" });
        field.setAttribute("aria-label", `Charge ${forceOf(name).short} of ${picked}, a whole number or a fraction such as 1/6`);
        field.addEventListener("change", () => act("alter", picked, { [name]: field.value.trim().replace("−", "-").replace(/^\+/u, "") || "0" }));
        button(wrap, "+", (e) => (e.preventDefault(), step(1)), `More charge ${forceOf(name).short}`);
        rows.push((s) => { const v = String(s[name] ?? 0); if (!typing(field) && field.value !== v) field.value = v; });
      }
      const l = row("Copies");
      const wrap = make("span", "exact", l);
      button(wrap, "−", (e) => (e.preventDefault(), act("more", picked, -1)), "One copy less");
      const n = make("output", "", wrap);
      button(wrap, "+", (e) => (e.preventDefault(), act("more", picked, 1)), "One copy more");
      rows.push((s) => put(n, String(s.copies ?? 1)));
      const last = make("div", "line", box);
      button(last, "Take it out", () => act("drop", picked));
      button(last, "Add its mirror partner", () => act("partner", picked));
    }
    for (const f of rows) f(spec);
  };
}

/** The table of charges, and every condition with what each particle brings. */
function numbers(parent) {
  const [a, b, c, d] = ["What each particle feels", "What each scale weighs", "One loop: dg/d ln μ = b g³/16π²", "What could be dark matter"].map((title) => {
    const e = make("div", "", parent);
    make("h3", "", e, title);
    return make("table", "readings", make("div", "sideways", e));
  });
  let was = "";
  return ({ fields, conditions, forces, meet, scales, gravity }) => {
    const sized = (name) => `${forceOf(name).short}${(scales?.[name]?.text ?? "1") === "1" ? "" : ` × ${scales[name].text}`}`;
    const key = JSON.stringify([fields.map((f) => [f.id, f.copies, f.reps, f.charges]), conditions, forces, meet, scales, gravity]);
    if (key === was) return;
    was = key;
    table(a, ["", ...forces.map((f) => f.short), "states", "copies", "mass of its own"], fields.map((f) => [f.id, ...forces.map((k) => (k.abelian ? f.charges[k.name].text : f.reps.find((r) => r.force === k.name)?.text ?? "1")), String(f.dim), String(f.copies), f.mass ? massText(f.mass) : ""]));
    table(b, ["", "sum", "from"], conditions.map((q) => [q.label, `${q.sum}${q.ok ? "" : q.kind === "global" ? ", odd" : ", not 0"}`, q.shares.map((s) => `${s.field} ${s.text}`).join(", ") || "nothing"]));
    table(d, ["", "", "because"], fields.map((f) => [f.id, f.dark ? { could: "it could", hardly: "hardly", no: "no" }[f.dark.grade] : "can't be told", f.dark?.why ?? "how these forces break decides it"]));
    table(c, ["", "b", "1/α at the start", "infinite at"], forces.map((f) => [f.short, f.later ? `${f.b}, above ${f.later.from} ${f.later.b}` : f.b, f.inverse.toFixed(2), [f.strong, f.landau].filter((v) => v !== null && Math.abs(v) < 99).map((v) => `${energy(v)} GeV`).join(", ") || "never"])
      .concat(meet.map((m) => [`${sized(m.one)} = ${sized(m.two)}`, "", m.inverse.toFixed(1), `equal at ${energy(m.log10)} GeV`]), gravity.end === null ? [] : [["gravity, 1/GE²", "", "", `1/α = 1 at ${energy(gravity.end)} GeV`]]));
  };
}
function table(e, head, rows) {
  e.replaceChildren();
  const top = make("tr", "", make("thead", "", e));
  for (const text of head) make("th", "", top, text).scope = "col";
  const body = make("tbody", "", e);
  for (const row of rows) {
    const tr = make("tr", "", body);
    row.forEach((text, k) => { const cell = make(k ? "td" : "th", "", tr, text); if (!k) cell.scope = "row"; });
  }
}

/** The universe as text: to copy, to save, to change by hand and to open. */
function filed(parent, view, act) {
  const e = make("div", "", parent);
  make("h3", "", e, "The universe as a file");
  const text = make("textarea", "", e);
  Object.assign(text, { rows: 9, spellcheck: false });
  text.setAttribute("aria-label", "The universe as JSON");
  const row = make("div", "line", e);
  const said = make("p", "key", e, "");
  said.setAttribute("role", "status");
  const copy = (what, words) => async () => {
    try {
      await navigator.clipboard.writeText(what());
      put(said, words);
    } catch {
      put(said, "This browser doesn't let a page copy. Select the text instead.");
    }
  };
  const take = (words) => {
    act("load", words);
    view.settled().then(() => { const { refused } = view.shown.frame; put(said, refused ? `That can't be opened: ${refused}.` : "Opened."); });
  };
  button(row, "Use this text", () => take(text.value));
  button(row, "Copy", copy(() => text.value, "Copied."));
  button(row, "Save", () => {
    const link = Object.assign(document.createElement("a"), { href: URL.createObjectURL(new Blob([text.value], { type: "application/json" })), download: "universe.json" });
    link.click();
    setTimeout(() => URL.revokeObjectURL(link.href), 1000);
  });
  const from = make("input", "", e);
  Object.assign(from, { type: "file", accept: ".json,application/json", hidden: true });
  from.addEventListener("change", async () => { const [it] = from.files; from.value = ""; if (it) take(it.size > 1e5 ? "" : await it.text()); });
  button(row, "Open", () => from.click());
  button(row, "Copy the Lagrangian (LaTeX)", copy(() => latex(view.shown.frame), "Copied, as LaTeX."));
  let was = "";
  return ({ universe }) => {
    const now = file(universe);
    if (now === was || typing(text)) return;
    was = now;
    text.value = now;
  };
}

/** What was made by hand comes back after a reload, in this tab of the browser, unless a new start has been made since. */
function keeper(act) {
  let last = null;
  try {
    const was = JSON.parse(sessionStorage.getItem(SLOT) ?? "null");
    if (was) act("load", JSON.stringify(was));
  } catch { /* nothing is kept here */ }
  return ({ touched, universe }) => {
    const now = touched ? universe : null;
    if (now === last) return;
    last = now;
    try {
      if (now) sessionStorage.setItem(SLOT, JSON.stringify(now));
      else sessionStorage.removeItem(SLOT);
    } catch { /* as above */ }
  };
}
