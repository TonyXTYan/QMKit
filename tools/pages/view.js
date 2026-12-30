// The menu behind the circle, on every page: colours as the device has them, light or dark, and the style, Modern or Academic. dressed() in parts.mjs has the script that dresses the page,
// and hears of a choice here by the event "change". A workbench with settings of its own for these gives `window.viewChoices`, with get(name) and set(name, value).
// A lab whose graphics can be set gives `window.labGraphics`, and the menu then has a row for that too: `levels`, of which "auto" is one, get() for the one that was chosen, now() for
// the one that it is drawn on, set(level), and on(f), which calls f when any of this changes. The lab keeps the choice. why(), if it has that, says in a sentence why no level would help
// just now, or gives "": the menu then has that sentence in place of the levels.
{
  const ROWS = [["colours", "Colours", [["system", "System"], ["light", "Light"], ["dark", "Dark"]]], ["look", "Style", [["modern", "Modern"], ["academic", "Academic"]]]];
  const root = document.documentElement;
  const SAYS = "View: colours and style";
  let menu = null, button = null;
  let pressed = false; // while a finger or a button is down in the menu nothing in it moves, or the press would land beside what it was meant for
  const GRAPHICS = { auto: "Automatic", lowest: "Lowest", low: "Low", medium: "Medium", high: "High" };
  const now = (name) => name === "graphics" ? window.labGraphics.get() : window.viewChoices?.get(name) ?? (name === "look" ? root.dataset.look : root.dataset.colours);
  // Under the circle, or over it where there is no room below. The menu is a child of the page itself, since a bar may cut off what stands out of it.
  const place = () => {
    const at = button.getBoundingClientRect(), high = menu.offsetHeight + 6;
    menu.style.top = `${at.bottom + high > innerHeight && at.top > high ? at.top - high : at.bottom + 6}px`;
    menu.style.right = `${Math.max(8, root.clientWidth - at.right)}px`;
  };
  const row = ([name, words, all]) => `<div class="row" data-row="${name}" role="radiogroup" aria-label="${words}"><span class="which">${words}</span><div class="its">${
    all.map(([value, its]) => `<label><input type="radio" name="${name}" value="${value}"><span>${its}</span></label>`).join("")}</div></div>`;
  // The lab comes after the page, so its row is made when the menu first opens with the lab there.
  const graphics = () => {
    const lab = window.labGraphics;
    if (!lab || menu.querySelector(".level")) return;
    menu.insertAdjacentHTML("beforeend", `${row(["graphics", "Graphics", lab.levels.map((it) => [it, GRAPHICS[it] ?? it])])}<p class="level" role="status"></p>`);
    const its = menu.querySelector('[data-row="graphics"]');
    const tell = () => {
      if (pressed) return; // it is told again after the press
      check(); // the choice may come from another tab while the menu is open
      const why = lab.why?.() ?? "";
      its.hidden = Boolean(why) && !its.contains(document.activeElement); // not from under somebody's fingers: it goes when they leave
      menu.querySelector(".level").textContent = why || (lab.get() === "auto" ? `Drawn on ${(GRAPHICS[lab.now()] ?? lab.now()).toLowerCase()} now, by how fast this computer is.` : "For every lab, until you choose another.");
      if (!menu.hidden) place(); // it is as high now as what it says
    };
    its.addEventListener("focusout", ({ relatedTarget }) => { if (!its.contains(relatedTarget)) tell(); });
    lab.on(tell);
    menu.tell = tell;
  };
  const check = () => { for (const it of menu.querySelectorAll("input")) it.checked = it.value === now(it.name); };
  const show = (on) => {
    pressed = false;
    if (on) graphics();
    menu.hidden = !on;
    button.setAttribute("aria-expanded", String(on));
    if (!on) return;
    check();
    menu.tell?.();
    place();
  };
  const make = () => {
    menu = Object.assign(document.createElement("div"), { className: "view", hidden: true });
    menu.setAttribute("role", "group");
    menu.setAttribute("aria-label", "View");
    menu.innerHTML = ROWS.map(row).join("");
    menu.addEventListener("change", ({ target: { name, value } }) => (name === "graphics" ? window.labGraphics.set(value) : window.viewChoices?.set(name, value)));
    menu.addEventListener("pointerdown", () => { pressed = true; });
    for (const type of ["pointerup", "pointercancel"]) addEventListener(type, () => {
      if (pressed) setTimeout(() => { // the click comes after this
        if (!pressed) return;
        pressed = false;
        if (!menu.hidden) menu.tell?.();
      }, 100);
    }, true);
    document.body.append(menu);
    for (const type of ["scroll", "resize"]) addEventListener(type, () => { if (!menu.hidden) place(); }, { passive: true });
  };
  document.addEventListener("click", (e) => {
    const its = e.target.closest?.(".look");
    if (!its) {
      if (menu && !menu.hidden && !menu.contains(e.target)) show(false);
      return;
    }
    e.stopPropagation(); // a workbench has another use for its own circle
    button = its;
    if (!menu) make();
    const open = menu.hidden;
    show(open);
    if (open && !e.detail) menu.querySelector(":checked")?.focus(); // opened from the keyboard
  }, true);
  document.addEventListener("keydown", (e) => {
    if (e.key !== "Escape" || !menu || menu.hidden) return;
    e.preventDefault();
    show(false);
    button.focus();
  });
  document.addEventListener("focusin", ({ target }) => { if (menu && !menu.hidden && target !== button && !menu.contains(target)) show(false); });
  const name = () => {
    for (const it of document.querySelectorAll(".look")) {
      it.title = SAYS;
      it.setAttribute("aria-label", SAYS);
      if (!it.hasAttribute("aria-expanded")) it.setAttribute("aria-expanded", "false");
    }
  };
  if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", name);
  else name();
}
