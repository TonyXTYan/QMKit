// One demo at a time. Each tab has its own address (#hydrogen), so a demo can be linked, a reload stays put, and Back goes to the
// one before. A demo is built when it is first opened. Closed, it stands still where it was, and gives its drawing memory back.

const builders = new Map();
const built = new Set();
let current = null;

/** Registers what builds the demo of the tab `name`. */
export function demo(name, build) {
  builders.set(name, build);
}
const panel = (name) => document.getElementById(`demo-${name}`);
const tab = (name) => document.getElementById(`tab-${name}`);

function open(name) {
  if (name === current) return;
  if (current) {
    panel(current).hidden = true;
    // A canvas keeps its pixels while it is hidden, some tens of megabytes for a WebGL one on a sharp screen. Each demo sizes
    // and draws its own again as soon as it shows.
    for (const canvas of panel(current).querySelectorAll("canvas")) canvas.width = canvas.height = 1;
  }
  current = name;
  panel(name).hidden = false;
  for (const other of builders.keys()) {
    tab(other).setAttribute("aria-selected", String(other === name));
    tab(other).tabIndex = other === name ? 0 : -1;
  }
  for (const note of document.querySelectorAll("[data-for]")) note.hidden = !note.dataset.for.split(" ").includes(name);
  document.title = `${tab(name).textContent} · QMKit demos`;

  // The row of tabs scrolls sideways where it does not fit. Centre the open one, and go up to the demo's top if it is above.
  const row = tab(name).parentElement;
  row.scrollLeft = tab(name).offsetLeft - (row.clientWidth - tab(name).offsetWidth) / 2;
  const top = row.previousElementSibling.offsetHeight;
  if (scrollY > top) scrollTo(0, top);
  if (!built.has(name)) {
    built.add(name);
    builders.get(name)();
  }
}

/** Shows the demo the address names, or the first, and follows the address from then on. Call it once every demo is registered. */
export function start() {
  const row = document.querySelector('[role="tablist"]');
  const names = Array.from(row.children, (e) => e.id.slice("tab-".length));
  const follow = () => open(names.includes(location.hash.slice(1)) ? location.hash.slice(1) : names[0]);
  addEventListener("hashchange", follow);
  // A tab is a link, so the browser changes the address by itself, or opens another window where a modifier key asks for one.
  row.addEventListener("click", (e) => {
    if (e.target !== row && !(e.altKey || e.ctrlKey || e.metaKey || e.shiftKey)) open(e.target.id.slice("tab-".length));
  });
  // The arrow keys move along the row without leaving a step in the history for each demo passed on the way.
  row.addEventListener("keydown", (e) => {
    if (e.key === " ") {
      e.preventDefault(); // it would scroll the page, and a link by itself opens only with Enter
      e.target.click();
      return;
    }
    const at = names.indexOf(current);
    const to = { ArrowRight: at + 1, ArrowLeft: at - 1, Home: 0, End: names.length - 1 }[e.key];
    if (to === undefined || e.altKey || e.ctrlKey || e.metaKey) return;
    e.preventDefault();
    const name = names[(to + names.length) % names.length];
    location.replace(`#${name}`);
    open(name);
    tab(name).focus({ preventScroll: true });
  });
  follow();
}
