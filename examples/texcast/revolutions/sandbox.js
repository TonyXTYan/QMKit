// The film as a sandbox, in the live deck: it plays through by itself, stops where it is told to, and goes on from there. While it stands, TeXCast's own explore panel
// (E) has the scene's sliders, a drag turns the camera, and a link leads to the lab that the scene comes from. A film or a PDF of the deck has none of this.
// On a computer that is too slow for it, the same film plays as a video.

/** The second at which each step of the deck comes to rest, as in revolutions.tex. */
export const RESTS = [0, 4.1, 7.8, 11, 15, 18.2, 23.2, 27.4, 30];
/** The lab that each step comes from, by its address on QMKit's site, and its name. */
export const LABS = [
  null, ["double-slit", "Double slit"], ["sculptor", "Orbital sculptor"], ["sculptor", "Orbital sculptor"], ["bell", "Bell test"], ["quantum-field", "Quantum field"],
  ["symmetry", "Symmetry"], ["teleportation", "Teleportation"], ["teleportation", "Teleportation"],
];
/** What the row with the ways to the scenes before and after calls each step. */
export const NAMES = ["Eight scenes", "Wave–particle duality", "Superposition", "Measurement", "Entanglement", "Quantum fields", "Gauge fields", "Quantum information", "QMKit"];
/** The second of each step at which its sliders show most. Someone who comes to look around gets there, and not to the step's end, where the next scene has begun to take over. */
export const MOMENTS = [0, 2.6, 7.7, 10.4, 14.8, 16.9, 20, 26.2, 30];
/** From when to when each slider shows well, in the steps in which it does not always (measured: its two ends, drawn side by side through the scene). Before that some act on a part of
 * their range, as the number of looks does while the film has made only a few. One that is moved at any other second of its scene takes the film to the moment above. */
export const SHOWS = {
  separation: { 2: [1, 3.9] }, wavelength: { 2: [1.5, 3.9] }, levels: { 3: [6.3, 7.8] }, clock: { 3: [6.1, 7.8] }, looks: { 4: [10.2, 11] }, pairs: { 5: [12.4, 15] },
  turned: { 5: [12.4, 15] }, quanta: { 6: [15.9, 18.2] }, mass: { 6: [15.6, 18.2] }, twist: { 7: [19.7, 20.9] }, quality: { 8: [25.2, 27.4] }, line: { 8: [25.6, 27.4] },
};
const SITE = "https://tonyxtyan.github.io/QMKit/demo/";
/**
 * Whether people look at the deck, and need its buttons, or TeXCast films it. `bar` is TeXCast.bar, which stills and a PDF do without. `opened` is the address the page was opened at:
 * TeXCast films a deck at ?controls=none. A page of a site is for people, whatever it says. What does not count is bar.list: a browser keeps someone's choice of TeXCast's own buttons
 * for all decks of a site, and with none of those the film's buttons are needed all the same.
 */
export function attended(bar, opened, site = false) {
  if (!bar) return false;
  return site || (bar.deck.length > 0 && !/[?&]controls=none\b/i.test(opened ?? ""));
}
/**
 * Where someone comes in who was watching the film elsewhere up to the second `t`, as in the address ?t=7.4: at that second, and at the first scene's best moment if the film had hardly
 * begun or was over. Without a second, null.
 */
export function entrance(search) {
  const t = Number.parseFloat(new URLSearchParams(search).get("t"));
  if (Number.isNaN(t)) return null;
  return t > 0.5 && t < RESTS.at(-1) - 1 ? t : MOMENTS[1];
}

const BAR = 62; // the height that the buttons at the top take
/**
 * Where the sliders go in a window of this size, "beside" the picture or "under" it: where they leave the larger picture. It does not ask which scene is shown, so nothing moves from one
 * scene to the next.
 */
export function placeOf(width, height) {
  const [panel, column] = [width < 640 ? 220 : 142, width < 800 ? 304 : 364]; // what the panel takes, with the gaps round it
  const picture = (w, h) => Math.min(w, (h * 16) / 9);
  return picture(width - column, height - BAR) >= picture(width, height - BAR - panel) ? "beside" : "under";
}

const STYLE = `
.film-bar{position:fixed;top:14px;right:14px;left:14px;z-index:33;display:flex;flex-wrap:wrap;gap:8px;align-items:center;justify-content:flex-end;pointer-events:none;font:15px/1.2 system-ui,sans-serif;opacity:0;transition:opacity .25s}
.tc-awake .film-bar,.film-bar.on,.film-bar:focus-within{opacity:1}
.film-bar>*{pointer-events:auto}
.film-bar button,.film-bar a{min-height:40px;box-sizing:border-box;display:inline-flex;align-items:center;padding:8px 15px;border:1px solid #ffffff55;border-radius:9px;background:#000b;color:#f1eff6;font:inherit;text-decoration:none;cursor:pointer}
.film-bar button:hover,.film-bar a:hover{background:#222c}
.film-bar :focus-visible{outline:2px solid #f1eff6;outline-offset:2px}
.film-bar span{color:#a9a6b6}
.film-bar .home{order:-2;margin-right:auto}
body:not(.film-sliders) .film-bar .home{margin-right:0}
.film-bar [hidden]{display:none}
.film-scenes{display:flex;gap:8px;align-items:center}
.film-scenes span{flex:1;text-align:center;white-space:nowrap}
.film-bar .film-scenes{order:-1;width:20em;margin-right:auto}
#tc-explore .film-scenes{margin:0 0 9px;padding-bottom:9px;border-bottom:1px solid #fff3}
#tc-explore .film-scenes button{min-height:32px;padding:4px 10px;border:1px solid #fff3;border-radius:6px;background:none;color:#ddd;font:inherit;cursor:pointer}
#tc-explore .film-scenes button:hover{background:#fff1}
.film-scenes button:disabled{opacity:.35;cursor:default}
.film-video{position:absolute;inset:0;width:100%;height:100%;object-fit:contain;background:#000;z-index:30;cursor:pointer}
.film-watching #tc-explore{display:none}
html,body{background:#000}
.film-sliders .slide{max-width:100%;max-height:100%}
.film-sliders #deck{margin-top:${BAR}px;height:calc(100vh - ${BAR}px)}
.film-sliders #tc-explore .rows{display:grid;grid-template-rows:repeat(4,29px);align-items:center;column-gap:36px}
.film-sliders #tc-explore .row{margin:0;white-space:nowrap}
.film-beside #deck{width:calc(100vw - 364px)}
.film-under #deck{height:calc(100vh - ${BAR}px - var(--film-panel,0px))}
.film-under #tc-explore{right:0;left:0;margin:auto;width:min(920px,calc(100vw - 24px))}
@media (min-width:640px){.film-under #tc-explore .rows{grid-template:repeat(2,29px)/1fr 1fr}
.film-under #tc-explore .film-scenes{position:absolute;top:8px;right:0;left:0;width:290px;margin:auto;padding:0;border:0}
.film-under #tc-explore .hd{min-height:32px}}
@media (max-width:799px){.film-bar .hint{display:none}.film-beside #deck{width:calc(100vw - 304px)}.film-beside #tc-explore{width:280px}}
@media (max-width:639px){.film-bar .film-scenes{order:-3;width:100%}
body .film-bar.film-bar .home{margin-right:auto}}
@media (prefers-reduced-motion:reduce){.film-bar{transition:none}}`;

/** The step that a second of the video belongs to. */
export const stepAt = (t) => RESTS.findIndex((rest) => t <= rest + 1e-3) + 1 || RESTS.length;
/** Where the video goes for a step: to its best moment if it stands, and to its start if it plays. The start is a frame past the end of the step before, which that step still holds. */
export const secondOf = (step, playing) => (playing ? RESTS[step - 2] + 0.02 : MOMENTS[step - 1]);

/**
 * Takes a video from second to second. A server that gives files only from their start leaves nowhere to go in some browsers. Then the whole file is fetched, once, before the first
 * jump, and the video goes to the last second that was asked for meanwhile. `to(time)` jumps, `at()` is the second that is shown or on its way, and `stop()` lets go of everything.
 */
export function jumps(video, file, { get = fetch, urls = URL } = {}) {
  let target = null; // where to, until the video is there
  let busy = false; // on the way there. One run does all the jumps that are asked for meanwhile
  let going = null;
  let whole = null; // the address of the fetched file
  let gone = false;
  const reach = () => (video.seekable.length ? video.seekable.end(video.seekable.length - 1) : 0);
  /** When the video's length is known, and with it where it can go. */
  const known = () => new Promise((resolve, reject) => {
    video.addEventListener("loadedmetadata", resolve, { once: true });
    video.addEventListener("error", reject, { once: true });
  });
  const load = async () => {
    const answer = await get(file);
    if (!answer.ok) throw new Error(`${file}: ${answer.status}`);
    const blob = await answer.blob();
    if (gone) return;
    whole = urls.createObjectURL(blob);
    const on = !video.paused; // as someone left it while the file was on its way
    const there = known();
    video.src = whole;
    await there;
    if (on && !gone) video.play().catch(() => {});
  };
  const go = async () => {
    busy = true;
    try {
      while (target !== null && !gone) {
        if (!video.readyState) await known();
        else if (!whole && reach() < Math.min(target, video.duration) - 0.1) await load();
        else {
          video.currentTime = Math.min(target, video.duration);
          target = null;
        }
      }
    } catch {
      target = null; // it stays where it is, and the next jump may try again
    } finally {
      busy = false;
    }
  };
  return {
    at: () => target ?? video.currentTime,
    to(time) {
      target = time;
      if (!busy) going = go();
      return going;
    },
    stop() {
      gone = true;
      if (whole) urls.revokeObjectURL(whole);
    },
  };
}

/**
 * Puts the bar on the page. `deck` is TeXCast.deck, `now()` the second that is shown, and `prepare(say, patient)` works out what the scenes need and gives a promise: false if this
 * computer is too slow. `film` is the address of the video, if there is one, and `able` whether the browser can draw the scenes at all. It gives back `held()`, whether the film
 * stands because someone stopped it, `ready()`, `playing()`, `watching()`, whether it is the video that shows, and `destroy()`.
 */
export function sandbox({ deck, now, prepare, film, able }) {
  const slide = deck.pos.slide;
  const id = JSON.parse(deck.slides[slide].dataset.tweens).find((it) => it.kind === "component").tween;
  const style = document.head.appendChild(document.createElement("style"));
  style.textContent = STYLE;
  const bar = document.body.appendChild(document.createElement("div"));
  bar.className = "film-bar on";
  const [button, lab, words, instead, custom] = ["button", "a", "span", "button", "button"].map((tag) => document.createElement(tag));
  bar.append(words, lab, instead, custom, button);
  // A page of a site says in its head where it belongs, <link rel="home" href="../" title="QMKit">, and gets a way back there
  const site = document.querySelector('link[rel="home"]');
  if (site) bar.prepend(Object.assign(document.createElement("a"), { className: "home", href: site.href, textContent: site.title }));
  // The way to the other scenes. It stands in the panel with the sliders, and in the bar while there is no panel
  const scenes = document.createElement("div");
  scenes.className = "film-scenes";
  scenes.setAttribute("role", "group");
  scenes.setAttribute("aria-label", "Scenes");
  const [before, name, after] = ["button", "span", "button"].map((tag) => scenes.appendChild(document.createElement(tag)));
  [before.textContent, after.textContent] = ["‹", "›"];
  name.setAttribute("aria-live", "polite");
  for (const [to, what, by] of [[before, "Previous scene", -1], [after, "Next scene", 1]]) {
    to.type = "button";
    to.title = what;
    to.setAttribute("aria-label", what);
    to.addEventListener("click", (e) => {
      e.stopPropagation();
      go(shown() + by);
    });
  }
  const panel = document.getElementById("tc-explore"); // TeXCast's own, with the sliders
  button.type = instead.type = custom.type = "button";
  custom.textContent = "Customise";
  custom.title = "Show the sliders (E)";
  instead.textContent = "Try it live";
  lab.target = "_blank";
  lab.rel = "noopener";
  bar.addEventListener("click", (e) => e.stopPropagation());

  let state = "getting ready"; // then "resting" at the end of a step, "playing" or "stopped"
  let entry = entrance(location.search); // the second to begin at, with the sliders at hand
  let wanted = Boolean(site) && entry === null && !matchMedia("(prefers-reduced-motion: reduce)").matches; // to play, as soon as all is worked out: a page of a site does by itself
  let frame = 0;
  let video = null; // on a slow computer
  let jump = null; // its way from scene to scene
  let progress = [0, 1];
  let from = null; // { time, at }: going on by our own clock after a stop
  let stood = 0; // the second at which it was stopped
  let had = {}; // what the sliders said
  let going = false; // to another scene, by a button or because one is over
  const rest = () => RESTS[deck.pos.step - 1];
  /** The step whose scene is on the screen. The first step is only the dark before the film. */
  const shown = () => (video ? stepAt(jump.at()) : deck.pos.step);
  const show = () => {
    const at = shown();
    const home = panel && !panel.hidden && !video ? panel.querySelector(".hd") : null;
    if (home ? home.nextSibling !== scenes : scenes.parentNode !== bar) {
      const focus = scenes.contains(document.activeElement) ? document.activeElement : null;
      if (home) home.after(scenes);
      else words.before(scenes);
      focus?.focus();
    }
    // The sliders stand beside the picture or under it, and not on it
    const place = home && placeOf(innerWidth, innerHeight);
    document.body.classList.toggle("film-sliders", home !== null);
    for (const it of ["beside", "under"]) document.body.classList.toggle(`film-${it}`, place === it);
    scenes.hidden = !video && state === "getting ready";
    name.textContent = at > 1 ? `${NAMES[at - 1]}, ${at - 1} of ${RESTS.length - 1}` : NAMES[0];
    before.disabled = at <= 2;
    after.disabled = at >= RESTS.length;
    instead.hidden = !video || !able;
    custom.hidden = !panel?.hidden || video !== null || state === "getting ready" || state === "playing"; // the way back to the sliders. While the film plays, "Pause and explore" is
    if (video) {
      words.textContent = video.paused ? (able ? "This computer is slow at drawing it live, so this is a video" : "This browser has no WebGL 2, so this is a video") : "";
      words.hidden = !words.textContent;
      words.className = "";
      button.textContent = !video.paused ? "Pause" : video.ended ? "Play again" : "Play";
      lab.hidden = true;
      bar.classList.toggle("on", video.paused);
      return;
    }
    const last = deck.pos.step === RESTS.length;
    words.textContent = state === "getting ready" ? `Working out the scenes, ${progress.join(" of ")}` : state === "stopped" ? "Drag to turn it" : "";
    words.hidden = !words.textContent;
    words.className = state === "stopped" ? "hint" : ""; // a phone has no room for it
    button.textContent = { "getting ready": wanted ? "Starts soon" : "Play", resting: last ? "Play again" : "Play", playing: "Pause and explore", stopped: "Carry on" }[state];
    const to = LABS[deck.pos.step - 1];
    lab.hidden = state !== "stopped" || !to;
    if (to) [lab.href, lab.textContent] = [`${SITE}${to[0]}/`, `${to[1]} lab`];
    bar.classList.toggle("on", state !== "playing");
  };
  const change = (to) => {
    state = to;
    show();
  };
  const user = (values) => deck.setUser(slide, values ? { [id]: values } : {});
  function run(at) {
    frame = 0;
    if (state !== "playing") return;
    if (from) {
      const t = Math.min(from.time + (at - from.at) / 1000, rest());
      user({ time: t });
      if (t >= rest()) {
        from = null;
        user(null);
      }
    } else if (now() >= rest() - 1e-6) {
      if (deck.pos.step === RESTS.length) return change("resting");
      going = true; // by itself
      deck.next();
      going = false;
      show();
    }
    frame = requestAnimationFrame(run);
  }
  function play() {
    if (state === "getting ready") {
      wanted = true;
      return show();
    }
    deck.explore(false);
    if (state === "stopped") {
      from = { time: now(), at: performance.now() };
      settle();
    } else if (deck.pos.step === RESTS.length) deck.show(slide, 1, true);
    change("playing");
    frame ||= requestAnimationFrame(run);
  }
  /** The film stands at the second `time` of the scene that is shown, with the sliders at hand, unless someone has just put them away. */
  function stop(time = Math.min(now(), RESTS.at(-1))) {
    const away = state === "stopped" && panel?.hidden;
    from = null;
    stood = time;
    state = "stopped";
    had = deck.user(slide)[id] ?? {};
    user({ ...had, time });
    if (!away) deck.explore(true);
    show();
  }
  /** To the scene of a step: it plays on from there if the film is playing, and otherwise stands at its best moment. */
  function go(step) {
    if (step < 2 || step > RESTS.length) return;
    if (video) {
      jump.to(secondOf(step, !video.paused)).then(show);
      return show();
    }
    const on = state === "playing";
    going = true;
    deck.show(slide, step, true);
    going = false;
    if (!on) return stop(MOMENTS[step - 1]);
    playFrom(step);
  }
  /** The deck is at its step's end at once, however far it was on its own way there, since our clock has the time now. */
  function settle() {
    going = true;
    deck.show(slide, deck.pos.step, true);
    going = false;
  }
  function playFrom(step) {
    settle();
    from = { time: RESTS[step - 2] ?? 0, at: performance.now() };
    user({ time: from.time });
    show();
  }
  /** After a slider or Reset: the second has to be one at which the picture shows what was changed. */
  function changed() {
    if (state !== "stopped" || going) return;
    const values = deck.user(slide)[id] ?? {};
    const moved = Object.keys(values).find((k) => k !== "time" && values[k] !== had[k]);
    had = { ...values };
    const window = SHOWS[moved]?.[deck.pos.step];
    let time = Number(values.time ?? stood); // Reset takes the sliders back, and the film stays where it stands
    if (window && (time < window[0] || time > window[1])) time = MOMENTS[deck.pos.step - 1];
    stood = time;
    if (time !== values.time) user({ ...values, time });
  }
  addEventListener("texcast:param", changed);
  // Whoever opens the panel (E) wants the sliders to do something, so the film stops, or goes from a scene's end to its best moment
  const opened = new MutationObserver(() => {
    if (!panel.hidden && !video && state === "playing") stop();
    else if (!panel.hidden && !video && state === "resting") stop(MOMENTS[deck.pos.step - 1]);
    else show();
    // Whoever closed it from inside, or plays on from there, goes on from the button that is left
    if (panel.hidden && inside && !video) (custom.hidden ? button : custom).focus();
  });
  let inside = false; // whether the keyboard is in the panel
  const moved = (e) => (inside = panel !== null && panel.contains(e.target));
  addEventListener("focusin", moved);
  if (panel) opened.observe(panel, { attributes: true, attributeFilter: ["hidden"] });
  addEventListener("resize", () => show());
  // Over the panel the picture has what that leaves
  const measured = new ResizeObserver(() => document.body.style.setProperty("--film-panel", `${panel.offsetHeight + 24}px`));
  if (panel) measured.observe(panel);
  /** The video in place of the drawing. If it cannot be had, the drawing plays all the same, as well as it can. */
  function watch() {
    video = Object.assign(document.createElement("video"), { className: "film-video", muted: true, playsInline: true, preload: "auto", src: film });
    jump = jumps(video, film);
    for (const what of ["play", "pause", "ended", "timeupdate", "seeked"]) video.addEventListener(what, () => {
      if (!video) return;
      follow();
      show();
    });
    video.addEventListener("click", (e) => {
      e.stopPropagation();
      button.click();
    });
    video.addEventListener("error", () => {
      unwatch();
      if (able) return ready();
      [words.textContent, words.hidden, button.hidden, lab.hidden] = ["This film needs WebGL 2, which this browser does not have", false, true, true];
    });
    deck.slides[slide].append(video);
    document.body.classList.add("film-watching"); // the sliders are no use to a video
    if (wanted) video.play().catch(show);
    else if (entry !== null) enter();
    show();
  }
  /** The deck goes along with the video, so that an arrow key starts from the scene that is on the screen. */
  function follow() {
    if (video.seeking || shown() === deck.pos.step) return;
    going = true;
    deck.show(slide, shown(), true);
    going = false;
  }
  function unwatch() {
    jump?.stop();
    video?.pause();
    video?.remove();
    video = null;
    document.body.classList.remove("film-watching");
  }
  /** Brings someone in at the second that the address asks for, and only once. */
  function enter() {
    const time = entry;
    entry = null;
    try {
      history.replaceState(null, "", location.pathname + location.hash);
    } catch { /* a page in a frame of its own may not */ }
    if (video) {
      entry = time; // if there is no video to be had, the drawing begins there
      return jump.to(time).then(() => {
        if (video?.readyState) entry = null;
        show();
      });
    }
    going = true;
    deck.show(slide, stepAt(time), true);
    going = false;
    stop(time);
  }
  function ready() {
    change("resting");
    if (entry !== null && !wanted) return enter();
    if (wanted) play();
  }
  async function begin(patient) {
    change("getting ready");
    const quick = await prepare((...so) => {
      progress = so;
      if (!gone) show();
    }, patient);
    if (gone) return;
    if (quick || !film) ready();
    else watch();
  }
  button.addEventListener("click", () => {
    if (video) return video.paused ? video.play().catch(show) : video.pause();
    return state === "playing" ? stop() : play();
  });
  // The sliders of the scene that is shown. The dark before the film has none, so there it is the first scene's
  custom.addEventListener("click", () => {
    if (state === "stopped" && deck.pos.step > 1) deck.explore(true);
    else go(Math.max(deck.pos.step, 2));
    show();
    panel.querySelector(".x").focus(); // this button is gone now
  });
  instead.addEventListener("click", () => {
    unwatch();
    wanted = true;
    deck.show(slide, 1, true);
    begin(true);
  });
  // P, but only from the film's own buttons and sliders: a letter that works from anywhere gets in the way of those who speak to their computer
  const key = (e) => {
    if (e.defaultPrevented || !(bar.contains(e.target) || panel?.contains(e.target))) return;
    if ((e.key === "p" || e.key === "P") && !e.ctrlKey && !e.metaKey && !e.altKey) button.click();
  };
  addEventListener("keydown", key);
  // A step to another scene, by a key or a click: with the sliders at hand it comes to that scene's best moment
  const stepped = ({ detail }) => {
    if (going || detail.step === detail.from?.step) return;
    if (video) return deck.pos.step > 1 ? go(deck.pos.step) : jump.to(0).then(show);
    if (state === "playing") return playFrom(deck.pos.step);
    if (state !== "stopped") return show();
    if (deck.pos.step > 1) stop(MOMENTS[deck.pos.step - 1]);
    else change("resting");
  };
  addEventListener("texcast:show", stepped);

  let gone = false;
  begin(false);
  return {
    held: () => state === "stopped",
    playing: () => state === "playing",
    ready: () => state !== "getting ready",
    watching: () => video !== null,
    destroy() {
      gone = true;
      unwatch();
      cancelAnimationFrame(frame);
      removeEventListener("keydown", key);
      removeEventListener("focusin", moved);
      removeEventListener("texcast:show", stepped);
      removeEventListener("texcast:param", changed);
      opened.disconnect();
      measured.disconnect();
      scenes.remove();
      document.body.classList.remove("film-sliders");
      bar.remove();
      style.remove();
    },
  };
}
