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
const SITE = "https://tonyxtyan.github.io/QMKit/demo/";

const STYLE = `
.film-bar{position:fixed;top:14px;right:14px;z-index:33;display:flex;gap:8px;align-items:center;font:15px/1.2 system-ui,sans-serif;opacity:0;transition:opacity .25s}
.tc-awake .film-bar,.film-bar.on,.film-bar:focus-within{opacity:1}
.film-bar button,.film-bar a{min-height:40px;box-sizing:border-box;display:inline-flex;align-items:center;padding:8px 15px;border:1px solid #ffffff55;border-radius:9px;background:#000b;color:#f1eff6;font:inherit;text-decoration:none;cursor:pointer}
.film-bar button:hover,.film-bar a:hover{background:#222c}
.film-bar :focus-visible{outline:2px solid #f1eff6;outline-offset:2px}
.film-bar span{color:#a9a6b6}
.film-bar [hidden]{display:none}
.film-video{position:absolute;inset:0;width:100%;height:100%;object-fit:contain;background:#000;z-index:30;cursor:pointer}
.film-watching #tc-explore{display:none}
@media (prefers-reduced-motion:reduce){.film-bar{transition:none}}`;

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
  const [button, lab, words, instead] = ["button", "a", "span", "button"].map((tag) => document.createElement(tag));
  bar.append(words, lab, instead, button);
  button.type = instead.type = "button";
  instead.textContent = "Try it live";
  lab.target = "_blank";
  lab.rel = "noopener";
  bar.addEventListener("click", (e) => e.stopPropagation());

  let state = "getting ready"; // then "resting" at the end of a step, "playing" or "stopped"
  let wanted = false; // to play, as soon as all is worked out
  let frame = 0;
  let video = null; // on a slow computer
  let progress = [0, 1];
  let from = null; // { time, at }: going on by our own clock after a stop
  const rest = () => RESTS[deck.pos.step - 1];
  const show = () => {
    instead.hidden = !video || !able;
    if (video) {
      words.textContent = video.paused ? (able ? "This computer is slow at drawing it live, so this is a video" : "This browser has no WebGL 2, so this is a video") : "";
      words.hidden = !words.textContent;
      button.textContent = !video.paused ? "Pause" : video.ended ? "Play again" : "Play";
      lab.hidden = true;
      bar.classList.toggle("on", video.paused);
      return;
    }
    const last = deck.pos.step === RESTS.length;
    words.textContent = state === "getting ready" ? `Working out the scenes, ${progress.join(" of ")}` : state === "stopped" ? "Drag to turn it" : "";
    words.hidden = !words.textContent;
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
      deck.next();
    }
    frame = requestAnimationFrame(run);
  }
  function play() {
    if (state === "getting ready") {
      wanted = true;
      return show();
    }
    deck.explore(false);
    if (state === "stopped") from = { time: now(), at: performance.now() };
    else if (deck.pos.step === RESTS.length) deck.show(slide, 1, true);
    change("playing");
    frame ||= requestAnimationFrame(run);
  }
  function stop() {
    user({ ...deck.user(slide)[id], time: Math.min(now(), RESTS.at(-1)) });
    from = null;
    change("stopped");
    deck.explore(true);
  }
  /** The video in place of the drawing. If it cannot be had, the drawing plays all the same, as well as it can. */
  function watch() {
    video = Object.assign(document.createElement("video"), { className: "film-video", muted: true, playsInline: true, preload: "auto", src: film });
    for (const what of ["play", "pause", "ended"]) video.addEventListener(what, show);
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
    show();
  }
  function unwatch() {
    video?.pause();
    video?.remove();
    video = null;
    document.body.classList.remove("film-watching");
  }
  function ready() {
    change("resting");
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
  instead.addEventListener("click", () => {
    unwatch();
    wanted = true;
    deck.show(slide, 1, true);
    begin(true);
  });
  const key = (e) => {
    if ((e.key === "p" || e.key === "P") && !e.ctrlKey && !e.metaKey && !e.altKey) button.click();
  };
  addEventListener("keydown", key);
  // A step to another scene, by a key or a click, ends the stop
  const stepped = ({ detail }) => {
    if (detail.step === detail.from?.step) return;
    if (video) {
      video.pause();
      video.currentTime = Math.min(rest(), video.duration || 0);
      return;
    }
    if (state === "stopped") change("resting");
    else show();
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
      removeEventListener("texcast:show", stepped);
      bar.remove();
      style.remove();
    },
  };
}
