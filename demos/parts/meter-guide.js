// The words beside demos/quantum-measurement.js: what goes on at the moment, and guided walkthroughs that point at what to look at and what to press.
// docs/measurement.md has the physics of each step.

import { STORY } from "../kit/define.js";

const { PI, abs, log2 } = Math;
const two = (v) => (Math.round(v * 100) / 100 || 0).toFixed(2).replace("-", "−");
const one = (v) => (abs(v) >= 10 ? v.toFixed(0) : v.toFixed(1)).replace("-", "−");
const share = (v) => `${Math.round(100 * v)}%`;

/** What each thing to try is there to show. */
const ABOUT = {
  "Squeeze a spin by looking": "Atoms that are each in both wells at once have Jz = 0, give or take √N/2. Every reading narrows that.",
  "Which well? A NOON state": "All atoms are left and right at once. The light turns by +90° for one half and by −90° for the other, so one reading tells which.",
  "Fade a cat of atoms": "Two bunches at once, with fringes between them. Look at the ball in the middle: what the light could tell apart has lost its fringes, before anybody reads it.",
  "One photon turns and tells nothing": "A single photon has no phase to shift. It turns the atoms, and its reading is noise.",
  "Too strong: the phase folds over": "The light has gone half way round for both halves, and is at the same place again. No reading can tell which well it was.",
  "Push instead, with squeezed light": "A push moves the light along y by an amount that goes with Jz. It never folds over, and squeezing takes noise from y.",
  "Atoms that trade places with photons": "All atoms are on the left and the light is dark. Each atom that goes over gives a photon, and those that are there already speed up the next.",
  "Weak pulses: the light sets the width": "Each pulse has far more noise than the atoms have spread. The estimates stay as wide as the light makes them, while P(Jz) narrows all the same.",
  "From a mixture to one split": "Every split is as likely as any other, and none has a phase to another. The readings alone make the atoms purer.",
  "The fastest way to one split": "The lab picks strength and angle anew for each pulse, so that it tells the most. The correlation stays high, where equal pulses would let it fall.",
  "Read while they tunnel": "The atoms go to and fro between the wells, and a reading only catches where they are at that moment.",
  "Watch a collapse": "Two thousand weak pulses make a current. The two balls are the same atoms, once by every single pulse and once by the equation for a steady current.",
  "Too few pulses for the limit": "The same strength in twelve pulses only. Each is strong enough to bend away from the straight line that the limit goes by, so the two balls part.",
  "Light that is never Gaussian": "Two photons in each pulse. Their readings have dark lines in between, and where those are tells more than the mean does. The limit knows the mean only.",
  "A hundred atoms, hardly watched": "The current is nearly all noise. The spin gets a little narrower, and Kalman's filter is as good as the state itself.",
  "Watched into a pure state": "From every split alike to one of them: the lowest chart shows Tr ρ² going up to 1.",
  "Half the light lost": "The detector sees half of the light. What the other half could have told is gone, and with it a part of the coherence.",
  "Tunnelling, watched": "The atoms swing between the wells while a weak current is read. The state follows the swing, and the average of the current does not.",
  "Repulsion keeps them on one side": "The atoms repel each other so much that tunnelling cannot even them out. They wobble on the side where they started.",
};

/** The estimate of the pulse that is shown, in words. */
const noise = (f, p) => 1 / (2 * p.amplitude * p.phase);
const sent = (n) => (f) => f.record.length >= n;
const press = (n) => (view) => {
  for (let i = 0; i < n; i++) view.act("send");
};
const put = (params) => (view) => view.set(params);

/**
 * Each step has a title, words, and `at`, what to point at: a setting by its name, the button that sends a pulse, or a part of the picture. `start` is where it begins: settings,
 * and a seed. Without it a step goes on from the one before. `want` says when a hand has done what the step asks for, and `make` does it.
 */
export const walkthroughs = (PLAIN) => {
  const START = { ...PLAIN, applies: "next", flight: "instant" };
  return {
    "How strong should a pulse be?": [
      { title: "A hundred atoms in two wells", at: "map", start: { params: START, seed: 2 }, text: "Each atom is in both wells at once. The grey bars are the chances P(Jz) of each split: Jz is 0, give or take √N/2 = 5. Below them, each column of the map shows which readings y that split gives. We now read these atoms three times from the same start, with a pulse that is too weak, one that is right and one that is too strong." },
      { title: "Too weak", at: "phase", want: (f, p) => p.phase <= 0.005, make: put({ phase: 0.003 }), ask: "Drag the strength down to about 0.003.", text: (f, p) => `The light turns by φm. An estimate Jₑₛₜ = y/(√2 αφ) has the noise σ = 1/(2αφ) = ${one(noise(f, p))}, and the atoms are only 5 wide. ${p.phase <= 0.005 ? "All columns of the map now look alike: whatever the split is, the reading is the same." : ""}` },
      { title: "Send the weak pulse", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `The estimate is ${one(f.here.guess)}, which is noise. The blue bars lie on the grey ones: the reading had a correlation of ${two(abs(f.here.correlation))} with Jz, so the state moved by r² = ${share(f.here.correlation ** 2)} of the way.` : "Watch the bars over the map. Grey is before the reading and blue is after it.") },
      { title: "About right", at: "phase", start: { params: { ...START, phase: 0.003 }, seed: 12 }, want: (f, p) => p.phase >= 0.04 && p.phase <= 0.065, make: put({ phase: 0.05 }), ask: "The same atoms again. Drag the strength up to about 0.05.", text: (f, p) => `The noise of the estimate is now σ = ${one(noise(f, p))}, ${noise(f, p) < 5 ? "less than" : "still more than"} the spread of the atoms. ${p.phase >= 0.04 ? "The map is a slanted band, so a reading picks out some of the splits." : ""}` },
      { title: "Send it", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `Now r = ${two(abs(f.here.correlation))}. The state has moved most of the way to the estimate, and its spread went from ${one(f.here.before.spread)} to ${one(f.last.spread)}. For Gaussian shapes 1/V goes up by 1/σ² with each pulse.` : "The dashed orange line turns a reading into an estimate: follow it from y to Jz.") },
      { title: "Too strong", at: "phase", start: { params: START, seed: 8 }, want: (f, p) => p.phase >= 0.3, make: put({ phase: 0.4 }), ask: "Once more the same atoms. Drag the strength up to 0.4.", text: (f, p) => `σ is only ${two(noise(f, p))} by the formula. But the mean reading is √2 α sin(φm), and the sine turns back at 90°, which is m = ${one(PI / 2 / p.phase)} here. ${p.phase >= 0.3 ? "The band has become a wave." : ""}` },
      { title: "One reading, several answers", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `The rings on the map are all the splits that fit this reading, and the blue bars show the atoms left at several of them. The straight line would have said ${one(f.here.guess)}. The state is right all the same, because it does not go by the line.` : "The line of the reading will cut the wave more than once.") },
      { title: "The strength to pick", at: "chart", start: { params: { ...START, panel: "tells" }, seed: 15 }, text: (f, p) => `This chart shows how many bits a pulse tells on average, against its strength and against the angle that is read. On the left the light's noise wins. On the right the curve stays about level: a stronger pulse reads more finely, but the phase folds, and the reading fits several splits. So the pulse to pick is the weakest one that gets to the top, which the ring marks. The dotted line is ½ log₂(1 + 4α²) = ${two(0.5 * log2(1 + 4 * p.amplitude ** 2))} bits, which no pulse with this α can pass. You find it under Plots, as What the next pulse tells.` },
    ],
    "A pulse that cannot tell left from right": [
      { title: "All left and all right", at: "entangled", start: { params: { ...START, preparation: "noon", phase: 0.0314 }, seed: 21 }, text: "A NOON state: all 100 atoms are on the left and on the right at once, so m = 50 or −50. The strength is π/N = 0.0314. The light turns by +90° for one half and by −90° for the other, and the map in the middle shows its two places, above and below." },
      { title: "One pulse is enough", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `The reading was ${two(f.last.reading)}, far from zero, and all atoms are on the ${f.last.mean > 0 ? "left" : "right"}. The estimate says ${one(f.here.guess)} and not ${f.last.mean > 0 ? "" : "−"}50, because at 90° the straight line is far off. The state knows better.` : "Look at the bars over the map: one of the two will go.") },
      { title: "Twice the strength", at: "phase", start: { params: { ...START, preparation: "noon", phase: 0.0314 }, seed: 22 }, want: (f, p) => abs(p.phase - 2 * PI / 100) < 0.0015, make: put({ phase: 0.0628 }), ask: "Drag the strength to 0.063, which is 2π/N.", text: (f, p) => (abs(p.phase - 0.0628) < 0.0015 ? "Both halves have gone half way round, one to the left and one to the right, and are at the same place. The light does not know the well, so there is nothing to read. The atoms and the light are not even entangled: the ball in the middle is as it was." : "Watch the two spots of the light in the middle column as the strength goes up.") },
      { title: "Send it", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `The reading was ${two(f.last.reading)}, and the atoms are left with ${share(f.chances[1][0])} and right with ${share(f.chances[1][100])}. A pulse of twice the strength has told nothing at all.` : "What do you expect the bars to do?") },
      { title: "The wrong question", at: "angle", start: { params: { ...START, preparation: "noon", phase: 0.0314 }, seed: 23 }, want: (f, p) => p.angle <= 5, make: put({ angle: 0 }), ask: "Back at the good strength. Drag the angle of the quadrature to 0°, so that x is read.", text: (f, p) => (p.angle <= 5 ? "The two places of the light have the same x, so both columns of the map look alike. The light has the answer in y, and the detector does not ask for it." : "The detector reads x cos ϑ + y sin ϑ. The two places of the light differ in y only.") },
      { title: "Read x", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `Still ${share(f.chances[1][0])} and ${share(f.chances[1][100])}. Compare the balls: entangled, with the light left out, the fringes round the equator are gone, since the light could have told. Once x has been read they are back, only turned: with x read, nobody can ask for y any more.` : "Keep an eye on the fringes round the equator of the balls.") },
      { title: "Blind strengths", at: "chart", start: { params: { ...START, preparation: "noon", phase: 0.0628, panel: "tells" }, seed: 24 }, text: "There is one bit to learn, left or right. The upper curve reaches it near 0.0314 and falls to zero at 0.0628 and at each multiple of that, where the two turns differ by whole circles. The lower one is flat at zero: at this strength no angle helps." },
    ],
    "What the correlation says": [
      { title: "Two widths", at: "chart", start: { params: { ...START, phase: 0.03, panel: "widths" }, seed: 31 }, text: (f, p) => `An estimate is Jz plus the light's noise, so the variances add: Var Jₑₛₜ = Var Jz + σ². Here ΔJz = ${one(f.next?.before.spread ?? 5)} and σ = ${one(noise(f, p))}. Below is their correlation, r² = Var Jz / Var Jₑₛₜ. The rings and the dashed lines are for the pulse that comes next.` },
      { title: "One pulse", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `r was ${two(abs(f.here.correlation))}. So the state went r² = ${share(f.here.correlation ** 2)} of the way to the estimate, and lost that share of its variance. The rings already show what the next pulse will find.` : "r² is the share of the way that the state goes to the estimate, and the share of the variance that it loses.") },
      { title: "Nine more", at: "send", want: sent(10), make: press(9), ask: "Send pulses until there are ten.", text: (f) => (f.record.length >= 10 ? `The atoms are down to ±${one(f.last.spread)}, but the estimates are still ±${one(f.here.width)} wide, because each pulse brings its own noise. The correlation is ${two(abs(f.here.correlation))}: the readings have less and less to do with the atoms, and the state hardly moves.` : `${f.record.length} of 10. The width of the atoms falls, and the width of the estimates stops at the light's own.`) },
      { title: "The error of the estimate", at: "gap", want: (f, p) => p.gap === "shown", make: put({ gap: "shown" }), ask: "Under Plots, show the error of the estimate.", text: "Jₑₛₜ − Jz is the light's noise and nothing else, so its spread is σ for every pulse of this strength. Then Var(Jz − Jₑₛₜ) = (1 − r²) Var Jₑₛₜ. A correlation of 1 means that the estimates are spread by the atoms alone, and 0 that they are spread by the light alone." },
      { title: "Look before you send", at: "phase", want: (f, p) => p.phase >= 0.08, make: put({ phase: 0.12 }), ask: "Drag the strength up to about 0.12.", text: (f, p) => (f.ahead ? `Nothing has been sent, and the picture shows the next pulse. Its noise would be ${one(f.next.noise)} and its correlation ${two(abs(f.next.correlation))}, so it would take ${share(f.next.correlation ** 2)} off the variance.${f.next.correlation ** 2 > 0.6 ? " That is worth sending." : ""}` : `With σ = ${one(noise(f, p))} the next pulse would hardly be worth it.`) },
      { title: "Send that one", at: "send", want: sent(11), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.record.length > 10 && f.last ? `±${one(f.here.before.spread)} has become ±${one(f.last.spread)} with one pulse. So look at the correlation before each pulse. Near 0, make it stronger. Near 1, it is strong enough. If it falls again as you go on, the phase has begun to fold.` : "The strength counts from this pulse on.") },
    ],
    "The fastest way to a Fock state": [
      { title: "Every split alike", at: "chart", start: { params: { ...START, preparation: "mixed", phase: 0.031 }, seed: 24 }, text: "The atoms are fully mixed: 101 splits, each with the same chance. To know the split, log₂ 101 = 6.7 bits are missing. The lowest chart will show Tr ρ² = Σ P(m)², which goes from 0.01 to 1 as they come down to one split, a Fock state." },
      { title: "Ten equal pulses", at: "send", want: sent(10), make: press(10), ask: "Send ten pulses. The strength is the best one for the first of them.", text: (f) => (f.record.length ? `After ${f.record.length}: ±${one(f.record.at(-1).spread)}, and Tr ρ² = ${two(f.record.at(-1).is.purity)}. ${f.record.length >= 10 ? "The first pulse told nearly 2 bits and the last one next to nothing. Equal pulses narrow the atoms only as 1/√n: V = σ²/n." : ""}` : "Watch how the spread falls: quickly at first, then hardly.") },
      { title: "Let the strength follow", at: "tune", start: { params: { ...START, preparation: "mixed", phase: 0.031 }, seed: 24 }, want: (f, p) => p.tune === "best", make: put({ tune: "best" }), ask: "The same start. Under Detector, pick The most telling.", text: "For Gaussian shapes a reading tells −½ log₂(1 − r²) bits. To get as much from every pulse, r must stay as it is, so σ has to shrink with the atoms: φ goes as 1/ΔJz. The angle turns along, so that the detector always reads across the way that the light points." },
      { title: "Send them", at: "send", want: (f) => f.record.length >= 4 && (f.record.length >= 8 || f.record.at(-1).is.purity > 0.99), make: press(5), ask: "Send pulses until one split is left.", text: (f) => (f.record.length ? `After ${f.record.length}: strength ${two(f.used.phase)}, ±${two(f.record.at(-1).spread)}, and Tr ρ² = ${two(f.record.at(-1).is.purity)}.${f.record.at(-1).is.purity > 0.99 ? " Ten equal pulses still left ±1.9." : " Each pulse divides the spread by about the same number."}` : "Each pulse should now tell nearly 2 bits, and there are 6.7 to learn.") },
      { title: "The correlation stays up", at: "panel", want: (f, p) => p.panel === "widths", make: put({ panel: "widths" }), ask: "Under Plots, pick Widths and correlation.", text: "The light's noise now falls along with the atoms, and the correlation stays high until only a few splits are left. Then it drops: what is known cannot be told again. No pulse of coherent light tells more than ½ log₂(1 + 4α²) = 2.6 bits, so to learn all 6.7 takes 2.6 pulses or more on average, however they are picked." },
      { title: "The limit", at: "measured", text: "If Jz could have any value, this would never end: a narrower state needs a stronger pulse, and a Fock state an infinitely strong one. Jz comes in whole steps, so from some strength on it is enough to tell neighbours apart. Even then a doubt is left. Two neighbours stay in doubt by at least the overlap of their light, e^(−2α² sin²(φ/2)) for each pulse. With more pulses that gets as small as you like, but it is never zero." },
    ],
  };
};

const STYLE = `
.qm-now { flex: none; display: grid; gap: 6px; padding: 10px 12px; border: 1px solid var(--line, currentcolor); border-radius: 8px; font-size: 14px; line-height: 1.4; }
.qm-now p { margin: 0; }
.qm-now h3 { margin: 0; font-size: 15px; }
.qm-now .ask { font-weight: 600; }
.qm-now .ask.done { font-weight: 400; color: var(--soft, inherit); }
.qm-now .step { color: var(--soft, inherit); font-size: 13px; }
.qm-now .row { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 2px; }
.qm-now .row button { min-height: 36px; padding: 0 12px; font-size: 14px; }
.qm-now [hidden], .qm-now[hidden] { display: none; }
.qm-ring { position: absolute; box-sizing: border-box; z-index: 2; border: 3px solid var(--strong, currentcolor); border-radius: 10px; pointer-events: none; }
.qm-at { outline: 3px solid var(--strong, currentcolor) !important; outline-offset: 3px; border-radius: 6px; }
@media (min-width: 1000px) {
  .split:not(.apart) .grouped .controls .qm-now { max-height: 46%; overflow-y: auto; scrollbar-width: thin; }
  /* While a walkthrough goes on, the panel is as high as it needs to be, and the page scrolls if that is more than the window has. */
  .split:not(.apart) .grouped:has(.qm-now.going) { height: auto; min-height: max(520px, calc(100svh - var(--head) - 14px)); }
  .split:not(.apart) .grouped .controls:has(.qm-now.going) { flex: 1 0 auto; }
  .split:not(.apart) .grouped .controls:has(.qm-now.going) .group { flex: 1 0 124px; height: 124px; }
  .split:not(.apart) .grouped .controls .qm-now.going { max-height: none; }
  .grouped .group { scroll-margin: calc(var(--head, 0px) + 12px) 0 12px; } /* not under the bar at the top of the page */
}
@media (max-width: 999.98px) and (min-height: 540.02px) {
  .qm-now.going { position: fixed; z-index: 5; left: 0; right: 0; bottom: 0; max-height: 34svh; overflow-y: auto; border-width: 1px 0 0; border-radius: 0; background: var(--paper, Canvas); }
  .beside:has(.qm-now.going) { padding-bottom: 38svh; }
  /* What a step points at stands between the picture and the words, so the picture gives up some of its height. */
  :root:has(.qm-now.going) { --view: 50svh; }
  .qm-at { scroll-margin: 10px 0 calc(34svh + 10px); }
}`;

/** Puts the words and the list of walkthroughs beside the lab. It looks only at what a page of the lab has: the panel's form, and the picture. */
export function guide(view, { PLAIN, presets }) {
  const form = view.element.closest?.(".split")?.querySelector(".controls");
  if (!form) return;
  const make = (tag, parent, text = "", name = "") => {
    const e = Object.assign(document.createElement(tag), { className: name, textContent: text });
    parent?.append(e);
    return e;
  };
  make("style", form, STYLE);
  const all = walkthroughs(PLAIN);
  const pick = make("select", null, "", "walks");
  pick.setAttribute("aria-label", "Guided walkthroughs");
  make("option", pick, "Guided walkthroughs…").value = "";
  for (const name of Object.keys(all)) make("option", pick, name).value = name;
  const list = form.querySelector("select.presets");
  list.after(pick);
  const box = make("section", null, "", "qm-now");
  box.setAttribute("aria-label", "What is going on");
  [...form.querySelectorAll(".group")].at(-1).after(box);
  const step = make("p", box, "", "step");
  const title = make("h3", box);
  const words = make("p", box);
  const ask = make("p", box, "", "ask");
  const row = make("div", box, "", "row");
  const button = (text, f) => {
    const b = Object.assign(make("button", row, text), { type: "button" });
    b.addEventListener("click", f);
    return b;
  };
  const back = button("Back", () => go(at - 1));
  const help = button("Do it for me", () => now().make(view));
  const next = button("Next", () => (at + 1 < all[walk].length ? go(at + 1) : leave()));
  button("Leave", () => leave());
  // The sentence on what goes on stands here on this page, and not under everything else.
  const story = form.closest(".beside")?.querySelectorAll(".words p")[view.demo.words.indexOf(STORY)] ?? make("p");
  box.append(story);
  box.insertBefore(story, ask);
  const ring = make("div", view.main.box, "", "qm-ring");
  ring.hidden = true;

  let [walk, at, was, marked, turns] = ["", 0, null, null, 0];
  const now = () => all[walk][at];
  const seen = () => ({ ...view.shown.params, ...view.shown.frame.used });
  const done = () => Boolean(view.shown && now().want?.(view.shown.frame, seen()));
  /** Takes the run to where a step begins: from the last start before it, by what the steps from there on ask for, one after the other. */
  async function begin(goal) {
    const [steps, turn] = [all[walk], ++turns];
    let from = goal;
    while (!steps[from].start) from--;
    const { params, seed } = steps[from].start;
    view.set(params);
    view.reset({ seed });
    for (let i = from; i < goal; i++) {
      await view.settled(); // settings and pulses that pile up would go as one, all settings first
      if (turn !== turns) return;
      steps[i].make?.(view);
    }
  }
  function go(to) {
    const forward = to === at + 1;
    if (forward && now().want && !done()) now().make(view); // whoever goes on without having done it still sees the next step as it should be
    at = to;
    if (!forward || now().start) begin(at);
    point(true);
    show();
  }
  /** Ends it, with the settings from before unless others have been chosen. */
  function leave(settings = was) {
    if (!walk) return;
    walk = pick.value = "";
    turns++;
    point(false);
    follow();
    if (settings) view.set(settings);
    view.reset({ seed: null });
    show();
  }
  const target = () => {
    const input = form.querySelector(`[data-param="${now().at}"]`);
    return input && ["fieldset", "label.slide", "label.field"].map((it) => input.closest(it)).find(Boolean);
  };
  function point(on) {
    marked?.classList.toggle("qm-at", false);
    marked = null;
    ring.hidden = true;
    if (!on) return;
    marked = target();
    if (!marked) return; // a part of the picture: see `follow`
    const page = marked.closest(".group");
    if (page?.hidden) [...form.querySelectorAll(".groups button")].find((b) => page.id === b.id.replace("-tab-", "-"))?.click();
    marked.classList.toggle("qm-at", true);
    if (page || globalThis.innerWidth < 1000) marked.scrollIntoView?.({ block: "nearest" });
    if (page && globalThis.innerWidth >= 1000) page.scrollIntoView?.({ block: "nearest" });
  }
  /** Where the button that sends a pulse is, on the picture. */
  function send() {
    const it = [...view.main.box.querySelectorAll("button")].find((b) => b.textContent === "Send a pulse");
    if (!it) return null;
    const [a, b] = [it, view.main.box].map((e) => e.getBoundingClientRect());
    return [a.left - b.left - 6, a.top - b.top - 6, a.width + 12, a.height + 12];
  }
  /** Keeps the ring round its part of the picture, whatever size that has. */
  function follow() {
    const place = !walk || marked ? null : now().at === "send" ? send() : view.main.keep.places?.[now().at];
    ring.hidden = !place;
    if (!place) return;
    const [x, y, w, h] = place;
    Object.assign(ring.style, { left: `${x}px`, top: `${y}px`, width: `${w}px`, height: `${h}px` });
  }
  const say = (e, text) => {
    if (e.textContent !== text) e.textContent = text;
    e.hidden = !text;
  };
  function show() {
    if (!view.shown) return;
    const [{ frame }, p] = [view.shown, seen()];
    box.classList.toggle("going", Boolean(walk));
    row.hidden = !walk;
    if (walk) {
      const { title: name, text, ask: what, make: can } = now();
      const did = done();
      say(step, `${walk} ${at + 1} of ${all[walk].length}`);
      say(title, name);
      say(words, typeof text === "function" ? text(frame, p) : text);
      say(ask, what ? (did ? "Done. Go on to the next step." : what) : "");
      ask.classList.toggle("done", did);
      story.hidden = true;
      back.disabled = !at;
      help.hidden = !can || did;
      next.textContent = at + 1 < all[walk].length ? "Next" : "Finish";
    } else {
      say(step, "");
      say(title, "");
      say(words, ABOUT[list.value] ?? "");
      say(ask, "");
      story.hidden = false;
    }
  }
  /** The picture is drawn anew after a frame and whenever its size changes, so the ring looks for its place all the time. */
  function watch() {
    follow();
    if (walk && !view.gone) requestAnimationFrame(watch);
  }
  pick.addEventListener("change", () => {
    if (!pick.value) return leave();
    const first = !walk;
    if (first) was = view.params;
    walk = pick.value;
    at = 0;
    begin(0);
    point(true);
    show();
    if (first) watch();
  });
  list.addEventListener("change", () => leave(null));
  view.on("frame", show);
  show();

}
export { ABOUT };
