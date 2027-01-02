// The words beside demos/quantum-measurement.js: what goes on at the moment, and guided walkthroughs that point at what to look at and what to press.
// docs/measurement.md has the physics of each step.

import { STORY } from "../kit/define.js";
import { crowds } from "./meter-run.js";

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
  "Watched into a pure state": "From every split alike to one of them: the lowest chart shows Tr ρ² go up from 0.01 towards 1.",
  "Half the light lost": "The detector sees half of the light. What the other half could have told is gone, and with it a part of the coherence.",
  "Tunnelling, watched": "The atoms swing between the wells while a weak current is read. The state follows the swing, and the average of the current does not.",
  "Repulsion keeps them on one side": "The atoms repel each other so much that tunnelling cannot even them out. They wobble on the side where they started.",
};

/** What is left of the atoms after a reading, place by place. */
const left = (P) => {
  const all = crowds(P).sort((a, b) => b.share - a.share).map(({ mean, share: s }) => `${share(s)} near ${String(Math.round(mean) || 0).replace("-", "−")}`);
  return [all.slice(0, -1).join(", "), all.at(-1)].filter(Boolean).join(" and ");
};
/** The spread of Jy, which is where the light kicks the atoms. */
export function sideways({ n, re, im }) {
  const j = (n - 1) / 2;
  const up = (k) => Math.sqrt(j * (j + 1) - (j - k) * (j - k + 1)); // from split k to the one above it
  let [mean, zz, twice] = [0, 0, 0];
  for (let k = 0; k < n; k++) {
    zz += re[k * (n + 1)] * (j - k) ** 2;
    if (k > 0) mean += im[k * n + k - 1] * up(k);
    if (k > 1) twice += re[k * n + k - 2] * up(k) * up(k - 1);
  }
  return Math.sqrt(Math.max((j * (j + 1) - zz - twice) / 2 - mean ** 2, 0));
}
/** The estimate of the pulse that is shown, in words. */
const noise = (f, p) => 1 / (2 * p.amplitude * p.phase);
const sent = (n) => (f) => f.record.length >= n;
const press = (n) => (view) => {
  for (let i = 0; i < n; i++) view.act("send");
};
const changed = (a, b) => Object.keys(b).some((name) => a[name] !== b[name]);
const put = (params) => (view) => view.set(params);

/**
 * Each step has a title, words, and `at`, what to point at: a setting by its name, the button that sends a pulse, or a part of the picture. `start` is where it begins: settings,
 * and a seed. Without it a step goes on from the one before. `want` says when a hand has done what the step asks for, and `make` does it. On a phone only one half of the picture
 * is shown at a time, so that it is large enough: the plots, or with `balls` the atoms and the light.
 */
export const walkthroughs = (PLAIN) => {
  const START = { ...PLAIN, applies: "next", flight: "instant" };
  return {
    "How strong should a pulse be?": [
      { title: "A hundred atoms in two wells", at: "map", start: { params: START, seed: 2 }, text: "Each atom is in both wells at once. The grey bars are the chances P(Jz) of each split: Jz is 0, give or take √N/2 = 5. Below them, each column of the map shows which readings y that split gives. We now read such atoms three times, each time prepared afresh in the same way, with a pulse that is too weak, one that is right and one that is too strong." },
      { title: "Too weak", at: "phase", want: (f, p) => p.phase <= 0.005, make: put({ phase: 0.003 }), ask: "Drag the strength down to about 0.003.", text: (f, p) => `The light turns by φm. An estimate Jₑₛₜ = y/(√2 αφ) has the noise σ = 1/(2αφ) = ${one(noise(f, p))}, and the atoms are only 5 wide. ${p.phase <= 0.005 ? "All columns of the map now look alike: whatever the split is, the reading is the same." : ""}` },
      { title: "Send the weak pulse", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `The estimate is ${one(f.here.guess)}, which is noise. The blue bars lie on the grey ones: the reading had a correlation of ${two(abs(f.here.correlation))} with Jz, so the state moved by r² = ${share(f.here.correlation ** 2)} of the way.` : "Watch the bars over the map. Grey is before the reading and blue is after it.") },
      { title: "About right", at: "phase", start: { params: { ...START, phase: 0.003 }, seed: 12 }, want: (f, p) => p.phase >= 0.04 && p.phase <= 0.065, make: put({ phase: 0.05 }), ask: "Fresh atoms, prepared in the same way. Drag the strength up to about 0.05.", text: (f, p) => `The noise of the estimate is now σ = ${one(noise(f, p))}, ${noise(f, p) < 5 ? "less than" : "still more than"} the spread of the atoms. ${p.phase >= 0.04 ? "The map is a slanted band, so a reading picks out some of the splits." : ""}` },
      { title: "Send it", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `Now r = ${two(abs(f.here.correlation))}. The state has moved most of the way to the estimate, and ΔJz went from ${one(f.here.before.spread)} to ${one(f.last.spread)}, narrower than separate atoms with as long a mean spin can be. That is spin squeezing, made by looking. The price is back-action: the light has kicked the phase between the wells, and ΔJy went from ${one(sideways(f.dicke[0]))} to ${one(sideways(f.dicke[2]))}.` : "The dashed orange line turns a reading into an estimate: follow it from y to Jz.") },
      { title: "Too strong", at: "phase", start: { params: START, seed: 1 }, want: (f, p) => p.phase >= 0.3, make: put({ phase: 0.4 }), ask: "Fresh atoms once more. Drag the strength up to 0.4.", text: (f, p) => `σ is only ${two(noise(f, p))} by the formula. But the mean reading is √2 α sin(φm), and the sine turns back at 90°, which is m = ${one(PI / 2 / p.phase)} here. ${p.phase >= 0.3 ? "The band has become a wave." : ""}` },
      { title: "One reading, several answers", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `Each ring on the map is a split that this reading fits, faint where there are no atoms. The blue bars show what is left of them: ${left(f.chances[1])}. The straight line knows only of ${one(f.here.guess)}. The state is right all the same, because it does not go by the line.` : "The line of the reading will cut the wave more than once.") },
      { title: "The strength to pick", at: "chart", start: { params: { ...START, panel: "tells" }, seed: 15 }, text: (f, p) => `The lower chart, set to What the next pulse tells, shows the bits that a pulse tells on average, against its strength and the angle that is read. On the left the light's noise wins. On the right it stays about level: a stronger pulse reads more finely, but the phase folds. So pick the weakest pulse that gets to the top, which the ring marks. The dotted line is ½ log₂(1 + 4α²) = ${two(0.5 * log2(1 + 4 * p.amplitude ** 2))} bits, the most with this α.` },
    ],
    "A pulse that cannot tell left from right": [
      { title: "All left and all right", at: "entangled", balls: true, start: { params: { ...START, preparation: "noon", phase: 0.0314 }, seed: 21 }, text: "A NOON state: all 100 atoms are on the left and on the right at once, so m = 50 or −50. The strength is π/N = 0.0314. The light turns by +90° for one half and by −90° for the other, and the square under the middle ball shows its two places, above and below." },
      { title: "One pulse is enough", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `The reading was ${two(f.last.reading)}, far from zero, and all atoms are on the ${f.last.mean > 0 ? "left" : "right"}. The estimate says ${one(f.here.guess)} and not ${f.last.mean > 0 ? "" : "−"}50, because at 90° the straight line is far off. The state knows better.` : "Look at the bars over the map: one of the two will go.") },
      { title: "Twice the strength", at: "phase", balls: true, start: { params: { ...START, preparation: "noon", phase: 0.0314 }, seed: 22 }, want: (f, p) => abs(p.phase - 2 * PI / 100) < 0.0015, make: put({ phase: 0.0628 }), ask: "Drag the strength to 0.063, which is 2π/N.", text: (f, p) => (abs(p.phase - 0.0628) < 0.0015 ? "Both halves have gone half way round, one to the left and one to the right, and are at the same place. The light does not know the well, so there is nothing to read. The atoms and the light are not even entangled: the ball in the middle is as it was." : "Watch the two spots of the light in the middle column as the strength goes up.") },
      { title: "Send it", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `The reading was ${two(f.last.reading)}, and the atoms are left with ${share(f.chances[1][0])} and right with ${share(f.chances[1][100])}. A pulse of twice the strength has told nothing at all.` : "What do you expect the bars to do?") },
      { title: "The wrong question", at: "angle", start: { params: { ...START, preparation: "noon", phase: 0.0314 }, seed: 23 }, want: (f, p) => p.angle <= 5, make: put({ angle: 0 }), ask: "Back at the good strength. Drag the angle of the quadrature to 0°, so that x is read.", text: (f, p) => (p.angle <= 5 ? "The two places of the light have the same x, so both columns of the map look alike. The light has the answer in y, and the detector does not ask for it." : "The detector reads x cos ϑ + y sin ϑ. The two places of the light differ in y only.") },
      { title: "Read x", at: "send", balls: true, want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `Still ${share(f.chances[1][0])} and ${share(f.chances[1][100])}. Compare the balls: entangled, with the light left out, the fringes round the equator are gone, since the light could have told. Once x has been read they are back, only turned: with x read, nobody can ask for y any more. All that this pulse has done is turn a phase, and that is back-action too.` : "Keep an eye on the fringes round the equator of the balls.") },
      { title: "Blind strengths", at: "chart", start: { params: { ...START, preparation: "noon", phase: 0.0628, panel: "tells" }, seed: 24 }, text: "There is one bit to learn, left or right. The upper curve reaches it near 0.0314 and falls to zero at 0.0628 and at each multiple of that, where the two turns differ by whole circles. The lower one is flat at zero: at this strength no angle helps." },
    ],
    "What the correlation says": [
      { title: "Two widths", at: "chart", start: { params: { ...START, phase: 0.03, panel: "widths" }, seed: 31 }, text: (f, p) => `An estimate is Jz plus the light's noise, so the variances add: Var Jₑₛₜ = Var Jz + σ². Here ΔJz = ${one(f.next?.before.spread ?? 5)} and σ = ${one(noise(f, p))}. Below is their correlation r, and r² = Var Jz / Var Jₑₛₜ. The rings and the dashed lines are for the pulse that comes next.` },
      { title: "One pulse", at: "send", want: sent(1), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.last ? `r was ${two(abs(f.here.correlation))}. So the state went r² = ${share(f.here.correlation ** 2)} of the way to the estimate, and lost that share of its variance. The rings already show what the next pulse will find.` : "r² is the share of the way that the state goes to the estimate, and the share of the variance that it loses.") },
      { title: "Nine more", at: "send", want: sent(10), make: press(9), ask: "Send pulses until there are ten.", text: (f) => (f.record.length >= 10 ? `The atoms are down to ±${one(f.last.spread)}, but the estimates are still ±${one(f.here.width)} wide, because each pulse brings its own noise. The correlation is ${two(abs(f.here.correlation))}: the readings have less and less to do with the atoms, and the state hardly moves.` : `${f.record.length} of 10. The width of the atoms falls, and the width of the estimates stops at the light's own.`) },
      { title: "The error of the estimate", at: "gap", want: (f, p) => p.gap === "shown", make: put({ gap: "shown" }), ask: "Under Plots, set Error of the estimate to Shown.", text: "Jₑₛₜ − Jz is the light's noise and nothing else, so its spread is σ for every pulse of this strength, as long as the phase does not fold. Then Var(Jz − Jₑₛₜ) = (1 − r²) Var Jₑₛₜ. At r = 1 the atoms alone spread the estimates, and at r = 0 the light alone." },
      { title: "Look before you send", at: "phase", want: (f, p) => p.phase >= 0.08, make: put({ phase: 0.12 }), ask: "Drag the strength up to about 0.12.", text: (f, p) => (f.ahead ? `Nothing has been sent, and the picture shows the next pulse. Its noise would be ${one(f.next.noise)} and its correlation ${two(abs(f.next.correlation))}, so it would take ${share(f.next.correlation ** 2)} off the variance.${f.next.correlation ** 2 > 0.6 ? " That is worth sending." : ""}` : `With σ = ${one(noise(f, p))} the next pulse would hardly be worth it.`) },
      { title: "Send that one", at: "send", want: sent(11), make: press(1), ask: "Press Send a pulse.", text: (f) => (f.record.length > 10 && f.last ? `±${one(f.here.before.spread)} has become ±${one(f.last.spread)} with one pulse. So look at the correlation before each pulse. Near 0, make it stronger. Near 1, it is strong enough. If it falls again as you go on, the phase has begun to fold.` : "The strength counts from this pulse on.") },
    ],
    "The fastest way to a Fock state": [
      { title: "Every split alike", at: "chart", start: { params: { ...START, preparation: "mixed", phase: 0.031 }, seed: 24 }, text: "The atoms are fully mixed: 101 splits, each with the same chance. To know the split, log₂ 101 = 6.7 bits are missing. The lowest chart will show Tr ρ² = Σ P(m)², which goes from 0.01 to 1 as they come down to one split, a Fock state." },
      { title: "Ten equal pulses", at: "send", want: sent(10), make: press(10), ask: "Send ten pulses. The strength is the best one for the first of them.", text: (f) => (f.record.length ? `After ${f.record.length}: ±${one(f.record.at(-1).spread)}, and Tr ρ² = ${two(f.record.at(-1).is.purity)}. ${f.record.length >= 10 ? `The first pulse did most of it, from ±${one(f.record[0].before.spread)} to ±${one(f.record[0].spread)}, and the tenth next to nothing. Once the atoms are narrower than σ, equal pulses only add up: V comes close to σ²/n, and the spread falls as 1/√n.` : ""}` : "Watch how the spread falls: quickly at first, then hardly.") },
      { title: "Let the strength follow", at: "tune", start: { params: { ...START, preparation: "mixed", phase: 0.031 }, seed: 24 }, want: (f, p) => p.tune === "best", make: put({ tune: "best" }), ask: "The same start. Under Detector, set Strength and angle of each pulse to The most telling.", text: "For Gaussian shapes a reading tells −½ log₂(1 − r²) bits. To get as much from every pulse, r must stay as it is, so σ has to shrink with the atoms: φ goes as 1/ΔJz. The angle turns along, so that the detector always reads across the way that the light points. The button Optimise does this once, for the next pulse only." },
      { title: "Send them", at: "send", want: (f) => f.record.length >= 4 && (f.record.length >= 8 || f.record.at(-1).is.purity > 0.99), make: press(5), ask: "Send pulses until one split is left.", text: (f) => (f.record.length ? `After ${f.record.length}: strength ${two(f.used.phase)}, ±${two(f.record.at(-1).spread)}, and Tr ρ² = ${two(f.record.at(-1).is.purity)}.${f.record.at(-1).is.purity > 0.99 ? " Ten equal pulses still left ±1.9. The curve on the map is folded and the reading fits many splits, but only one of them has any atoms left. So the state is all but certain." : " Each pulse divides the spread by about the same number."}` : `The next pulse tells ${two(f.next?.bits ?? 0)} bits on average, and there are 6.7 to learn. A stronger one could tell a little more, but might leave the atoms in several places.`) },
      { title: "The correlation stays up", at: "panel", want: (f, p) => p.panel === "widths", make: put({ panel: "widths" }), ask: "Under Plots, set Lower chart to Widths and correlation.", text: (f) => `The light's noise falls along with the atoms, and r stays high until few splits are left. Then it drops: what is known cannot be told again. No pulse tells more than ½ log₂(1 + 4α²) = 2.6 bits, so all 6.7 take 2.6 pulses or more on average. That is a floor, and real pulses stay above it: this run took ${f.record.length}, and five is usual.` },
      { title: "The limit", at: "measured", balls: true, text: "If Jz could have any value, this would never end: a narrower state needs a stronger pulse, and a Fock state an infinitely strong one. Jz comes in whole steps, so from some strength on it is enough to tell neighbours apart. Even then a doubt is left. Two neighbours stay in doubt by at least the overlap of their light, e^(−2α² sin²(φ/2)) for each pulse. With more pulses that gets as small as you like, but it is never zero." },
    ],
  };
};

const NARROW = "(max-width: 999.98px) and (min-height: 540.02px)";
// Every name here begins with qm-, since the style of all pages has short ones of its own, such as .step and .more, and gets new ones.
const STYLE = `
.qm-now { flex: none; display: grid; gap: 6px; padding: 10px 12px; border: 1px solid var(--line, currentcolor); border-radius: 8px; font-size: 14px; line-height: 1.4; }
.qm-now p { margin: 0; }
.qm-now h3 { margin: 0; font-size: 15px; }
.qm-now .qm-ask { font-weight: 600; }
.qm-now .qm-ask.qm-done { font-weight: 400; color: var(--soft, inherit); }
.qm-now .qm-step { color: var(--soft, inherit); font-size: 13px; }
.qm-now .qm-row { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 2px; }
.qm-now .qm-row button { min-height: 36px; padding: 0 12px; font-size: 14px; }
.qm-now [hidden], .qm-now[hidden] { display: none; }
.controls:has(.qm-now.qm-going) .restore { display: none; } /* Leave is the way back out of a walkthrough, to the settings from before */
.qm-ring { position: absolute; box-sizing: border-box; z-index: 2; border: 3px solid var(--strong, currentcolor); border-radius: 10px; pointer-events: none; }
.qm-at { outline: 3px solid var(--strong, currentcolor) !important; outline-offset: 3px; border-radius: 6px; }
.qm-now:not(.qm-going) { order: 1; } /* under all settings, as its words change with every pulse and would push about what stands below */
@media (min-width: 1000px) {
  /* All settings of a tab show, and the panel gets longer and goes with the page. The strip that other labs have, which scrolls by itself, would be cut off at these words. */
  .split:not(.apart) .grouped .controls:has(.qm-now) .group { flex: none; min-height: 0; overflow: visible; }
}
.qm-now, .controls .qm-at { scroll-margin: calc(var(--head, 0px) + 12px) 0 12px; } /* not under the bar at the top of the page */
.qm-now .qm-half { position: absolute; top: 5px; right: 12px; min-height: 30px; padding: 0 10px; font-size: 13px; }
@media ${NARROW} {
  /* The words lie along the bottom, with the setting that a step points at among them, and the picture has all that is left. Only the words scroll. */
  .qm-now.qm-going { position: fixed; z-index: 5; left: 0; right: 0; bottom: 0; height: 40svh; display: flex; flex-direction: column; border-width: 1px 0 0; border-radius: 0; background: var(--paper, Canvas); }
  .qm-now.qm-going > * { flex: none; }
  .qm-now.qm-going > .qm-step { padding-right: 116px; }
  .qm-now.qm-going { gap: 4px; padding: 8px 12px; }
  .qm-now.qm-going > .qm-words { flex: 0 1 auto; min-height: 2.8em; overflow-y: auto; }
  .qm-now.qm-going > .qm-words.qm-more { -webkit-mask-image: linear-gradient(#000 calc(100% - 2.4em), transparent); mask-image: linear-gradient(#000 calc(100% - 2.4em), transparent); }
  .qm-now.qm-going > .qm-row { margin-top: auto; }
  .qm-now.qm-going > .qm-at { margin: 4px; }
  .beside:has(.qm-now.qm-going) { padding-bottom: 44svh; }
  :root:has(.qm-now.qm-going) { --view: calc(60svh - var(--head)); }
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
  const pick = make("select", null, "", "qm-walks");
  pick.setAttribute("aria-label", "Guided walkthroughs");
  make("option", pick, "Guided walkthroughs…").value = "";
  for (const name of Object.keys(all)) make("option", pick, name).value = name;
  const list = form.querySelector("select.presets");
  (list.closest(".try") ?? list).after(pick); // in a row of its own, as its names are long
  const box = make("section", null, "", "qm-now");
  box.setAttribute("aria-label", "What is going on");
  [...form.querySelectorAll(".group")].at(-1).after(box);
  const step = make("p", box, "", "qm-step");
  const title = make("h3", box);
  const words = make("p", box, "", "qm-words");
  const ask = make("p", box, "", "qm-ask");
  const row = make("div", box, "", "qm-row");
  const button = (text, f) => {
    const b = Object.assign(make("button", row, text), { type: "button" });
    b.addEventListener("click", f);
    return b;
  };
  const back = button("Back", () => go(at - 1));
  const next = button("Next", () => (owed() ? help() : at + 1 < all[walk].length ? go(at + 1) : leave()));
  button("Leave", () => leave());
  const half = button("", () => turn(!balls));
  half.className = "qm-half";
  half.hidden = true;
  box.append(half);
  // The sentence on what goes on stands here on this page, and not under everything else.
  const story = form.closest(".beside")?.querySelectorAll(".words p")[view.demo.words.indexOf(STORY)] ?? make("p");
  box.append(story);
  box.insertBefore(story, ask);
  const ring = make("div", view.main.box, "", "qm-ring");
  ring.hidden = true;

  let [from, log, left] = [null, null, []]; // where the run began, what has been done to it since, and both for each step that has been left
  let [walk, at, was, marked, turns, busy, tight, balls, gap, came] = ["", 0, null, null, 0, false, false, false, null, ""];
  const now = () => all[walk][at];
  const seen = () => ({ ...view.shown.params, ...view.shown.frame.used });
  const done = () => Boolean(view.shown && now().want?.(view.shown.frame, seen()));
  const owed = () => Boolean(now().want) && !done();
  const narrow = () => Boolean(globalThis.matchMedia?.(NARROW).matches);
  /** Does what a step asks for, and stays there: what comes of it is what the step is about. */
  async function help() {
    const mine = ++turns;
    busy = true;
    now().make(view);
    show();
    await view.settled();
    if (mine === turns) busy = false;
    show();
  }
  /**
   * Starts a run, and does over what has been done to it: `past` is a list of settings, each with how many pulses had been sent when the next ones were chosen. By the same seed the
   * readings come out the same.
   */
  async function begin(start, past = []) {
    const turn = ++turns;
    from = start;
    log = null;
    busy = true;
    view.set(start.params);
    view.reset({ seed: start.seed });
    for (const { params, sent: by } of past) {
      await view.settled(); // settings and pulses that pile up would go as one, all settings first
      if (turn !== turns) return;
      view.set(params);
      await view.settled();
      if (turn !== turns) return;
      press(by - view.shown.frame.record.length)(view);
    }
    await view.settled();
    if (turn !== turns) return;
    log = past.slice();
    busy = false;
    show();
  }
  /** Keeps what has been done to the run, by hand or not, in the form that `begin` takes. */
  function note() {
    const by = view.shown.frame.record?.length ?? 0;
    const last = log.at(-1);
    if (last && by < last.sent) log = []; // it has been started again
    if (last && by >= last.sent && !changed(last.params, view.shown.params)) log[log.length - 1] = { params: last.params, sent: by };
    else {
      if (last && log.length && last.sent === (log.at(-2)?.sent ?? 0)) log.pop(); // chosen and changed again with no pulse in between
      log.push({ params: { ...view.shown.params }, sent: by });
    }
  }
  function go(to) {
    const forward = to === at + 1;
    if (forward) left[at] = { from, log: log?.slice() ?? [] };
    at = to;
    words.scrollTop = 0;
    if (!forward) begin(left[at].from, left[at].log);
    else if (now().start) begin(now().start);
    turn(Boolean(now().balls));
    point(true);
    show();
  }
  /** Ends it, with the settings from before unless others have been chosen. */
  function leave(settings = was) {
    if (!walk) return;
    walk = pick.value = "";
    turns++;
    busy = false;
    turn(false);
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
    if (gap) {
      gap.before(marked);
      gap.remove();
    }
    marked = gap = null;
    ring.hidden = true;
    tight = narrow();
    if (!on) return;
    marked = target();
    if (!marked) return; // a part of the picture: see `follow`
    if (tight) { // there is no room for it anywhere else that is sure to be seen
      gap = document.createElement("span");
      gap.hidden = true;
      marked.before(gap);
      box.insertBefore(marked, row);
      marked.classList.toggle("qm-at", true);
      return;
    }
    const page = marked.closest(".group");
    if (page?.hidden) [...form.querySelectorAll(".groups button")].find((b) => page.id === b.id.replace("-tab-", "-"))?.click();
    marked.classList.toggle("qm-at", true);
  }
  /** Brings the words of a step into the window, and then the setting that it points at, which stands just over them or under them. */
  function near() {
    if (tight) return; // there the words have their own place along the bottom
    for (const it of [box, marked]) it?.scrollIntoView?.({ block: "nearest" });
  }
  /** Which half of the picture a phone shows. A larger window has room for both. */
  function turn(to) {
    balls = to;
    const is = walk && narrow() ? (balls ? "balls" : "plots") : null;
    half.hidden = !is;
    half.textContent = balls ? "See the plots" : "See the balls";
    if (view.main.keep.half === is) return;
    view.main.keep.half = is;
    view.main.dirty = true;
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
    words.classList.toggle("qm-more", words.scrollHeight - words.clientHeight - words.scrollTop > 4); // the last line fades while there is more to scroll to
    if (walk && narrow() !== tight) {
      point(true);
      turn(balls);
    }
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
    if (walk && log) note();
    box.classList.toggle("qm-going", Boolean(walk));
    row.hidden = !walk;
    if (walk) {
      const { title: name, text, ask: what, make: can } = now();
      const did = done();
      say(step, `${walk} ${at + 1} of ${all[walk].length}`);
      say(title, name);
      say(words, typeof text === "function" ? text(frame, p) : text);
      say(ask, what ? (did ? "Done. Go on to the next step." : what) : "");
      ask.classList.toggle("qm-done", did);
      story.hidden = true;
      back.disabled = !at;
      next.textContent = can && !did ? "Do it for me" : at + 1 < all[walk].length ? "Next" : "Finish";
      next.disabled = busy;
      // At a new step, and once it is done, as it then has more to say. Not with every pulse, or nobody could scroll away from it.
      const here = [walk, at, did, busy].join();
      if (here !== came) near();
      came = here;
    } else {
      came = "";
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
    begin(now().start);
    turn(Boolean(now().balls));
    point(true);
    show();
    if (first) watch();
  });
  list.addEventListener("change", () => {
    leave(null);
    show(); // with the settings that are there already no new frame comes
  });
  view.on("frame", show);
  show();

}
export { ABOUT };
