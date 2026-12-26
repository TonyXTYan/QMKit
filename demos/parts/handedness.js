// Left and right in the Standard Model: how much of a particle each force meets, and what a mirror makes of it. Nothing here draws: see mirror-view.js.
//
// Two things are called left-handed. A particle's spin can point against its flight: that is its helicity, and what a detector sees. And matter's field has two halves, picked out by
// P_L and P_R, of which the W meets the first only: that is chirality. Without mass they are the same. With mass, a particle that spins against its flight has its left half and a
// little of the right one, and less of a difference the slower it is. An antiparticle is the other way about: the W meets the one that spins along its flight.

import { CKM, S2_EFF, kindOf } from "./standard-model.js";

const { max, sqrt } = Math;

/** The scenes: one particle by itself, and the two decays that showed it. */
export const SCENES = [["one", "One particle flies"], ["cobalt", "Cobalt-60 falls apart"], ["muon", "A muon falls apart"]];
export const other = (hand) => (hand === "left" ? "right" : "left");
export const swapped = (side) => (side === "matter" ? "anti" : "matter");
/** Whether a hand is the one that the W meets once the particle flies at the speed of light. */
export const chosenHand = (hand, side) => (hand === "left") === (side === "matter");
/** How much of a particle is in the half of its field that the W meets: |u_L|²/|u|² for a spin along or against its flight at a speed of `beta`. */
export const leftHalf = (hand, side, beta) => (1 + (chosenHand(hand, side) ? beta : -beta)) / 2;
/** There is no neutrino that spins along its flight, and no antineutrino against it. */
export const exists = (f, hand, side) => kindOf(f).kind !== "neutrino" || chosenHand(hand, side);
/** The fastest that the slider goes. Neutrinos have no mass here, so they fly at the speed of light. */
export const speedOf = (f, speed) => (kindOf(f).mass ? speed : 1);

/** The strengths with which each force meets the two halves of a particle's field, [left, right], in units of e, g_s, g/cos θ and g/√2. Those that it does not feel are left out. */
export function strengthsOf(f, s2 = S2_EFF) {
  const { Q, T3, colours } = kindOf(f);
  const all = [["A", Q, Q], ["g", colours === 3 ? 1 : 0, colours === 3 ? 1 : 0], ["Z", T3 - Q * s2, -Q * s2], ["W", 1, 0]];
  return all.filter(([, l, r]) => l || r).map(([id, l, r]) => ({ id, left: l, right: r }));
}
/** How often each force would take hold of a particle, against the half of it that this force likes better: 1 where both count alike. */
export function felt(f, hand, side, speed, s2 = S2_EFF) {
  const l = leftHalf(hand, side, speedOf(f, speed));
  return strengthsOf(f, s2).map(({ id, left, right }) => ({ id, share: exists(f, hand, side) ? (l * left ** 2 + (1 - l) * right ** 2) / max(left ** 2, right ** 2) : 0 }));
}

// --- decays that point somewhere ------------------------------------------------------------------------------------------------
/** The most energy that an electron of cobalt-60 gets, in MeV, and its speed then. */
export const COBALT = 0.3176;
export const COBALT_FASTEST = sqrt(1 - (0.51099895 / (0.51099895 + COBALT)) ** 2);
/**
 * Electrons leave at an angle θ to the spin as 1 + a cos θ. This is `a`, for matter whose spins are lined up to a share `lined` of all they can be.
 *   cobalt   −(v/c), because the nucleus gives one unit of spin to the electron and the antineutrino, and both have their one hand
 *   muon     −(2x − 1)/(3 − 2x), for an electron with a share x of the most energy it can have, without its mass
 * With antimatter the sign turns.
 */
export function lean(scene, side, { speed, lined, share }) {
  const by = scene === "cobalt" ? -speed : -(2 * share - 1) / (3 - 2 * share);
  return lined * by * (side === "matter" ? 1 : -1) || 0;
}
/** What share of them goes to the side that the spin points to. */
export const withSpin = (a) => 0.5 + a / 4;
/** The cos θ below which a share `u` of them lies. With evenly spread `u`, the angles come out as they do in nature. */
export const cosineAt = (u, a) => (4 * u - 2 + a) / (1 + sqrt(max(0, 1 - a * (2 - a - 4 * u))));

// --- what the mirror leaves over ------------------------------------------------------------------------------------------------
/** Jarlskog's number, Im(V_us V_cb V_ub* V_cs*): twice the area of every triangle of the quark mixing, and the only trace of a difference between matter and antimatter in a mirror. */
export function jarlskog(V = CKM) {
  const times = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c];
  const conj = ([a, b]) => [a, -b];
  return times(times(V.us, V.cb), times(conj(V.ub), conj(V.cs)))[1];
}

/** What a particle or its antiparticle is called, from the names of matter. */
export const calling = (f, side, names) => (side === "matter" ? names[f] : { e: "positron", m: "antimuon", l: "antitau" }[f] ?? names[f].replace(/(quark|neutrino)/, "anti$1"));

/**
 * What stands on both sides of the mirror, as plain data:
 *   here    { side, hand, lean, rows }   the thing itself. `rows` are [name, share] each
 *   there   the same for its image, `rows` with what the mirror shows and what nature does: [name, image, nature]
 *   same    whether nature does what the mirror shows
 */
export function mirrored({ scene, matter: f, hand, side, swap, speed, lined, share }) {
  const to = swap === "both" ? swapped(side) : side;
  const alike = (rows) => rows.every(([, image, real]) => Math.abs(image - real) < 1e-9);
  if (scene === "one") {
    const mine = felt(f, hand, side, speed);
    const image = felt(f, other(hand), to, speed);
    const rows = mine.map((r, i) => [r.id, r.share, image[i].share]);
    return { scene, f, here: { side, hand, there: exists(f, hand, side), rows: mine.map((r) => [r.id, r.share, r.share]) }, image: { side: to, hand: other(hand), there: exists(f, other(hand), to), rows }, same: alike(rows) };
  }
  const own = lean(scene, side, { speed, lined, share });
  const real = lean(scene, to, { speed, lined, share }); // about the spin, which the mirror has turned over
  const sides = (a) => [["along", withSpin(a)], ["against", 1 - withSpin(a)]];
  const rows = sides(-own).map(([name, v], i) => [name, v, sides(real)[i][1]]);
  return { scene, here: { side, lean: own, rows: sides(own).map(([n, v]) => [n, v, v]) }, image: { side: to, lean: -own, real, rows }, same: alike(rows) };
}
