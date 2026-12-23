// Notes for a demo that can be heard. Nothing sounds, and no audio device is opened, before `wake` has been called from a press of the reader's:
// browsers ask for that, and so does good manners. Each note dies away by itself, so there is nothing to stop.

let audio = null;
let out = null;
const ringing = new Map(); // what `ring` has sounding now: a voice for each key

/** Call this while a press, a release or a key is being handled. A phone counts a finger as a press only when it lifts. */
export function wake() {
  if (!audio && typeof AudioContext !== "undefined") {
    audio = new AudioContext();
    out = new DynamicsCompressorNode(audio); // many notes at once must not crackle
    out.connect(audio.destination);
  }
  audio?.resume();
}
/** What there is to play on: `{ audio, out }`, or null before the first `wake`. */
export const device = () => audio && { audio, out };
const heard = (f) => f >= 30 && f <= 12000;
/** The ear is dull to low notes and sharp to high ones, so those are helped and these held back. */
const even = (f) => Math.min(Math.max((440 / f) ** 0.5, 0.35), 2);

/** Strikes pure tones together, `pitches` in hertz, `after` so many seconds. Those that nobody can hear are left out. */
export function strike(pitches, { seconds = 1.6, loud = 0.2, after = 0 } = {}) {
  const all = pitches.filter(heard);
  if (!audio || !all.length) return;
  const now = audio.currentTime + after;
  for (const frequency of all) {
    const size = new GainNode(audio, { gain: 0 });
    size.gain.setValueAtTime(0, now);
    size.gain.linearRampToValueAtTime((loud * even(frequency)) / Math.sqrt(all.length), now + 0.012);
    size.gain.exponentialRampToValueAtTime(1e-4, now + seconds);
    size.connect(out);
    const tone = new OscillatorNode(audio, { frequency });
    tone.connect(size);
    tone.start(now);
    tone.stop(now + seconds);
  }
}

/**
 * A chord whose parts change while it sounds: `[key, pitch, share]` for each, the shares adding up to 1 at most. Calling it again within a moment
 * carries the same tones over to their new loudness, without a break. Left alone it dies away in about `seconds`.
 */
export function ring(parts, { seconds = 2, loud = 0.35 } = {}) {
  if (!audio) return;
  const now = audio.currentTime;
  const next = new Map(parts.filter(([, f]) => heard(f)).map(([key, f, share]) => [`${key} ${f}`, [f, share]]));
  for (const [key, [frequency]] of next) {
    if (ringing.has(key)) continue;
    const size = new GainNode(audio, { gain: 0 });
    const tone = new OscillatorNode(audio, { frequency });
    tone.connect(size);
    size.connect(out);
    tone.start(now);
    const voice = { size, tone };
    tone.onended = () => ringing.get(key) === voice && ringing.delete(key);
    ringing.set(key, voice);
  }
  for (const [key, { size, tone }] of ringing) {
    const [f, share] = next.get(key) ?? [440, 0];
    size.gain.cancelScheduledValues(now);
    size.gain.setTargetAtTime(loud * share * even(f), now, 0.02);
    size.gain.setTargetAtTime(0, now + 0.15, seconds / 4);
    tone.stop(now + 0.15 + 2 * seconds);
  }
}
