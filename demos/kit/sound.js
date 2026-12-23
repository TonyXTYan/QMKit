// Short notes for a demo that can be heard. Nothing sounds, and no audio device is opened, before `wake` has been called from a press of the reader's:
// browsers ask for that, and so does good manners. Each note dies away by itself, so there is nothing to stop.

let audio = null;

/** Call this while a press or a key is being handled. */
export function wake() {
  if (!audio && typeof AudioContext !== "undefined") audio = new AudioContext();
  audio?.resume();
}

/** Strikes pure tones together, `pitches` in hertz. Those that nobody can hear are left out. */
export function strike(pitches, { seconds = 1.6, loud = 0.2 } = {}) {
  const heard = pitches.filter((f) => f >= 30 && f <= 12000);
  if (audio?.state !== "running" || !heard.length) return;
  const now = audio.currentTime;
  const out = new GainNode(audio, { gain: 0 });
  out.gain.setValueAtTime(0, now);
  out.gain.linearRampToValueAtTime(loud / Math.sqrt(heard.length), now + 0.012);
  out.gain.exponentialRampToValueAtTime(1e-4, now + seconds);
  out.connect(audio.destination);
  for (const frequency of heard) {
    const tone = new OscillatorNode(audio, { frequency });
    tone.connect(out);
    tone.start(now);
    tone.stop(now + seconds);
  }
}
