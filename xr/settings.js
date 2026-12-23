// What the advanced part of a scene's page can change in the scene. A scene names its own in `settings`, made like a demo's, and has them in
// `given`; `tune` takes new values. They hold in the headset as well.

/** Gives a scene its settings at their usual values. */
export const usual = (settings) => Object.fromEntries(Object.entries(settings).map(([name, p]) => [name, p.value]));
/** New values in place of old ones, each kept to what its setting allows. */
export const allowed = (settings, given, values) => {
  const out = { ...given };
  for (const [name, v] of Object.entries(values)) {
    const p = settings[name];
    if (!p) throw new TypeError(`there is no setting called ${name}`);
    if (Number.isFinite(v)) out[name] = Math.min(Math.max(v, p.min), p.max);
  }
  return out;
};
