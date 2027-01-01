// For a site whose labs are not kept for a time without a network: has its worker, worker.js, hold the pictures, films and other marked files that were fetched, so that the next visit need not
// fetch them. lasting.mjs puts this on its pages. Where a browser has no service worker, or a page is in a frame or opened from a file, nothing of this is there and nothing else changes.
if (globalThis.top === globalThis.self && "serviceWorker" in navigator && isSecureContext && location.protocol !== "file:") {
  const at = new URL(`${document.currentScript.dataset.up}sw.js`, location.href);
  const start = async () => {
    await navigator.serviceWorker.register(at, { updateViaCache: "none" });
    // What this page came with before the worker was there, which it takes out of the browser's own store.
    const seen = performance.getEntriesByType("resource").map(({ name }) => name).filter((name) => /[?&][cv]=[0-9a-f]{10}\b/.test(name));
    (await navigator.serviceWorker.ready).active.postMessage({ seen });
  };
  const begin = () => setTimeout(() => start().catch(() => {}), 1500); // after the page itself
  if (document.readyState === "complete") begin();
  else addEventListener("load", begin);
}
