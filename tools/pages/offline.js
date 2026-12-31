// Keeps this page for a time without a network, once it has loaded, and on a front page all labs where somebody asks for that. worker.js does the work. Where a
// browser has no service worker, or a page is opened from a file, nothing of this is there and nothing else changes.
{
  const up = document.currentScript.dataset.up;
  const button = document.querySelector(".kits .keep"), told = document.querySelector(".kits .kept");
  const pageOf = (card) => card.querySelector("a")?.href.replace(/[?#].*$/, "");
  const cards = [...document.querySelectorAll("#labs [data-name]")].filter((card) => !/\/xr\//.test(pageOf(card))); // worker.js leaves the scenes for a headset out
  const say = (words) => { if (told) told.textContent = words; };
  const start = async () => {
    await navigator.serviceWorker.register(new URL(`${up}sw.js`, location.href), { updateViaCache: "none" });
    const worker = (await navigator.serviceWorker.ready).active;
    const send = (message, hear = () => {}) => {
      const { port1, port2 } = new MessageChannel();
      port1.onmessage = ({ data }) => hear(data);
      worker.postMessage(message, [port2]);
    };
    /** Which labs of this list are kept, for the words below it, and with no network for the cards. */
    const show = ({ pages }) => {
      if (!pages || !cards.length) return;
      const has = (card) => pages.includes(pageOf(card)), n = cards.filter(has).length;
      const away = !navigator.onLine;
      for (const card of cards) card.classList.toggle("away", away && !has(card));
      if (button) button.hidden = away || n === cards.length;
      say(away ? `There is no network. ${n ? `${n === cards.length ? "All" : n} of these labs ${n === 1 ? "works" : "work"} without it.` : "None of these labs is kept on this device."}`
        : n === cards.length ? "All labs are kept on this device and work without a network." : n ? `${n} of ${cards.length} labs work without a network. A lab that you open is kept.` : "A lab that you open is kept, and works without a network.");
    };
    // A lab that is open is kept. The list of labs, with all its pictures, only once there is a lab to go with it. Neither where somebody saves data.
    const me = [location.href.replace(/[?#].*$/, "")], frugal = navigator.connection?.saveData;
    if (navigator.onLine && !cards.length && !frugal) send({ keep: me });
    else send({ list: true }, (data) => { show(data); if (navigator.onLine && !frugal && data.pages.length) send({ keep: me }, show); });
    for (const type of ["online", "offline"]) addEventListener(type, () => send({ list: true }, show));
    button?.addEventListener("click", () => {
      button.disabled = true;
      navigator.storage?.persist?.().catch(() => {});
      send({ keep: [...cards.map(pageOf), ...me] }, (data) => {
        if (data.of) say(`Keeping ${Math.min(data.kept, data.of - 1)} of ${data.of - 1} labs…`);
        if (!data.pages) return;
        button.disabled = false;
        show(data);
        if (!button.hidden) say(`${told.textContent} Some could not be fetched just now.`);
      });
    });
  };
  if ("serviceWorker" in navigator && isSecureContext && location.protocol !== "file:") {
    const begin = () => setTimeout(() => start().catch(() => {}), 1500); // after the lab itself, which is what somebody came for
    if (document.readyState === "complete") begin();
    else addEventListener("load", begin);
  }
}
