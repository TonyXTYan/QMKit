
// What QMKit adds to the worker of the shared pages, tools/pages/worker.js, which stands above this in sw.js: its labs were at demo/<name>/ until January 2027, and are at lab/<name>/.
// A lab that somebody kept at its old address is fetched at the new one and only then let go. Until that has worked the old one stays, whole, and opens without a network as before.
{
  const was = `${SCOPE}demo/`, is = `${SCOPE}lab/`;
  const moved = (url) => (url.startsWith(was) ? is + url.slice(was.length) : null);
  const before = (url) => (url.startsWith(is) ? was + url.slice(is.length) : null);
  const [keepIt, renewIt, answer] = [keep, renew, page];

  // renew() above calls this for every page that is kept with another mark than the site has now. The folder is in the mark, tools/fresh.mjs, so that is every page from demo/.
  keep = async (it) => {
    if (!moved(it)) return keepIt(it);
    await keepIt(moved(it));
    await (await open()).delete(it);
  };
  // renew() drops the styles and scripts of an older mark. Pictures and fonts have none, so those at demo/ go here, once no kept page is there or asks for any.
  // The page that is open may be older than the kept one, where the network failed as it came, and ask for more of them as somebody scrolls: then they go at a later visit.
  renew = async (it, more) => {
    await renewIt(it, more);
    if (!(await more.alone())) return;
    const [now] = marksIn((await (await kept(it)).text()).replace(/<meta name="offline"[^>]*>/g, ""));
    if (!more.open.includes(now)) return;
    for (const page of await pagesKept()) if (moved(page) || /="(?:\.\.\/)*demo\//.test(await (await kept(page)).text())) return;
    const store = await open();
    await Promise.all((await store.keys()).filter(({ url }) => moved(url)).map((file) => store.delete(file)));
  };
  const back = new Set(); // kept pages that the next visit to their old address gets as they are, and not the page there that goes on to the new one, which has just failed
  page = async (request) => {
    const { url } = request, to = moved(url), from = before(url);
    if (to && (await kept(to))) return Response.redirect(to);
    if (to && back.delete(plain(url))) return (await kept(url)) ?? fetch(request);
    if (from && !(await kept(url)) && (await kept(from))) { // it has not moved yet: the old one is there for a network that fails or takes too long, as for every page above
      let timer;
      const network = fetch(request).then((it) => (it.status >= 500 ? null : it), () => null);
      const it = await Promise.race([network, new Promise((go) => { timer = setTimeout(() => go(null), PATIENCE); })]);
      clearTimeout(timer);
      if (it) return it;
      back.add(plain(from));
      return Response.redirect(from);
    }
    return answer(request);
  };
}
