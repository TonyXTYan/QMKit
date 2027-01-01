
// What QMKit adds to the worker of the shared pages, tools/pages/worker.js, which stands above this in sw.js: its labs were at demo/<name>/ until January 2027, and are at lab/<name>/.
// A lab that somebody kept at its old address is fetched at the new one and only then let go. Until that has worked the old one stays, whole, and opens without a network as before.
{
  const was = `${SCOPE}demo/`, is = `${SCOPE}lab/`;
  const moved = (url) => (url.startsWith(was) ? is + url.slice(was.length) : null);
  const before = (url) => (url.startsWith(is) ? was + url.slice(is.length) : null);
  const [keepIt, renewIt, answer] = [keep, renew, page];

  keep = async (it) => {
    if (!moved(it)) return keepIt(it);
    await keepIt(moved(it));
    await (await open()).delete(it);
  };
  // This is called whenever a page has been kept, so all of them move by themselves, and not only those of another version: a new address alone changes no mark. What is then left at demo/ has
  // the mark of this version too, so it goes here, once no other tab is open.
  renew = async (it, more) => {
    for (const page of await pagesKept()) if (moved(page)) await keep(page).catch(() => {}); // it stays as it was, and works
    await renewIt(it, more);
    if ((await pagesKept()).some(moved) || !(await more.alone())) return;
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
