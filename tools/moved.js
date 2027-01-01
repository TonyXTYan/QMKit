
// What QMKit adds to the worker of the shared pages, tools/pages/worker.js, which stands above this in sw.js: its labs were at demo/<name>/ until January 2027, and are at lab/<name>/.
// A lab that somebody kept at its old address is fetched at the new one and only then let go. Until that has worked the old one stays, whole, and opens without a network as before.
{
  const was = `${SCOPE}demo/`, is = `${SCOPE}lab/`;
  const moved = (url) => (url.startsWith(was) ? is + url.slice(was.length) : null);
  const before = (url) => (url.startsWith(is) ? was + url.slice(is.length) : null);
  const [keepIt, answer] = [keep, page];

  // renew() above calls this for every page that is kept, whenever a page of a new version has been, so all of them move by themselves.
  keep = async (it) => {
    if (!moved(it)) return keepIt(it);
    await keepIt(moved(it));
    await (await open()).delete(it);
  };
  page = async (request) => {
    const { url } = request, to = moved(url), from = before(url);
    if (to && (await kept(to))) return Response.redirect(to);
    if (from && !(await kept(url)) && (await kept(from))) return fetch(request).catch(() => Response.redirect(from));
    return answer(request);
  };
}
