// Where the files that are not scripts lie when the demos are loaded as modules. In a bundle, which is one file by itself, tools/bundle.mjs
// puts another in its place.

/** The bytes of a file by its path from here. With the mark that tools/fresh.mjs gave this module, so that no older one comes out of the browser's store. */
export async function bytes(path) {
  const answer = await fetch(new URL(path + new URL(import.meta.url).search, import.meta.url));
  if (!answer.ok) throw new Error("it is not on this copy of the site");
  return answer.arrayBuffer();
}
