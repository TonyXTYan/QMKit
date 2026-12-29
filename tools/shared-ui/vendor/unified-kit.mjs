// Preserve the original QMKit home bookmarks for individual simulation names.
// Category bookmarks are handled by catalogue-v50; library and backend
// fragments now resolve to ordinary sections in the same document.
const legacyLabs=new Set([...document.querySelectorAll('a.card[href]')].map(a=>new URL(a.href).pathname).filter(path=>path.includes('/demo/')).map(path=>path.split('/').filter(Boolean).at(-1)));
function revealHash(){
 let id;
 try{id=decodeURIComponent(location.hash.slice(1))}catch{return}
 if(!id||!legacyLabs.has(id))return;
 const target=new URL('demo/'+encodeURIComponent(id)+'/',location.href);
 target.search=location.search;location.replace(target.href);
}
addEventListener('hashchange',revealHash);
addEventListener('pageshow',revealHash);
revealHash();
