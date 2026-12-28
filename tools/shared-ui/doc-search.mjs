import { docSearchIndex } from "./doc-search-index.mjs";

const fold = text => String(text).normalize("NFKD").replace(/\p{M}/gu, "").toLocaleLowerCase();
const LIMIT = 40;
function safeRoute(route, root) {
  if (typeof route !== "string" || !/^[A-Za-z0-9_./-]+\.html$/.test(route) ||
      route.startsWith("/") || route.split("/").includes("..")) return null;
  const url = new URL(route, root);
  if (url.origin !== root.origin || !url.pathname.startsWith(root.pathname) || url.search || url.hash) return null;
  return url;
}

/** Installs a small static search in the native guide index. No remote service. */
export function installDocSearch({kit, host, root, refresh = () => {}}) {
  if (!host || host.querySelector(".doc-search-native") || !Object.hasOwn(docSearchIndex,kit)) return;
  const docsRoot = new URL(root);
  if (docsRoot.origin !== location.origin || !docsRoot.pathname.endsWith("/docs/")) return;
  const pages = docSearchIndex[kit].filter(([route])=>safeRoute(route,docsRoot));
  const css = new URL("./doc-search.css",import.meta.url).href;
  if (![...document.querySelectorAll("link[rel=stylesheet]")].some(el=>el.href===css)) {
    const link = Object.assign(document.createElement("link"),{rel:"stylesheet",href:css});
    document.head.append(link);
  }
  const originals = [...host.children].filter(el=>el.tagName!=="SUMMARY");
  const wrap = document.createElement("div");
  wrap.className="doc-search-native";
  wrap.innerHTML='<form role="search" aria-label="Documentation search"><label class="search-label">Search documentation<input type="search" name="q" placeholder="Title or section" maxlength="120" autocomplete="off" aria-controls="native-doc-search-results"></label></form><p class="search-count" role="status" aria-live="polite"></p><ol class="search-hits" id="native-doc-search-results" hidden></ol>';
  host.querySelector("summary").after(wrap);
  const form=wrap.querySelector("form"), input=wrap.querySelector("input"), status=wrap.querySelector(".search-count"), results=wrap.querySelector(".search-hits");
  // Older kit navigation builds do not export their refresh function. Mirror
  // the live checked controls and canonical URL so result hrefs are correct
  // before activation, even when the existing click bridge is the only export.
  function refreshResults(){
    const q=new URLSearchParams(location.search);
    const selected=name=>document.querySelector(`[data-kit-view] input[name="${name}"]:checked`)?.value;
    const layout=q.get("layout")==="classic"?"classic":(["plain","academic"].includes(selected("layout")||q.get("layout"))?"academic":"modern");
    const theme=[selected("theme"),q.get("theme"),"system"].find(v=>["system","light","dark","contrast"].includes(v));
    const size=[selected("size"),q.get("size"),"100"].find(v=>["90","100","120","140","160"].includes(v));
    const motion=[selected("motion"),q.get("motion"),"system"].find(v=>["system","reduce","full"].includes(v));
    for(const a of results.querySelectorAll("a")){
      const url=new URL(a.href);
      url.searchParams.set("layout",layout);url.searchParams.set("theme",theme);
      url.searchParams.set("size",size);url.searchParams.set("motion",motion);a.href=url.href;
    }
    if(typeof refresh==="function")refresh();
  }
  document.addEventListener("physics-kit-reading-change",()=>queueMicrotask(refreshResults));
  document.addEventListener("change",()=>queueMicrotask(refreshResults));
  function saveQuery(q) {
    const url = new URL(location.href);
    if (q) url.searchParams.set("q",q); else url.searchParams.delete("q");
    if (url.href!==location.href) try { history.replaceState(history.state,"",url); } catch {}
  }
  function render({persist=true}={}) {
    const value=input.value.trim().slice(0,120);
    if(persist)saveQuery(value);
    originals.forEach(el=>el.classList.toggle("doc-search-obscured",!!value));
    results.replaceChildren();results.hidden=!value;
    if (!value) {status.textContent="";return;}
    const words=fold(value).split(/\s+/).filter(Boolean);
    const contains=text=>words.every(word=>fold(text).includes(word));
    const hits=[];
    for(const [route,title,headings] of pages) {
      if(contains(title))hits.push({route,title,score:3});
      for(const [anchor,heading] of headings){
        if(contains(heading))hits.push({route,title:heading,page:title,anchor,score:2});
        else if(contains(title+" "+heading)&&!contains(title))hits.push({route,title:heading,page:title,anchor,score:1});
      }
    }
    hits.sort((a,b)=>b.score-a.score);
    for(const hit of hits.slice(0,LIMIT)){
      const url=safeRoute(hit.route,docsRoot);if(!url)continue;
      if(hit.anchor)url.hash=hit.anchor;
      const li=document.createElement("li"), a=document.createElement("a");
      a.href=url.href;a.dataset.kitDestination="docs";a.textContent=hit.title;
      li.append(a);
      if(hit.page){const small=document.createElement("small");small.textContent=hit.page;li.append(small);}
      results.append(li);
    }
    status.textContent=hits.length?String(hits.length)+(hits.length===1?" result":" results")+(hits.length>LIMIT?"; showing first "+LIMIT:"")+".":"No results. Try a shorter term.";
    refreshResults();
  }
  form.addEventListener("submit",e=>{e.preventDefault();render();results.querySelector("a")?.focus();});
  input.addEventListener("input",()=>render());
  input.addEventListener("keydown",e=>{
    if(e.key==="Escape"&&input.value){e.preventDefault();e.stopPropagation();input.value="";render();}
    else if(e.key==="ArrowDown"&&results.querySelector("a")){e.preventDefault();results.querySelector("a").focus();}
  });
  results.addEventListener("keydown",e=>{
    const links=[...results.querySelectorAll("a")],i=links.indexOf(e.target);
    if(i<0)return;
    if(e.key==="ArrowDown"&&i<links.length-1){e.preventDefault();links[i+1].focus();}
    else if(e.key==="ArrowUp"){e.preventDefault();(links[i-1]||input).focus();}
    else if(e.key==="Escape"){e.preventDefault();input.focus();}
  });
  function restore(){
    const q=new URLSearchParams(location.search).get("q")||"";
    input.value=q.slice(0,120);
    if(input.value.trim())host.open=true;
    render({persist:false});
  }
  restore();
  addEventListener("pageshow",restore);
  addEventListener("popstate",restore);
}
