// Use the native recorded thumbnail where it exists. Respect the catalogue's
// motion budget, system preference and visibility. A static still always remains.
const videos=[...document.querySelectorAll('.card video')],visible=new Set();
const mq=matchMedia('(prefers-reduced-motion: reduce)');
const sync=()=>{let count=0;const moving=document.documentElement.dataset.catalogueMotion==='true'&&!document.hidden;
 for(const video of videos){
  const play=moving&&visible.has(video)&&!video.closest('[hidden]')&&count<4;
  if(play){count++;video.play().catch(()=>{})}else video.pause();
 }
};
for(const video of videos)video.addEventListener('playing',()=>video.classList.add('on'),{once:true});
const observer=new IntersectionObserver(es=>{for(const e of es){if(e.isIntersecting)visible.add(e.target);else visible.delete(e.target)}sync()});
videos.forEach(v=>observer.observe(v));addEventListener('physics-catalogue-motion',sync);document.addEventListener('visibilitychange',sync);mq.addEventListener('change',sync);sync();
