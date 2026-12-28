// Move, never duplicate, native toolbar DOM into normal flow on narrow pages.
// Its picture remains one authoritative View. Keeping the canvas box intact
// preserves both normalised pointer coordinates and DOM pin positioning.
export function installNativeToolbars(view, section, query=matchMedia('(max-width: 560px), (max-height: 480px)')) {
  const main = view.main, box = main?.box, stage = section.querySelector('.stage');
  if (!box || !stage || box.parentElement!==stage) return;
  const row=main.row, top=box.querySelector('.qmkit-tools');
  if (!row && !top) return;
  const original={room:main.room,head:main.head,bar:main.bar};
  let active=false;
  function restore(){
    if(!active)return;
    const focused=stage.ownerDocument.activeElement;
    for(const el of [row,top]) if(el){el.classList.remove('native-flow-toolbar');box.append(el)}
    Object.assign(main,original);
    stage.classList.remove('native-flow-stage');
    active=false;
    if(focused && (row?.contains(focused)||top?.contains(focused))) focused.focus({preventScroll:true});
    view.resize();
  }
  function update(){
    if(!query.matches){restore();return}
    if(active)return;
    const focused=stage.ownerDocument.activeElement;
    if(top){top.classList.add('native-flow-toolbar');box.before(top)}
    if(row){row.classList.add('native-flow-toolbar');box.after(row)}
    // The bars are outside the canvas, so their *real* heights are taken
    // by normal layout and no invisible 50px reservation is appropriate.
    main.room=0;main.head=0;main.bar=null;
    stage.classList.add('native-flow-stage');active=true;
    if(focused && (row?.contains(focused)||top?.contains(focused))) focused.focus({preventScroll:true});
    view.resize();
  }
  query.addEventListener('change',update);
  view.on('gone',()=>{query.removeEventListener('change',update);if(active){row?.remove();top?.remove()}});
  update();
}
