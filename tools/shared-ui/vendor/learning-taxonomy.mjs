// Reviewed source-backed learning affinities for QMKit only.
// Suggested QM1/QM2/QFT groupings are affinities, not official course assignments.
export const LEVELS=Object.freeze({intro:'Introduction / beginner',first:'First course',second:'Second course',advanced:'Advanced',unclassified:'Not classified'});
export const PURPOSES=Object.freeze({educational:'Educational',game:'Game',sandbox:'Sandbox',research:'Research',utility:'Utility',webxr:'WebXR',experimental:'Experimental physics'});
export const COURSES=Object.freeze({qm1:'QM1 (suggested)',qm2:'QM2 (suggested)',qft:'QFT (suggested)'});
export const AREAS=Object.freeze({"waves": "Waves", "foundations": "Foundations", "experimental-physics": "Experimental physics", "qubits-and-information": "Qubits and information", "cold-atoms": "Cold atoms", "light-and-atoms": "Light and atoms", "atoms": "Atoms", "statistical-mechanics": "Statistical mechanics", "lattices": "Lattices", "fields-and-symmetry": "Fields and symmetry", "methods": "Methods"});
const records=Object.freeze({
 "QMKit/tunnelling": {
  "level": "intro",
  "areas": [
   "waves"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/double-slit": {
  "level": "intro",
  "areas": [
   "waves"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/path-integral": {
  "level": "second",
  "areas": [
   "waves"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm2",
   "qft"
  ]
 },
 "QMKit/aharonov-bohm": {
  "level": "second",
  "areas": [
   "waves"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/carpet": {
  "level": "first",
  "areas": [
   "waves"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/sandbox": {
  "level": "intro",
  "areas": [
   "waves"
  ],
  "purpose": [
   "sandbox"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/eigenstates": {
  "level": "first",
  "areas": [
   "waves"
  ],
  "purpose": [
   "sandbox",
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/fourier-flight": {
  "level": "first",
  "areas": [
   "waves"
  ],
  "purpose": [
   "game",
   "sandbox"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/galton": {
  "level": "first",
  "areas": [
   "waves"
  ],
  "purpose": [
   "sandbox",
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/bowling": {
  "level": "intro",
  "areas": [
   "waves"
  ],
  "purpose": [
   "game"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/golf": {
  "level": "intro",
  "areas": [
   "waves"
  ],
  "purpose": [
   "game"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/catch": {
  "level": "intro",
  "areas": [
   "waves"
  ],
  "purpose": [
   "game"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/pool": {
  "level": "second",
  "areas": [
   "waves"
  ],
  "purpose": [
   "game"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/scars": {
  "level": "advanced",
  "areas": [
   "waves"
  ],
  "purpose": [
   "research"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/interpretations": {
  "level": "first",
  "areas": [
   "foundations"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/polarisers": {
  "level": "intro",
  "areas": [
   "foundations",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/stern-gerlach": {
  "level": "intro",
  "areas": [
   "foundations",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/zeno": {
  "level": "first",
  "areas": [
   "foundations"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/epr": {
  "level": "first",
  "areas": [
   "foundations",
   "qubits-and-information",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/bell": {
  "level": "first",
  "areas": [
   "foundations",
   "qubits-and-information",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/eraser": {
  "level": "first",
  "areas": [
   "foundations",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/collapse": {
  "level": "advanced",
  "areas": [
   "foundations"
  ],
  "purpose": [
   "educational",
   "research"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/reference-frames": {
  "level": "advanced",
  "areas": [
   "foundations"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/gravity-entanglement": {
  "level": "advanced",
  "areas": [
   "foundations"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/xr-bell": {
  "level": "first",
  "areas": [
   "foundations"
  ],
  "purpose": [
   "webxr",
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/bloch": {
  "level": "intro",
  "areas": [
   "qubits-and-information"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/decoherence": {
  "level": "first",
  "areas": [
   "qubits-and-information",
   "foundations"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/qubit-decoherence": {
  "level": "second",
  "areas": [
   "qubits-and-information",
   "foundations"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/density-matrix": {
  "level": "second",
  "areas": [
   "qubits-and-information"
  ],
  "purpose": [
   "sandbox",
   "educational"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/teleportation": {
  "level": "first",
  "areas": [
   "qubits-and-information",
   "foundations"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/grover": {
  "level": "first",
  "areas": [
   "qubits-and-information"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/shor": {
  "level": "second",
  "areas": [
   "qubits-and-information"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/ion-gate": {
  "level": "second",
  "areas": [
   "qubits-and-information",
   "cold-atoms",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/stirap-courier": {
  "level": "second",
  "areas": [
   "qubits-and-information"
  ],
  "purpose": [
   "game"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/noughts": {
  "level": "intro",
  "areas": [
   "qubits-and-information"
  ],
  "purpose": [
   "game"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/gate-noughts": {
  "level": "first",
  "areas": [
   "qubits-and-information"
  ],
  "purpose": [
   "game"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/cat": {
  "level": "second",
  "areas": [
   "light-and-atoms"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/jaynes-cummings": {
  "level": "second",
  "areas": [
   "light-and-atoms"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/number-states": {
  "level": "second",
  "areas": [
   "light-and-atoms"
  ],
  "purpose": [
   "sandbox",
   "educational"
  ],
  "courses": [
   "qm2",
   "qft"
  ]
 },
 "QMKit/hong-ou-mandel": {
  "level": "first",
  "areas": [
   "light-and-atoms",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/ghost": {
  "level": "second",
  "areas": [
   "light-and-atoms",
   "foundations",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/spdc": {
  "level": "advanced",
  "areas": [
   "light-and-atoms",
   "foundations",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/squeezing": {
  "level": "advanced",
  "areas": [
   "light-and-atoms",
   "qubits-and-information",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/laser": {
  "level": "first",
  "areas": [
   "light-and-atoms",
   "experimental-physics"
  ],
  "purpose": [
   "sandbox",
   "educational",
   "experimental"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/laser-amplifier": {
  "level": "first",
  "areas": [
   "light-and-atoms",
   "experimental-physics"
  ],
  "purpose": [
   "game",
   "educational",
   "experimental"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/hydrogen": {
  "level": "intro",
  "areas": [
   "atoms"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/sculptor": {
  "level": "first",
  "areas": [
   "atoms"
  ],
  "purpose": [
   "sandbox"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/periodic": {
  "level": "intro",
  "areas": [
   "atoms"
  ],
  "purpose": [
   "game",
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/starlight": {
  "level": "intro",
  "areas": [
   "atoms"
  ],
  "purpose": [
   "game",
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/xr-sculptor": {
  "level": "first",
  "areas": [
   "atoms"
  ],
  "purpose": [
   "webxr",
   "sandbox"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/condensate": {
  "level": "first",
  "areas": [
   "cold-atoms",
   "atoms",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/fermi-sea": {
  "level": "first",
  "areas": [
   "cold-atoms",
   "atoms",
   "statistical-mechanics",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/hanbury-brown-twiss": {
  "level": "second",
  "areas": [
   "cold-atoms",
   "light-and-atoms",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/cooling-arcade": {
  "level": "first",
  "areas": [
   "cold-atoms",
   "experimental-physics"
  ],
  "purpose": [
   "game",
   "educational",
   "experimental"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/bragg": {
  "level": "second",
  "areas": [
   "cold-atoms",
   "light-and-atoms",
   "experimental-physics"
  ],
  "purpose": [
   "utility",
   "educational",
   "experimental"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/interferometer": {
  "level": "second",
  "areas": [
   "cold-atoms",
   "light-and-atoms",
   "experimental-physics"
  ],
  "purpose": [
   "game",
   "educational",
   "experimental"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/superposed-bragg": {
  "level": "advanced",
  "areas": [
   "cold-atoms",
   "light-and-atoms",
   "experimental-physics"
  ],
  "purpose": [
   "utility",
   "research",
   "experimental"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/calm-condensate": {
  "level": "advanced",
  "areas": [
   "cold-atoms",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/feedback-cooling": {
  "level": "advanced",
  "areas": [
   "cold-atoms",
   "experimental-physics"
  ],
  "purpose": [
   "educational",
   "experimental"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/quantum-fluid": {
  "level": "advanced",
  "areas": [
   "cold-atoms",
   "statistical-mechanics"
  ],
  "purpose": [
   "research"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/xr-condensate": {
  "level": "first",
  "areas": [
   "cold-atoms"
  ],
  "purpose": [
   "webxr",
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/bloch-oscillations": {
  "level": "first",
  "areas": [
   "lattices",
   "waves"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/hofstadter": {
  "level": "second",
  "areas": [
   "lattices",
   "waves"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/topological-conveyor": {
  "level": "advanced",
  "areas": [
   "lattices"
  ],
  "purpose": [
   "game"
  ],
  "courses": [
   "qm2"
  ]
 },
 "QMKit/noether": {
  "level": "first",
  "areas": [
   "fields-and-symmetry"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm1",
   "qft"
  ]
 },
 "QMKit/symmetry": {
  "level": "second",
  "areas": [
   "fields-and-symmetry"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm2",
   "qft"
  ]
 },
 "QMKit/quantum-field": {
  "level": "second",
  "areas": [
   "fields-and-symmetry"
  ],
  "purpose": [
   "educational"
  ],
  "courses": [
   "qm2",
   "qft"
  ]
 },
 "QMKit/standard-model": {
  "level": "advanced",
  "areas": [
   "fields-and-symmetry"
  ],
  "purpose": [
   "educational",
   "sandbox"
  ],
  "courses": [
   "qm2",
   "qft"
  ]
 },
 "QMKit/universe": {
  "level": "advanced",
  "areas": [
   "fields-and-symmetry"
  ],
  "purpose": [
   "sandbox"
  ],
  "courses": [
   "qm2",
   "qft"
  ]
 },
 "QMKit/perturbation": {
  "level": "first",
  "areas": [
   "methods"
  ],
  "purpose": [
   "utility",
   "educational"
  ],
  "courses": [
   "qm1"
  ]
 },
 "QMKit/gpu": {
  "level": "advanced",
  "areas": [
   "methods"
  ],
  "purpose": [
   "utility"
  ],
  "courses": [
   "qm2"
  ]
 }
});

// Stable source keys for both the root index and native kit adapters.
export const taxonomyFor=item=>records[typeof item==='string'?item:item.key||item.kit+'/'+item.name]||{level:'unclassified',areas:[],purpose:[],courses:[]};
export const levelOrder=Object.keys(LEVELS);
export const learningRank=item=>Math.max(0,levelOrder.indexOf(taxonomyFor(item).level));
export const compareLearning=(a,b)=>learningRank(a)-learningRank(b);
const FACETS=[{key:'purpose',title:'Purpose',labels:PURPOSES},{key:'area',title:'Physics areas',labels:AREAS},{key:'level',title:'Learning level',labels:LEVELS},{key:'course',title:'Course affinities (suggested)',labels:COURSES}];
const valuesFor=(meta,key)=>key==='level'?[meta.level]:key==='area'?meta.areas:key==='course'?meta.courses:meta.purpose;
const keys=FACETS.flatMap(f=>Object.keys(f.labels).map(v=>f.key+':'+v));
const aliases={...Object.fromEntries(keys.map(k=>[k.split(':')[1],k])),course_QM1:'course:qm1',course_QM2:'course:qm2',course_QFT:'course:qft'};
export function parseFilters(value){
 const list=Array.isArray(value)?value:String(value||'').split(',');
 const out=new Set();
 for(const x of list){const s=String(x).trim(); const k=keys.includes(s)?s:aliases[s];if(keys.includes(k))out.add(k)}
 return keys.filter(k=>out.has(k));
}
export function matchTaxonomy(item,filters){
 const selected=parseFilters(filters),meta=taxonomyFor(item);
 return FACETS.every(f=>{const picks=selected.filter(s=>s.startsWith(f.key+':')).map(s=>s.slice(f.key.length+1));return !picks.length||picks.some(p=>valuesFor(meta,f.key).includes(p));});
}
export function taxonomyText(item){
 const m=taxonomyFor(item);
 return [LEVELS[m.level],...m.purpose.map(v=>PURPOSES[v]),...m.areas.map(v=>AREAS[v]),...m.courses.map(v=>COURSES[v])].filter(Boolean).join(' · ');
}
export function taxonomySearch(item){return taxonomyText(item);}
export function taxonomyLabels(item){return taxonomyFor(item);}
export function installTaxonomyFilters(before,onChange){
 const owner=before.parentNode;
 const wrapper=document.createElement('fieldset');wrapper.className='learning-filters';
 const legend=document.createElement('legend');legend.textContent='Lab tags';wrapper.append(legend);
 const hint=document.createElement('p');hint.className='learning-hint';hint.textContent='Choose any tags in a group; combine groups to narrow results.';wrapper.append(hint);
 const views=new Map();
 for(const f of FACETS){
  const details=document.createElement('details');details.className='learning-facet';
  const summary=document.createElement('summary');summary.textContent=f.title;details.append(summary);
  const box=document.createElement('div');box.className='learning-choices';details.append(box);
  if(f.key==='course'){const note=document.createElement('small');note.className='learning-hint';note.textContent='Suggested study tracks, not official syllabus assignments.';details.append(note);}
  wrapper.append(details);views.set(f.key,{details,summary,box,signature:''});
 }
 owner.insertBefore(wrapper,before);
 if(!document.querySelector('link[data-learning-taxonomy]')){
  const style=document.createElement('link');style.rel='stylesheet';style.href=new URL('./learning-taxonomy.css',import.meta.url);style.dataset.learningTaxonomy='true';document.head.append(style);
 }
 let selected=[];
 function sync(items,filters){
  selected=parseFilters(filters);
  for(const f of FACETS){
   const v=views.get(f.key),available=new Set(items.flatMap(i=>valuesFor(taxonomyFor(i),f.key)));
   // A selected value remains visible even when changing kit/subject scopes.
   const options=Object.entries(f.labels).filter(([k])=>available.has(k)||selected.includes(f.key+':'+k));
   v.details.hidden=!options.length;
   const signature=options.map(([k])=>k).join('|');
   if(signature!==v.signature){
    v.signature=signature;v.box.replaceChildren(...options.map(([key,label])=>{
     const l=document.createElement('label'),i=document.createElement('input');i.type='checkbox';i.value=f.key+':'+key;
     i.onchange=()=>{const next=new Set(selected);i.checked?next.add(i.value):next.delete(i.value);selected=parseFilters([...next]);onChange(selected);};
     l.append(i,' '+label);return l;
    }));
   }
   for(const input of v.box.querySelectorAll('input'))input.checked=selected.includes(input.value);
   const count=selected.filter(x=>x.startsWith(f.key+':')).length;v.summary.textContent=f.title+(count?' ('+count+')':'');
  }
 }
 return {sync};
}
