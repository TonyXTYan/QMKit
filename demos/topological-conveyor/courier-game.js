// Mission design and scoring are ordinary functions; the physical simulation lives in js/rice-mele.js.
export const missions=[
  {name:"First delivery",brief:"Move one particle per cell boundary forward. Return almost completely to the lower band.",target:1,cycles:1,tolerance:.08,maxLoss:.025,deltaMax:.65,DeltaMax:1.15,biasMin:0,biasMax:1.40,deadline:18,initial:{delta:.25,Delta:.45,bias:0,duration:5,direction:1}},
  {name:"Return express",brief:"Reverse the delivery under a lighter lattice and a tight clock. Choose the orientation and keep the gap open.",target:-1,cycles:1,tolerance:.10,maxLoss:.035,deltaMax:.45,DeltaMax:.70,biasMin:0,biasMax:.9,deadline:12,initial:{delta:.22,Delta:.35,bias:0,duration:6,direction:1}},
  {name:"Two-cell crossing",brief:"A static offset is imposed by the substrate. Deliver two cells forward using two cycles before time runs out.",target:2,cycles:2,tolerance:.10,maxLoss:.025,deltaMax:.45,DeltaMax:.80,biasMin:.35,biasMax:.35,deadline:40,initial:{delta:.22,Delta:.42,bias:.35,duration:8,direction:1}}
];
export const scoreAttempt=(mission,params,frame)=>{
  const error=Math.abs(frame.q-mission.target),time=params.duration*mission.cycles;
  const checks={charge:error<=mission.tolerance,loss:frame.excitation<=mission.maxLoss,deadline:time<=mission.deadline+1e-8};
  const success=Object.values(checks).every(Boolean);
  const score=success?Math.round(100+100*Math.max(0,1-time/mission.deadline)+50*Math.max(0,1-error/mission.tolerance)+50*Math.max(0,1-frame.excitation/mission.maxLoss)):0;
  return {success,checks,error,time,score};
};

// The advanced part. Outside an assignment's limits, or with a coarser calculation than usual, a run is an experiment and earns nothing.
export const usual={nk:80,dt:.025};
export const wide={delta:[.02,1],Delta:[.05,3],bias:[-3,3],duration:[.5,60],cycles:[1,6]};
/** Least and most of every slider. */
export const limitsOf=(mission,free)=>free?wide:{delta:[.10,mission.deltaMax],Delta:[.20,mission.DeltaMax],bias:[mission.biasMin,mission.biasMax],duration:[2,mission.deadline/mission.cycles],cycles:[mission.cycles,mission.cycles]};
export const counts=(p,free)=>!free&&p.nk>=usual.nk&&p.dt<=usual.dt;
/** The moments of a run as comma-separated values, with its settings in the first line. */
export const tableOf=(p,history)=>[
  "# Rice-Mele pump, hbar = J = 1: "+["delta","Delta","bias","direction","duration","cycles","nk","dt"].map(k=>k+" = "+p[k]).join(", "),
  "time,theta,transported charge,upper-band excitation,A occupation,current",
  ...history.map(f=>[f.t,f.theta,f.q,f.excitation,f.subA,f.current].map(v=>+v.toPrecision(10)).join(",")),
].join("\n")+"\n";
