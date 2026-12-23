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
