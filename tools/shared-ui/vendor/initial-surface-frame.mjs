// The native view's flat canvas is opaque black until its worker returns a
// frame. Keep the stage's real theme and a truthful status during startup,
// then make the first actual frame available without requiring Play or IO.
export function showInitialSurfaceFrame(view) {
 const stage=view.main;
 if(view.playing||!view.demo.heavy||!stage?.drawn?.flat)return;
 const {canvas,notice}=stage;
 const previous={visibility:canvas.style.visibility,text:notice.textContent,hidden:notice.hidden,role:notice.getAttribute('role')};
 canvas.style.visibility='hidden';
 notice.textContent='Preparing the first frame…';
 notice.hidden=false;
 notice.setAttribute('role','status');
 let done=false,observer,offFrame,offGone;
 function finish(){
  if(done)return;
  done=true;observer?.disconnect();offFrame?.();offGone?.();
  canvas.style.visibility=previous.visibility;
  notice.textContent=previous.text;notice.hidden=previous.hidden;
  if(previous.role===null)notice.removeAttribute('role');
  else notice.setAttribute('role',previous.role);
 }
 function paint(){
  if(done||!view.shown||!canvas.clientWidth||!canvas.clientHeight)return;
  // tick(0) only sizes and paints this picture. It cannot advance the
  // simulator, change the worker's seek target or start playback.
  stage.tick(0);
  finish();
 }
 offFrame=view.on('frame',paint);
 offGone=view.on('gone',finish);
 observer=new ResizeObserver(paint);
 observer.observe(canvas);
 paint();
}
