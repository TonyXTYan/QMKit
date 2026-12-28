import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { verifySharedCore, evidenceOf, sharedLab } from "../../tools/shared-ui.mjs";
import { installNativeToolbars } from "../../tools/shared-ui/vendor/native-toolbars.mjs";

test("shared core is pinned and every configured example is still a native source excerpt", ()=>{
  const lock=JSON.parse(readFileSync(new URL("../../labs-shared.lock",import.meta.url)));
  assert.equal(verifySharedCore(),lock.commit);
  const registry=JSON.parse(readFileSync(new URL("../../tools/shared-ui/registry.json",import.meta.url)));
  assert.ok(Object.keys(registry).length>=67);
  for(const [name,entry] of Object.entries(registry)){
    assert.equal(sharedLab(name),entry.workbench===true);
    if(entry.example){const e=evidenceOf(name);assert.ok(e,name);assert.ok(e.source.includes(entry.example.revision));}
  }
});

test("narrow native toolbar moves the original nodes, preserves focus, restores native canvas reservations",()=>{
  const focused={focus(opts){assert.equal(opts.preventScroll,true);this.restored=true}};
  const doc={activeElement:focused};
  function node(){const classes=new Set();return {classes,classList:{add:k=>classes.add(k),remove:k=>classes.delete(k)},contains(el){return el===focused},remove(){this.removed=true}}}
  const top=node(),row=node(),stage=node();stage.ownerDocument=doc;
  const calls=[];
  const box={parentElement:stage,querySelector:sel=>sel===".qmkit-tools"?top:null,before:el=>calls.push(["before",el]),after:el=>calls.push(["after",el]),append:el=>calls.push(["append",el])};
  const main={box,row,room:50,head:12,bar:row};let resize=0,change,gone;
  const view={main,resize(){resize++},on(name,fn){assert.equal(name,"gone");gone=fn}};
  const query={matches:false,addEventListener(type,fn){assert.equal(type,"change");change=fn},removeEventListener(type,fn){assert.equal(type,"change");assert.equal(fn,change);this.removed=true}};
  installNativeToolbars(view,{querySelector:s=>s===".stage"?stage:null},query);
  assert.deepEqual(calls,[]);
  query.matches=true;change();change();
  assert.deepEqual(calls,[["before",top],["after",row]]);
  assert.deepEqual([main.room,main.head,main.bar],[0,0,null]);
  assert.ok(stage.classes.has("native-flow-stage"));assert.ok(focused.restored);assert.equal(resize,1);
  query.matches=false;change();
  assert.deepEqual(calls.slice(2),[["append",row],["append",top]]);
  assert.deepEqual([main.room,main.head,main.bar],[50,12,row]);assert.equal(resize,2);
  query.matches=true;change();gone();
  assert.ok(query.removed&&row.removed&&top.removed);
});
