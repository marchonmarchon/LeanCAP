"use strict";
const el=id=>document.getElementById(id);
for(const button of document.querySelectorAll('nav button')) button.onclick=()=>{
  for(const m of document.querySelectorAll('main'))m.hidden=m.id!==button.dataset.view;
  for(const b of document.querySelectorAll('nav button'))b.setAttribute('aria-pressed',String(b===button));
};
async function request(payload){
 const res=await fetch('/api',{method:'POST',headers:{'Content-Type':'application/json','X-Session':document.querySelector('meta[name=session]').content},body:JSON.stringify(payload)});
 const data=await res.json();
 if(!res.ok)throw Error(data.error||'Check failed');
 return data;
}
let revision=0,worksheet=0,url,capture=null,link=null;
function reset(){
 link=null;el('comparison').textContent='';el('ack').hidden=true;
 revision++;
 el('status').textContent='No verdict';el('proof').textContent='';
 el('info').textContent='Only the exact model and selected label will be checked.';
 el('download').hidden=true;el('download').removeAttribute('href');
 if(url)URL.revokeObjectURL(url);
}
el('model').oninput=()=>{el('ld').value='';reset()};
el('label').onchange=reset;
el('ld').onchange=async()=>{
 reset();el('model').value='';
 const file=el('ld').files[0],id=revision;
 if(!file)return;
 if(file.size>200000){el('info').textContent='Studio accepts up to 200,000 bytes. Use the CLI for larger matrices.';return}
 const raw=new Uint8Array(await file.arrayBuffer());
 if(id!==revision)return;
 if(raw.some(v=>v<32||v>126)){el('info').textContent='Use one ASCII line with no trailing newline.';return}
 el('model').value=new TextDecoder("utf-8",{fatal:true}).decode(raw);
};
el('check').onclick=async()=>{
 const previous=link;
 reset();
 if(previous){link=previous;el('comparison').textContent=JSON.stringify(link,null,2);el('ack').hidden=link.comparison!=='structural match'||!!link.review_id}
 const id=revision,model=el('model').value,label=el('label').value;
 const current=()=>id===revision&&el('model').value===model&&el('label').value===label;
 el('check').disabled=true;el('status').textContent='Checking in Lean…';
 try{
  const d=await request({op:'verify',model,label});
  if(!current())return;
  const rows=model.slice(4).split(' ; ').map(r=>r.split(' '));
  const side=upper=>rows.some((r,i)=>rows.some((_,j)=>(upper?j>i:j<i)&&Number(r[2*j])!==0));
  const lyap=model.startsWith('M ')&&rows.length>=4&&rows.length<=10&&side(true)&&side(false);
  const poly=model.startsWith('P ');
  if(d.receipt.model!==model||d.receipt.label!==label||d.receipt.translation_verified!==false||d.receipt.capability!==(model.startsWith('R ')?'rational-linearization':model.startsWith('I ')?(label==='enclosed'?'interval-enclosure':'root-isolation'):poly?'polynomial-linearization':model.startsWith('M ')?(model.split(';').length>=4?lyap?(label==='neutral'?'exact-matrix-neutral':label==='growing'?'exact-matrix-growth':'lyapunov-matrix-stability'):'triangular-matrix-spectrum':'exact-matrix-spectrum'):'planar-polynomial-spectrum'))throw Error('Evidence mismatch');
  const bytes=Uint8Array.from(atob(d.archive),c=>c.charCodeAt(0));
  url=URL.createObjectURL(new Blob([bytes],{type:'application/zip'}));
  el('download').href=url;el('download').hidden=false;
  el('status').textContent='Verified literal · '+label;
  el('info').textContent=d.receipt.scope+'. Source translation, runtime behavior and paper conclusions are unverified.';
  el('proof').textContent=JSON.stringify(d.receipt,null,2);
  if(link&&link.literal.model_sha256===d.receipt.model_sha256&&link.claim===label){
   el('info').textContent+=' Review status: '+link.comparison+' · '+link.review+'.';
  }
 }catch(err){if(current()){el('status').textContent='Unverified';el('info').textContent=err.message}}
 finally{el('check').disabled=false}
};
function showTrace(d){
 const panel=el('trace');
 const lines=d.source_text.split(/\r?\n/);
 const section=document.createElement('details');
 const head=document.createElement('summary');
 head.textContent='Original assignment lines and output order';
 section.append(head);section.open=true;
 function item(label,n){
   const pre=document.createElement('pre');
   pre.textContent=label+' · '+n+'  '+(lines[n-1]||'');
   section.append(pre);
 }
 if(d.definition_line)item(d.function,d.definition_line);
 for(const g of d.guards||[])if(g.line)item('Nonzero denominator',g.line);
 for(const b of d.bindings||[])item(b.name,b.line);
 for(const [key,pos] of Object.entries(d.locations||{})){
   if(Array.isArray(pos))pos.forEach((n,i)=>item(key+' row '+(i+1),n));
   else if(/^line [0-9]+/.test(pos))item(key,parseInt(pos.slice(5)));
 }
 if(section.childElementCount>1)panel.replaceChildren(section);
}
function clearSheet(){el('trace').replaceChildren();reset();capture=null;worksheet++;el('review').textContent='Review required';el('sheet').textContent=''}
for(const k of ['states','source','lang','dynamics','target','context','profile','params'])el(k).oninput=clearSheet;
el('inspect').onclick=()=>prepare(true);
el('read').onclick=()=>prepare(false);
async function prepare(inspect){
 clearSheet();const id=worksheet;
 try{
  const file=el('source').files[0];if(!file||file.size>150000)throw Error('Choose a source file up to 150,000 bytes.');
  const raw=new Uint8Array(await file.arrayBuffer());
  if(id!==worksheet)return;
  let text='';for(const n of raw)text+=String.fromCharCode(n);
  const input={op:'worksheet',bytes:btoa(text),language:el('lang').value,states:el('states').value.split(',').map(s=>s.trim())};
  if(inspect){
   const out=await request({op:'inspect',bytes:input.bytes,language:input.language});
   if(id===worksheet)el('sheet').textContent=JSON.stringify(out,null,2);
   return;
  }
  const profile=el('profile').value,opts=el('context').value.trim()||'{}';
  if(!profile&&opts!=='{}')throw Error('Select a source convention for these bindings');
  if(!opts.startsWith('{')||!opts.endsWith('}'))throw Error('Use a JSON object');
  input.context=profile?('{"profile":'+JSON.stringify(profile)+(opts.slice(1,-1).trim()?','+opts.slice(1,-1):'')+'}'):'null';
  const pf=el('params').files[0];
  if(pf && input.op==='worksheet'){
   if(!profile || pf.size>16384)throw Error('Select a profile and parameter JSON up to 16 KiB');
   const buf=await pf.arrayBuffer();
   const data=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(buf);
   const sha=Array.from(new Uint8Array(await crypto.subtle.digest('SHA-256',buf)),x=>x.toString(16).padStart(2,'0')).join('');
   if(id!==worksheet)return;
   input.context=input.context.slice(0,-1)+',"parameter_json":'+JSON.stringify(data)+',"parameter_sha256":"'+sha+'"}';
  }
  const d=await request(input);
  if(id===worksheet){reset();capture=input;showTrace(d);}
  if(id===worksheet)el('review').textContent=d.reader_blocks.length?'Association withheld · '+d.reader_blocks.join(' '):'Unverified · check state order and units';
  if(id===worksheet)el('sheet').textContent=JSON.stringify(d,null,2);
 }catch(err){if(id===worksheet){el('review').textContent='Withheld';el('sheet').textContent=err.message}}
};
window.addEventListener('pageshow',event=>{if(event.persisted){reset();clearSheet()}});

async function compare(ack){
 const prev=link;
 reset();
 const id=revision,model=el('model').value,label=el('label').value;
 try{
  const result=await request({op:'compare',source:capture,model,label,ack,dynamics:el('dynamics').value,target:JSON.parse(el('target').value.trim()||'null')});
  if(id!==revision)return;
  if(ack&&(!prev||prev.revision!==result.revision||prev.literal.model_sha256!==result.literal.model_sha256||prev.claim!==label))throw Error('Recheck current inputs');
  link=result;
  el('comparison').textContent=JSON.stringify(result,null,2);
  el('ack').hidden=result.comparison!=='structural match'||ack;
 }catch(err){if(id===revision)el('comparison').textContent=err.message}
}
el('preview').onclick=()=>compare(false);
el('ack').onclick=()=>compare(true);
