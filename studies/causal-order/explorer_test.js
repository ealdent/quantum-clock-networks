// Exercise the embedded program in Node with a minimal DOM for its controls.
// Layout and full browser behavior are not tested here.
const fs=require('fs'),vm=require('vm'),assert=require('node:assert/strict');
const html=fs.readFileSync('Order_Explorer.html','utf8');
const code=html.split('<script>')[1].split('</script>')[0];
const elements={};
for(const [,key] of html.matchAll(/ id="(\w+)"/g)){elements[key]={style:{},value:''}}
for(const [id,val] of Object.entries({shape:'ring',size:4,mode:'edge'}))elements[id].value=val;
const ctx=vm.createContext({document:{getElementById:(id)=>elements[id]},assert});
vm.runInContext(code,ctx);
assert.equal(elements.best.textContent,'1 / 7');
const init=elements.words.textContent;
elements.reverse.onclick();
assert.notEqual(elements.words.textContent,init);
elements.next.onclick();elements.prev.onclick();
elements.graph.onclick({target:{closest(){return {dataset:{v:"2"}}}}});
assert.equal(vm.runInContext("root",ctx),2);
let checks=0;
for(let type of ['ring','line','star','tri'])for(let s=3;s<=8;s++)for(let z of ['edge','vertex']){
 elements.shape.value=type;elements.size.value=s;elements.mode.value=z;
 for(let a=0;a<s;a++){
   elements.root.value=String(a);elements.root.onchange();
   let positive=type=='ring'?(z=='vertex'||s>=4):(type=='tri'&&z=='vertex');
   assert.equal(elements.best.textContent!='0',positive);
   if(type=='ring'&&z=='edge'&&s>3)assert.equal(elements.best.textContent,(s-3)+' / '+(2*s-1));
   assert(!elements.graph.innerHTML.includes("NaN"));
   assert(!elements.matrix.innerHTML.includes("undefined"));
   vm.runInContext("assert.equal(new Set(order).size,events.length);assert(paths.every(p=>new Set(p.V).size===p.V.length));assert.equal(counts.flat().reduce((s,x)=>s+x,0),paths.reduce((s,p)=>s+p.w.length*(p.w.length-1)/2,0))",ctx);
   checks++;
 }
}
console.log('Explorer logic passed for '+checks+' graph, reference and event combinations and control changes.');
