const fs=require('node:fs'),vm=require('node:vm'),assert=require('node:assert/strict');
const html=fs.readFileSync('Arrow_Explorer.html','utf-8'),items={};
for(const [,id] of html.matchAll(/id="(\w+)"/g))items[id]={style:{},setAttribute(k,v){this[k]=v},addEventListener(k,v){this[k]=v}};
const get=i=>items[i];
for(const [id,v] of [['field',.6],['triples',1],['phase',90]])get(id).value=v;
const ctx=vm.createContext({document:{getElementById:get}});
vm.runInContext(html.split('<script>')[1].split('</script>')[0],ctx);
assert.equal(get('prob').textContent,'56.40%');assert.equal(get('cost').textContent,'0.531');
get('single').onclick();assert.equal(get('prob').textContent,'50.00%');get('double').onclick();
for(let i=1;i<=130;i++){
 get('field').value=i/100;
 for(let t of [-90,0,45,90,117,270]){
  get('phase').value=t;get('phase').input();
  assert(!get('up').d.includes('NaN'));assert(!get('down').d.includes('NaN'));
  if(i>=100)assert.equal(get('plus').textContent,get('minus').textContent);
 }
}
for(const m of [0,.1,.35,.5,.8,1]){
 let p=.5;
 for(const k of [1,2,5,10,25,50,100,250]){
   const q=ctx.majority(m,k);assert(q>=p-1e-10&&q<=1);
   if(k===1)assert(Math.abs(q-.5-m**3/8)<1e-12);
   p=q;
 }
 if(m===.8)console.log('m=0.8, 250 disjoint triples, success',p.toFixed(8));
}
console.log('Control logic passed for 780 field/phase settings and 48 grouped measurements.');
