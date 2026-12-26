// Interactive examples for the internal-observer studies. All presets are predictions.
function interventionLab(route) {
  const pages = ["links","pulses","copies","pairing","carrier","return","relay","contact"];
  const page = route.split("/")[1];
  if (!pages.includes(page)) return;
  const article = $(".manuscript",detail);
  const nav = $("nav.resource-links",detail);
  // Keep the story next to its example. All the other assessments follow the proof.
  article.after(nav);
  const host = document.createElement("section");
  host.className = "intervention-lab";
  host.setAttribute("aria-labelledby", "trialTitle");
  host.id = page+"Lab";
  // Define the two deliveries and the readings before asking visitors to choose labels.
  const anchor = ["links","pulses"].includes(page) ? $("table",article)?.closest(".table-wrap") || $("table",article) : null;
  (anchor || $("p",article)).after(host);
  const get = s => $(s,host), all = s => $$(s,host);
  const pc = n => +(n*100).toFixed(2)+"%";
  const pts = n => +(n*100).toFixed(2)+" points";
  const heading = (title,intro) => `<div class="kicker">Try the model · simulated predictions</div>
    <h2 id="trialTitle">${title}</h2><p>${intro}</p>`;
  const tabs = (label,items,id="mode") =>
    `<div role="group" aria-label="${label}" class="trial-tabs">${items.map(([key,text])=>
      `<button type="button" data-${id}="${key}" aria-pressed="false">${text}</button>`).join("")}</div>`;
  const choose = (id,value) => all(`[data-${id}]`).forEach(b=>
    b.setAttribute("aria-pressed",String(b.dataset[id]===String(value))));
  const outcome = id => `<div class="trial-outcome" id="${id}" aria-live="polite" aria-atomic="true">
      <strong></strong><p></p></div>`;
  function tell(id,title,body) {
    const box=get("#"+id);
    $("strong",box).textContent=title;
    $("p",box).textContent=body;
  }
  function bars(rows) {
    return rows.map(([label,n,tint])=>`<div class="trial-bar${tint?" other":""}">
      <span>${label}</span><b>${pc(n)}</b>
      <div class="guide-track"><i style="width:${100*n}%"></i></div></div>`).join("");
  }
  function presets(cases,update,initial) {
    const set = key => { choose("mode",key); update(cases.find(row=>row[0]===key)); };
    all("[data-mode]").forEach(b=>b.onclick=()=>set(b.dataset.mode));
    set(initial);
  }

  if (page==="links") {
    const sites = ["Lina","Max"];
    const cases = [["4","Four values"],["3","Three values"],["2","Two values"]];
    host.innerHTML = heading("Can a hidden connection still work?",
      "Each clock can contribute one unit of energy. To hide a two-unit change, the links must compensate by two units while leaving exactly the same two records. Here each step is a third of a unit, so look for totals six steps apart.")+
      tabs("Number of values available at each site",cases)+
      `<p class="trial-hint">Start with four values, then try three. The outlined steps show one way to hide the change. Select a box to change the label written for that step.</p>
      ${sites.map((name,i)=>`<div class="link-row">
        <label><input type="checkbox" id="mark${i}" checked> ${name} records</label>
        <div class="link-cells" role="group" aria-label="${name}’s ten labels">
        ${Array.from({length:10},(_,j)=>`<button type="button" data-site="${i}" data-level="${j}">
          <small>${j}</small><b></b></button>`).join("")}</div>
      </div>`).join("")}
      <div class="link-tally"><span>Hidden pairs left</span><strong id="linkCount"></strong></div>
      <div class="trial-buttons"><button type="button" id="linkReset">Reset both sites</button>
        <button type="button" id="linkNext">Show another route →</button></div>
      ${outcome("linkVerdict")}
      <p class="trial-hint">Each pair is two ways of distributing energy across the links. The four-value rule works for any finite set of energies. An unchecked extra link can still hide the change.</p>`;
    // Each candidate is a pair of memory configurations for the clock alternatives 00 and 11.
    const paths=[];
    for(let x=0;x<10;x++) for(let y=0;y<10;y++)
      for(let u=0;u<10;u++) {
        const v=x+y-u-6;
        if (v>=0 && v<10) paths.push([x,y,u,v]);
      }
    let size=4, labels, at=0;
    function refresh() {
      const on=sites.map((_,i)=>get("#mark"+i).checked);
      const same=(i,x,y)=>!on[i] || labels[i][x]===labels[i][y];
      const open=paths.filter(([a,b,c,d])=>same(0,a,c) && same(1,b,d));
      const picked=open.length ? open[at%open.length] : null;
      all("[data-level]").forEach(b=>{
        const i=+b.dataset.site, j=+b.dataset.level, v=labels[i][j];
        b.disabled=!on[i];
        b.dataset.color=v;
        b.classList.toggle("selected",!!picked && (picked[i]===j || picked[i+2]===j));
        $("b",b).textContent=on[i] ? v : "–";
        b.setAttribute("aria-label",`${sites[i]}, step ${j}, ${on[i]?"value "+v+", change value":"no record"}`);
      });
      get("#linkNext").disabled=open.length<2;
      get("#linkCount").textContent=`${open.length} of ${paths.length}`;
      if (!picked) {
        tell("linkVerdict","No stationary source fits these two links.",
          "Every possible pair of configurations leaves a distinguishing mark. Agreement must be the same with neither clock turned and both turned. The independent target gives 75% and 25%.");
      } else {
        const [a,b,c,d]=picked;
        const tags=on.map((s,i)=>s ? labels[i][picked[i]] : "off").join(", ");
        tell("linkVerdict","A stationary source still fits.",
          `Try steps (${a}, ${b}) and (${c}, ${d}). The sums are ${a+b} and ${c+d}, but both write (${tags}). The source can reproduce 75% and 25% with this route.`);
      }
    }
    function reset(n) {
      size=n; at=0;
      labels=sites.map(()=>Array.from({length:10},(_,j)=>Math.floor(j/3)%size));
      all("input").forEach(b=>b.checked=true);
      choose("mode",size); refresh();
    }
    all("input").forEach(b=>b.onchange=()=>{ at=0; refresh(); });
    all("[data-level]").forEach(b=>b.onclick=()=>{
      const row=labels[+b.dataset.site], j=+b.dataset.level;
      row[j]=(row[j]+1)%size;
      at=0; refresh();
    });
    get("#linkNext").onclick=()=>{ at++; refresh(); };
    get("#linkReset").onclick=()=>reset(4);
    presets(cases,([n])=>reset(+n),"4");
  }

  if (page==="copies") {
    const cases=[["first","2 and 3",2,3,1],["three","Try three copies",2,3,3],
      ["reduce","4 and 6",4,6,3],["irr","1 and √2",1,2,8]];
    host.innerHTML=heading("When can the energies balance?",
      "Both people have the same equipment. Each clock can go up by its gap, each meter down by its gap. They must balance at each site, using at most the number of copies you supply.")+
      tabs("Example gaps and copies",cases)+
      `<div class="trial-fields">
        <div><label for="gapA">Clock gap<output for="gapA" id="gapAVal"></output></label>
          <input type="range" min="1" max="8" step="1" id="gapA"></div>
        <div><label for="gapB">Meter gap<output for="gapB" id="gapBVal"></output></label>
          <input type="range" min="1" max="8" step="1" id="gapB"></div>
        <div><label for="sampleN">Copies of each pair<output for="sampleN" id="sizeVal"></output></label>
          <input type="range" min="1" max="8" step="1" id="sampleN"></div>
      </div>
      <div class="trial-checks">
        <div><span>Clock increases</span><strong id="needClocks"></strong></div>
        <div><span>Meter decreases</span><strong id="needMeters"></strong></div>
        <div><span>First useful batch</span><strong id="batchFirst"></strong></div>
      </div>
      ${outcome("sampleVerdict")}
      <p class="trial-hint">The sources use equal superpositions of both low and both high. Copies must be available together. A larger sample of separate readings cannot implement this comparison.</p>`;
    const a=get("#gapA"), b=get("#gapB"), n=get("#sampleN");
    const gcd=(i,j)=>j===0?i:gcd(j,i%j);
    let irr=false;
    function drawBatch(){
      const p=+a.value, q=+b.value, size=+n.value;
      get("#sizeVal").textContent=size;
      get("#gapAVal").textContent=p;
      get("#gapBVal").textContent=irr?"√2":q;
      b.disabled=irr;
      b.setAttribute("aria-valuetext",irr?"square root of two":String(q));
      const u=q/gcd(p,q), v=p/gcd(p,q), first=Math.max(u,v);
      get("#needClocks").textContent=irr?"No match":u+" × "+p+" = "+(u*p);
      get("#needMeters").textContent=irr?"No match":v+" × "+q+" = "+(v*q);
      get("#batchFirst").textContent=irr?"Never":String(first);
      if(irr) {
        tell("sampleVerdict","No finite batch works.",
          "No positive integer multiple of √2 equals a positive integer multiple of this clock gap. Choose another example to restore the meter control.");
      } else {
        const need=first-size;
        tell("sampleVerdict",need>0?"A stationary explanation still fits.":"A comparison can exclude every stationary handoff.",
          need>0?"The two totals can match only if you supply at least "+first+" copies of each pair.":
          "Both people can keep their local energy unchanged while the two clock groups change by "+(2*u*p)+" units together. Extra copies can stay as they are.");
      }
    }
    all("input").forEach(input=>input.oninput=()=>{choose("mode","");drawBatch();});
    presets(cases,([key,,p,q,m])=>{
      irr=key==="irr"; a.value=p;b.value=q;n.value=m;drawBatch();
    },"first");
  }

  if (page==="pulses") {
    const examples=[["none","Fully independent",0,0],["small","5 points of error",20,5],
      ["hidden","A perfect imitation",25,0]];
    host.innerHTML=heading("How much hidden correlation would it take?",
      "The target gives 75% agreement with both switches off and 25% with both on. Allow part of the source to escape the switches. How close can a stationary preparation get?")+
      tabs("Assumptions about the source",examples)+
      `<div class="trial-fields">
        <div><label for="outsideCost">Allowed correlation<output for="outsideCost" id="pulseCost"></output></label>
        <input type="range" min="0" max="25" step=".5" id="outsideCost"></div>
        <div><label for="worstAllowed">Error per setting<output for="worstAllowed" id="pulseAllowed"></output></label>
        <input type="range" min="0" max="25" step=".5" id="worstAllowed"></div>
      </div>
      <p class="trial-hint">Ten points of correlation means that replacing the joint state by its independent parts changes the chance of a yes by at most ten percentage points in any test.</p>
      <h3>One closest stationary prediction</h3><div class="trial-bars" id="pulseRates"></div>
      ${outcome("pulseVerdict")}
      <p class="trial-hint">Either switch alone gives 50% in both models. The mean gives all four settings equal weight. The correlation allowance needs separate justification.</p>`;
    const cost=get("#outsideCost"), limit=get("#worstAllowed");
    function render() {
      const c=+cost.value/100, d=+limit.value/100, miss=.25-c;
      get("#pulseCost").textContent=pts(c);
      get("#pulseAllowed").textContent=pts(d);
      get("#pulseRates").innerHTML=bars([["Both off",.5+c],["Both on",.5-c,true]]);
      tell("pulseVerdict",c+d>=.25-1e-10?"A stationary source fits.":"Every stationary source exceeds the allowance.",
        "The smallest possible worst error is "+pts(miss)+". The smallest mean error is "+pts(miss/2)+". One preparation attains both.");
    }
    cost.oninput=limit.oninput=()=>{choose("mode",""); render();};
    presets(examples,([,,c,d])=>{cost.value=c; limit.value=d; render();},"none");
  }

  if (page==="pairing") {
    const cases = [
      ["target","Independent pairs",[75,50,50,25],0],
      ["rival","A one-observer fit",[75,50,50,75],0],
      ["mild","No entanglement",[56.25,50,50,43.75],0],
      ["cross","Swap independent imitations",[50,50,50,50],0],
      ["shared","Swap with a shared phase",[75,50,50,25],0],
      ["linked","Only correlated",[100,50,50,100],0]
    ];
    const labels=["Neither turns","Max alone","Lina alone","Both turn","Possible error per rate"];
    host.innerHTML=heading("What could give these four rates?",
      "Each person compares a clock with a meter. Move the rates of matching answers. Independent here means the clocks were prepared separately from the meters. Each pair can still be entangled.")+
      tabs("Example preparations",cases)+
      `<div class="trial-fields">${labels.map((title,i)=>`<div>
        <label for="pair${i}">${title}<output for="pair${i}" id="pairOut${i}"></output></label>
        <input type="range" id="pair${i}" min="0" max="${i===4?50:100}" step="0.25"></div>`).join("")}</div>
      <div class="trial-checks">
        ${["Stationary, correlations allowed","Independent, any state","Stationary and independent"].map(
          (s,i)=>`<div><span>${s}</span><strong id="fit${i}"></strong></div>`).join("")}
      </div>
      ${outcome("pairVerdict")}
      <p class="trial-hint">The three rows test the exact rates. The box uses the error allowance. This tests agreement only. Individual answer frequencies can add information.</p>`;
    const inputs=all("input");
    function calculate(preset) {
      const p=inputs.map(b=>+b.value/100);
      p.forEach((n,i)=>get("#pairOut"+i).textContent=i===4?pts(n):pc(n));
      const [a,b,c,d,err]=p;
      const x=(a-d)/2, y=(b+c-1)/2, u=(a+d-1)/2, v=(c-b)/2;
      const r=Math.hypot(x,y), w=Math.hypot(u,v), eps=1e-10;
      const product=Math.sqrt(r)+Math.sqrt(w)<=.5+eps;
      const stationary=r<=eps && w<=.25+eps;
      [r+w<=.5+eps,product,stationary].forEach((ok,i)=>{
        get("#fit"+i).textContent=ok?"Fits":"Excluded";
        get("#fit"+i).classList.toggle("fails",!ok);
      });
      const trim=(t,budget)=>Math.max(0,Math.abs(t)-budget);
      const noisy=Math.abs(x)<=err+eps && Math.abs(y)<=err+eps &&
        Math.hypot(trim(u,err-Math.abs(x)),trim(v,err-Math.abs(y)))<=.25+eps;
      const cost=Math.hypot(trim(x,err),trim(y,err));
      const message = {
        rival:"This matches the independent pairs until both clocks turn.",
        cross:"Swapping meters across independent stationary copies removes their original link.",
        shared:"A phase shared across runs survives the swap. These rates are indistinguishable from the target.",
        mild:"All four qubits can be prepared without entanglement and still show a change.",
        target:"A stationary imitation needs a link between the two sources at zero error.",
        linked:"The ideal rates already rule out all independent preparations."
      }[preset];
      const detailLine = product ?
        `With this tolerance the least hidden correlation a stationary explanation needs is ${pc(cost)}, measured by the largest change in a yes probability relative to the product of its own marginals.` :
        r+w>.5+eps?"Even the ideal joint detector model fails on the exact rates. Check the setup and errors.":
        "The exact rates contradict independence. Changing the time dependence alone cannot repair that.";
      tell("pairVerdict",noisy?"A stationary independent input fits within the allowance.":
        "A stationary independent input is excluded at this tolerance.",[message,detailLine].filter(Boolean).join(" "));
    }
    inputs.forEach(b=>b.oninput=()=>{choose("mode","");calculate();});
    presets(cases,([k,,p,err])=>{
      [...p,err].forEach((v,i)=>inputs[i].value=v); calculate(k);
    },"target");
  }

  if (page==="carrier") {
    host.innerHTML=heading("Move just one memory level",
      "The two clocks together can carry 0, 2 or 6 units of energy. A stationary imitation needs a memory partner for each alternative. Can all three pairs add to the same total?")+
      `<label for="middleEnergy">Middle level<output id="middleRead" for="middleEnergy"></output></label>
      <input type="range" id="middleEnergy" min="1" max="5" step="1" value="2">
      <div class="trial-tabs" role="group" aria-label="Example memory spectra">
        <button data-middle="2">0, 2, 6</button><button data-middle="4">0, 4, 6</button>
      </div>
      <p class="trial-hint">Each cell adds a row energy to a column energy. Outlined cells have the most frequent total.</p>
      <div id="energySums"></div>
      ${outcome("carrierVerdict")}<p class="trial-hint">The two suggested spectra each have gaps of 2, 4 and 6. A list of gaps alone misses the distinction.</p>`;
    const input=get("#middleEnergy");
    function renderLevels() {
      const mid=+input.value, first=[0,2,6], mem=[0,mid,6];
      const totals=first.flatMap(x=>mem.map(y=>x+y));
      const count=t=>totals.filter(y=>y===t).length;
      const max=Math.max(...totals.map(count));
      const best=count(6)===max?6:totals.find(t=>count(t)===max);
      choose("middle",mid);
      get("#middleRead").textContent=mid;
      get("#energySums").innerHTML=`<table><caption>Clock pair ↓ · Memory →</caption>
        <thead><tr><th scope="col">+</th>${mem.map(y=>`<th scope="col">${y}</th>`).join("")}</tr></thead>
        <tbody>${first.map(x=>`<tr><th scope="row">${x}</th>${mem.map(y=>
          `<td class="${x+y===best?"energy-hit":""}">${x+y}</td>`).join("")}</tr>`).join("")}</tbody></table>`;
      tell("carrierVerdict",max+" of 3 alternatives can share total energy "+best+".",
        max===3?"A stationary source can pass every conserving test on the delivered clocks and meters.":
        "At the correct population the stationary signal is at most two thirds of the target. This source fails.");
    }
    all("[data-middle]").forEach(b=>b.onclick=()=>{input.value=b.dataset.middle;renderLevels();});
    input.oninput=renderLevels; renderLevels();
  }

  if (page==="return") {
    // Lottery order is neither, Lina alone, Max alone, both.
    const cases=[
      ["none","Undo everything",[1,0,0,0],"The first settings have no influence on later agreement."],
      ["lina","Lina keeps a copy",[0,1,0,0],"Only a change to Lina’s setting matters."],
      ["max","Max keeps a copy",[0,0,1,0],"Only a change to Max’s setting matters."],
      ["both","Both keep copies",[0,0,0,1],"Changing either comparison erases the signal."],
      ["halves","Two fair coins",[.25,.25,.25,.25],"Each site independently keeps a copy half the time."],
      ["together","One shared coin",[.5,0,0,.5],"Half the time both keep a copy. Otherwise neither does."],
      ["fallback","Only fallback bits",[1,0,0,0],"A record survives, but it contains only the random fallback. It does not change the later agreement."]
    ];
    host.innerHTML=heading("Which first reading still matters?",
      "Each observer can turn a clock before measuring it. Undo the first measurements, leaving any extra copies in place. Compare again with both turns off.")+
      tabs("Copies left behind",cases)+
      `<h3>Agreement on the second reading</h3>
      <div class="trial-bars" id="againRates"></div>${outcome("traceVerdict")}
      <p class="trial-hint">A hidden random phase can produce exactly the same effect as a copy, without storing any answer. The bars compare the four first settings.</p>`;
    presets(cases,([key,,w,why])=>{
      const [n,l,m]=w;
      const rates=[.75,.5+.25*(n+m),.5+.25*(n+l),.5+.25*n];
      get("#againRates").innerHTML=bars(["Neither turned","Lina turned","Max turned","Both turned"].map(
        (name,i)=>[name,rates[i],rates[i]<.75]));
      tell("traceVerdict",n===1?"No detectable change in these four rates.":
        `A fully reversed model misses by at least ${pts((1-n)/8)}.`,why+
        (n===1?"":" A fully reversed first reading gives one constant rate. The midpoint of the extremes minimizes the worst discrepancy."));
    },"both");
  }

  if (page==="relay") {
    const cases=[
      ["idle","No read",.5,"Start in the lowest-energy state. All allowed later operations give an even chance."],
      ["ignore","Ignore one read",.5,"The read supplies energy, but without its result the state is stationary and the score stays at one half."],
      ["use","Use one read",.5+Math.SQRT2/4,"Use the clock answer to decide a correction. Both answers count. This is optimal from the ground state under the stated restrictions."],
      ["two","Use two reads",1,"Two uses of the clock operation suffice from the ground state."],
      ["excited","Start excited",1,"One read suffices with an appropriate stationary state of energy one."],
      ["gate","Use a reversible gate",.5+Math.SQRT2/4,"A gate from the same ground state reproduces the output of the one-read strategy without storing an answer. This gate also breaks the energy symmetry."]
    ];
    host.innerHTML=heading("Does a good score require a reading?",
      "Two observers set private switches. The detector checks whether the answers have the required parity. Change how the device is prepared.")+
      tabs("Clock operation and starting state",cases)+
      `<div class="trial-bars" id="relayBars"></div>${outcome("relayVerdict")}
      <p class="trial-hint">The 50% ceiling applies to stationary reports under the specified nine-qubit energy law. An operation can change the state before the report.</p>`;
    presets(cases,([k,title,n,why])=>{
      get("#relayBars").innerHTML=bars([["Stationary report",.5],["Chosen procedure",n,true]]);
      tell("relayVerdict",title+" · "+pc(n)+" success",why);
    },"use");
  }

  if (page==="contact") {
    const x=(1-1/Math.sqrt(3))/2;
    const cases=[["limit","Best stationary score",x,x*(3-4*x)**2],["perfect","Perfect",0,1],
      ["test","Same score, different rates",0,.7],["fit","Stationary fit",.2,.9]];
    host.innerHTML=heading("Can a fixed starting state explain both rates?",
      "Two private choices flip phases on two ends of a link. One detector guesses “different” when its end is occupied. Vary how often it fires in the two cases.")+
      tabs("Example detector rates",cases)+
      ["Same choices","Different choices"].map((label,i)=>`<label for="contact${i}">${label}<output id="contactOut${i}" for="contact${i}"></output></label>
        <input type="range" min="0" max="100" step="0.001" id="contact${i}">`).join("")+
      `${outcome("contactVerdict")}<p class="trial-hint">This permits any one common contact. The optimum preset uses exact values internally. The controls show rounded rates.</p>`;
    const inputs=all("input");
    function compute(p,q) {
      get("#contactOut0").textContent=pc(p);
      get("#contactOut1").textContent=pc(q);
      const overlap=Math.sqrt(p*q)+Math.sqrt((1-p)*(1-q));
      const drift=Math.max(0,(Math.abs(1-2*p)-overlap)/2);
      tell("contactVerdict",pc((1-p+q)/2)+" success · "+(drift<1e-10?"stationary fit":"stationarity excluded"),
        drift<1e-10?"A stationary input and a suitable common contact can match both rates.":
        `The detector’s occupation probability must change by at least ${pts(drift)} between the unmarked start and the equal-choice result.`);
    }
    inputs.forEach(b=>b.oninput=()=>{choose("mode","");compute(...inputs.map(t=>t.value/100));});
    presets(cases,([k,t,p,q])=>{inputs[0].value=p*100;inputs[1].value=q*100;compute(p,q);},"limit");
  }
}
