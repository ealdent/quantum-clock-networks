// Interactive examples for the internal-observer studies. All presets are predictions.
function interventionLab(route) {
  const pages = ["questions","renew","accuracy","shared","links","pulses","pattern","decision","filters","copies","pairing","carrier","return","relay","contact"];
  const page = route.split("/")[1];
  if (!pages.includes(page)) return;
  const article = $(".manuscript",detail);
  const host = document.createElement("section");
  host.className = "intervention-lab";
  host.setAttribute("aria-labelledby", "trialTitle");
  host.id = page+"Lab";
  // Define the two deliveries and the readings before asking visitors to choose labels.
  const anchor = page==="questions" ? $$("p",article)[3] :
    page==="renew" ? $$("p",article)[3] :
    page==="accuracy" ? $$("p",article)[1] :
    ["links","pulses","pattern","shared"].includes(page) ?
    $("table",article)?.closest(".table-wrap") || $("table",article) :
    page==="decision" ? $$("p",article)[3] :
    page==="filters" ? $("ol",article) : null;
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

  if (page==="questions") {
    const cases=[["bell","Proposed pairs"],["separate","Separate stationary pairs"],
      ["shared","Shared starting phase"]];
    const labels=["LL","LH","HL","HH","A","B"];
    host.innerHTML=heading("Look for the two changing answers",
      "Each cell gives the chance of agreement, in percent. Lina picks a row and Max picks a column. Compare the outlined cells as you change how their equipment was prepared.")+
      tabs("Preparation of clocks and meters",cases)+
      `<div class="rate-grid" role="table" aria-label="Percent agreement by Lina’s row and Max’s column">
        <div role="row"><span role="columnheader">%</span>${labels.map(v=>`<span role="columnheader">${v}</span>`).join("")}</div>
        ${labels.map((v,i)=>`<div role="row"><span role="rowheader">${v}</span>
          ${labels.map((_,j)=>`<b role="cell" data-row="${i}" data-col="${j}"></b>`).join("")}</div>`).join("")}
      </div>
      <p class="trial-hint">L means low and H means high, clock first and meter second. A and B compare LH with HL at two different phases. The total energy of those alternatives is equal.</p>
      ${outcome("menuVerdict")}
      <p class="trial-hint">The second tab shows one separate stationary input. The proof in this article excludes all such independent inputs from an exact fit. Tab three permits a correlation between suppliers.</p>`;
    presets(cases,([key])=>{
      // In the site basis both pairs together give (1/2) sum_x |x,x>.
      // Matched diagonal buttons see 1/4. The two opposite quadratures
      // have signed correlation 1/2 if the LH–HL term is retained.
      all(".rate-grid b").forEach(cell=>{
        const i=+cell.dataset.row, j=+cell.dataset.col;
        const changed=i>=4 && j>=4 && i!==j;
        const chance=i===j && i<4 ? 62.5 : changed && key!=="separate" ? 75 : 50;
        cell.textContent=String(chance);
        cell.dataset.value=chance;
        cell.classList.toggle("marked",changed);
        cell.setAttribute("aria-label",`Lina ${labels[i]}, Max ${labels[j]}, ${chance}% agreement`);
      });
      const [title,body]={
        bell:["75% on A–B and B–A","Both clocks share a superposition of low and high. The two meters share a second one. The two suppliers prepare their pairs independently."],
        separate:["Two cells fall to 50%","The suppliers erase the phase of each pair independently. The low and high populations are unchanged. The two highlighted correlations disappear."],
        shared:["All 36 rates match the proposed pairs","The suppliers forget one common time shift. Their joint state is stationary. No allowed follow-up conversation can reveal the difference on this equipment."]
      }[key];
      tell("menuVerdict",title,body);
    },"bell");
    return;
  }

  if (page==="renew") {
    const cases=[["independent","Proposed pairs"],["planned","Prearranged switches"],["outside","Hidden link"]];
    const timing=[["none","Skip the writer"],["now","Read immediately"],["end","Read at the end"]];
    const memory=[["blank","Blank"],["classical","Unknown position"],["coherent","Uniform superposition"]];
    host.innerHTML=heading("Can a stationary imitation survive?",
      "Lina and Max each have a three-level clock, a meter and a switch with six positions. A writer stores a first reading of each switch in a memory. Next each switch controls a turn. Both people compare their clocks with their meters.")+
      `<h3>1. How was the test prepared?</h3>`+tabs("Input and hidden paths",cases)+
      `<p id="renewSource" class="memory-note"></p><h3>2. When do they read the memories?</h3>`+
      tabs("Memory timing",timing,"timing")+
      `<section id="memoryControls"><h3>3. How do the memories start?</h3>`+
      tabs("Starting positions",memory,"pointer")+
      `<p id="renewMemory" class="memory-note"></p></section>
      <div class="count-band">
        <span>Both use 0<br>and say yes<b id="renewHigh"></b></span>
        <span>Both use 1<br>and say yes<b id="renewLow"></b></span>
        <span>All other<br>trials<b id="renewOther"></b></span>
      </div>
      <p class="trial-hint">Expected counts per 972 trials. All first readings count. Actual results fluctuate.</p>
      ${outcome("renewVerdict")}
      <p class="trial-hint"><a href="#review/memories">Why a quantum memory can defeat the test →</a></p>`;
    const state={mode:"planned",timing:"end",pointer:"blank"};
    function show(){
      for (const [key,v] of Object.entries(state)) choose(key,v);
      const skipped=state.timing==="none";
      const working=!skipped && state.pointer!=="coherent";
      const changed=state.mode==="planned" && working;
      get("#memoryControls").hidden=skipped;
      get("#renewSource").textContent={
        independent:"Both pairs are prepared independently, as are the initial switch labels. No hidden connection.",
        planned:"The supplier has correlated the switches with the clocks and links in advance. The switches cover every link to the meters.",
        outside:"The clocks and meters share a phase outside the turns. The choices are genuinely independent."
      }[state.mode];
      get("#renewMemory").textContent={
        blank:"Each memory starts at zero. The writer records the first result faithfully.",
        classical:"The unknown old positions shift the written labels. The final settings are still fresh, even if the old positions were correlated.",
        coherent:"An equal superposition stays unchanged when shifted. The writer leaves the switches alone. Reading the memory gives random labels."
      }[state.pointer];
      get("#renewHigh").textContent=changed ? 1 : 3;
      get("#renewLow").textContent=changed ? 1 : 0;
      get("#renewOther").textContent=changed ? 970 : 969;
      if (state.mode==="independent") {
        tell("renewVerdict","The proposed signal survives","The two counts differ. The starting switch labels were already independent. The timing of the memory reading does not affect these predictions.");
      } else if (state.mode==="outside") {
        tell("renewVerdict","A stationary explanation still fits","Even perfectly independent settings cannot remove the prior correlation outside the turns. This source reproduces the whole prediction.");
      } else if (changed) {
        tell("renewVerdict","The imitation loses the difference","This stationary input predicts one hit in each column. Every stationary input with fresh settings and all links controlled predicts equal rates. Reading early gives no extra evidence.");
      } else {
        tell("renewVerdict","The imitation reproduces the difference",skipped ?
          "The supplier’s original plan survives. Try using the writer with blank memories." :
          "Neither writer has changed the prearranged switches. The recorded positions look random, but the settings still follow the supplier’s plan.");
      }
    }
    for(const key of Object.keys(state)) all("[data-"+key+"]").forEach(b=>b.onclick=()=>{
      state[key]=b.dataset[key];
      show();
    });
    show();
    return;
  }

  if (page==="shared") {
    const cases=[2,3,4,5,6].map(n=>[String(n),n+" levels"]);
    host.innerHTML=heading("How many values can the suppliers share?",
      "Both observers independently choose a setting. Look at the cases where their settings match. The bars show the predicted chance of two yes answers over one cycle, scaled to the peak.")+
      tabs("Clock levels",cases)+
      `<div id="sharedCurve" aria-label="Double-yes probability by common setting"></div>
      <div class="trial-checks">
        <div>At the peak <strong id="sharedPeak"></strong></div>
        <div>Sum of the other rates <strong id="sharedRest"></strong></div>
        <div>Difference <strong id="sharedMargin"></strong></div>
      </div>
      <label for="sharedCount">Shared values allowed <output id="sharedSize"></output></label>
      <input id="sharedCount" type="range" min="1" max="5" step="1" value="4">
      ${outcome("sharedVerdict")}
      <p class="trial-hint">The peak appears twice in the full scan of <b id="sharedOptions"></b> choices each. Any window of one cycle containing a peak has the same total. The bound concerns true probabilities. It does not include sampling error.</p>`;
    const count=get("#sharedCount");
    function draw(m){
      const r=2*m-1;
      count.max=r;
      count.value=r-1;
      get("#sharedOptions").textContent=2*r;
      const data=Array.from({length:r},(_,j)=>{
        const angle=Math.PI*j/r;
        return j===0 ? 1/(m*m) : (Math.sin(m*angle)/Math.sin(angle))**2/m**4;
      });
      get("#sharedCurve").innerHTML=data.map((v,j)=>
        `<span aria-label="Setting ${j}, ${pc(v)}" title="Both choose ${j} · ${pc(v)}">
          <i style="height:${100*v/data[0]}%"></i><b>${j}</b></span>`).join("");
      const rest=data.slice(1).reduce((a,b)=>a+b,0);
      get("#sharedPeak").textContent=pc(data[0]);
      get("#sharedRest").textContent=pc(rest);
      get("#sharedMargin").textContent=pts(data[0]-rest);
      count.oninput=()=>{
        const k=+count.value;
        get("#sharedSize").textContent=k+" of "+r;
        if(k<r){
          tell("sharedVerdict","At least one rate must differ",
            "A stationary source with this budget cannot reproduce the peak and its neighbors. It misses a rate by at least 1/"+(r*m**3)+" (about "+(100/(r*m**3)).toPrecision(3)+" percentage points). This guarantee applies to every smaller budget too.");
        }else{
          tell("sharedVerdict",r+" shared values suffice",
            "A uniform draw from "+r+" starting phases reproduces all answers, including unequal settings, on the same equipment. The source needs a connection outside the controls. Keeping a readable record of the draw inside the stationarity test changes the rules.");
        }
      };
      count.oninput();
    }
    presets(cases,([n])=>draw(+n),"3");
    return;
  }

  if (page==="accuracy") {
    const powers=[["4","75%"],["10","90%"],["100","99%"]];
    const budget=Array.from({length:17},(_,i)=>128*2**i);
    const fmt=x=>x.toLocaleString("en-US");
    const percent=x=>(100*x).toPrecision(3)+"%";
    host.innerHTML=heading("How much evidence can a batch give?",
      "Keep one private choice per person across the batch. The aim is to recognize the proposed source often and accept a stationary imitation as rarely as possible. Assume all connections are controlled.")+
      `<h3>Minimum chance of accepting the proposed source</h3>`+
      tabs("Detection probability",powers)+
      `<label for="budgetIndex">Clock pairs available <output id="budgetN"></output></label>
      <input type="range" min="0" max="${budget.length-1}" value="4" id="budgetIndex">
      <div class="trial-checks">
        <div>Settings per observer <strong id="budgetS"></strong></div>
        <div>Clock pairs used <strong id="budgetUsed"></strong></div>
        <div>Meter pairs used <strong id="budgetMeters"></strong></div>
      </div>
      <h3>How often can a stationary source pass?</h3>
      <div id="riskBars"></div>
      ${outcome("budgetVerdict")}
      <p class="trial-hint">The first figure is a lower bound on the worst-case risk of any permitted test at this power. The second is a ceiling for one specific construction. Both percentages are rounded. The gap between the bounds is open.</p>`;
    const slider=get("#budgetIndex");
    presets(powers,([n])=>{
      const r=+n;
      slider.min=budget.findIndex(N=>N>=32*r);
      slider.value=Math.max(+slider.min,+slider.value);
      slider.oninput=()=>{
        const N=budget[+slider.value], s=Math.floor(Math.sqrt(N/(8*r)));
        const used=8*r*s*s, floor=(1-1/r)/(4*Math.sqrt(N)), cap=(2*s-1)/(s*s);
        get("#budgetN").textContent=fmt(N);
        slider.setAttribute("aria-valuetext",fmt(N)+" clock pairs");
        get("#budgetS").textContent=fmt(s);
        get("#budgetUsed").textContent=get("#budgetMeters").textContent=fmt(used);
        // Percent labels are calculated separately so very small nonzero risks never round to zero.
        get("#riskBars").innerHTML=[["Unavoidable risk",floor],["Constructed test ceiling",cap]].map(
          ([label,x],i)=>`<div class="trial-bar${i?" other":""}"><span>${label}</span><b>${percent(x)}</b>
            <div class="guide-track"><i style="width:${x*100}%"></i></div></div>`).join("");
        tell("budgetVerdict", cap<1-1/r ? "A guaranteed separation" : "The conservative guarantees touch",
          "The test uses "+fmt(2*r*s*s)+" rounds of four comparisons. A stationary source can pass at most "+fmt(2*s-1)+" times in "+fmt(s*s)+" on average. The smallest budget shown depends on the detection probability. No finite batch makes the risk zero.");
      };
      slider.oninput();
    },"4");
    return;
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

  if (page==="filters") {
    const cases=[["ideal","Proposed source"],["joint","Prearranged choices"],
      ["fresh","Fresh choices"],["outside","Unchecked link"]];
    const checks=[["none","Skip checks"],["now","Read flags first"],["later","Read flags last"]];
    host.innerHTML=heading("Which explanation survives the checks?",
      "Give each person a three-level clock and six choices. Count a hit only when both people pick the specified number and both say yes.")+
      '<h3>1 · Select the input</h3>'+tabs("Source and connections",cases)+
      '<p id="sourceStory"></p><h3>2 · Check both choice registers</h3>'+
      tabs("When to check the flags",checks,"checktime")+
      `<div class="filter-counts">
        <h3>Expected counts in 34,992 trials</h3>
        <div class="trial-checks">
          <div><span>Checks failed</span><strong id="filterFail"></strong></div>
          <div><span>Both chose 0 and said yes</span><strong id="filterHigh"></strong></div>
          <div><span>Both chose 1 and said yes</span><strong id="filterLow"></strong></div>
          <div><span>All other trials</span><strong id="filterOther"></strong></div>
        </div>
        <div class="filter-line" id="filterShown"></div>
      </div>
      ${outcome("filterVerdict")}
      <p class="trial-hint">These are exact expectations, with no data collected. The total makes all four counts whole numbers. It is not a required sample size.</p>
      <p class="trial-hint"><a href="#review/sixinputs">See what a five-part check can miss →</a></p>`;
    const stories={
      ideal:"The two clocks share a quantum state. The meters share another, prepared independently. Both choice registers start in pure, uniform superpositions.",
      joint:"The source is stationary. It supplies both choices and both meters. Every five of its six inputs look just as they would with fresh classical labels. Only the full input reveals the correlation.",
      fresh:"Keep the same clocks and links as the prearranged source, but supply fresh choice registers in pure superpositions. The clocks and links together are still stationary.",
      outside:"The choices are fresh, but the meters already share correlations with the clocks and are beyond the controls. A stationary preparation on this hardware can imitate all the answers."
    };
    let source="joint", when="now";
    const count=n=>n.toLocaleString("en-US");
    function showFilters(){
      const checking=when!=="none", checked=checking && source==="joint";
      const constant=checked || source==="fresh";
      const total=34992, fail=checked?total*35/36:0;
      const hits=(total-fail)/(36*(constant?27:9)), other=constant?hits:0;
      get("#sourceStory").textContent=stories[source];
      get("#filterFail").textContent=checking?count(fail):"No check";
      get("#filterHigh").textContent=count(hits);
      get("#filterLow").textContent=count(other);
      get("#filterOther").textContent=count(total-fail-hits-other);
      get("#filterShown").textContent=when==="later"?"All flags and answers are read together at the end.":
        checking?"Flags are read before the turns. Any failure counts as a loss.":"The registers control the turns without a check.";
      const result=source==="outside"?["A stationary explanation survives.",
          "The checks can secure the choices. They cannot control a connection the observers cannot reach."]:
        source==="ideal"?["The proposed signal survives.","The two shared settings have different rates. With both checks and all links covered, no stationary input could do this."]:
        source==="fresh"?["The signal disappears.",
          "A common turn has no effect. Both settings give the same count, with or without checks."]:
        checking?["The prearranged source fails.",
          "It fails at least one check in 35 out of every 36 trials on average. The two hit counts are equal. Switching when the flags are read makes no difference."]:
          ["The imitation matches the proposed source.",
          "This stationary preparation reproduces all the answers when the observers trust the labels. Check the registers to separate the two explanations."];
      tell("filterVerdict",...result);
    }
    all("[data-checktime]").forEach(b=>b.onclick=()=>{when=b.dataset.checktime;choose("checktime",when);showFilters();});
    choose("checktime",when);
    presets(cases,([key])=>{source=key;showFilters();},"joint");
  }

  if (page==="pattern") {
    const cases=[["2","2 levels"],["3","3 levels"],["4","4 levels"],["6","6 levels"],["10","10 levels"]];
    host.innerHTML=heading("How close can a stationary source get?",
      "Give each person twice as many settings as clock levels. Compare the chance that both answer yes when they picked the same number. The source can use a hidden system that neither switch touches.")+
      tabs("Levels in each clock and meter",cases)+
      `<label for="hiddenBudget">Hidden levels allowed per trial<output id="hiddenCount" for="hiddenBudget"></output></label>
      <input type="range" min="1" step="1" id="hiddenBudget">
      <div class="pattern-key"><span>Independent pairs</span><span id="patternAlt"></span></div>
      <div id="patternChart" role="img"></div>
      <p class="trial-hint">Each column shows a shared setting number. Heights are relative to the highest probability for that clock size.</p>
      <div class="trial-checks">
        <div><span id="patternPeak"></span><strong id="peakRates"></strong></div>
        <div><span>All other shared settings</span><strong id="restRates"></strong></div>
      </div>
      ${outcome("patternVerdict")}
      <p class="trial-hint">The source may randomly change its hidden energies before each trial. The guarantee assumes exact private controls. Real data would need a sampling error estimate. <a href="#review/budget">Why the bound survives random choices →</a></p>`;
    const budget=get("#hiddenBudget");
    const divisor=(a,b)=>b===0?a:divisor(b,a%b);
    let m;
    const fmt = x=>+(100*x).toFixed(4)+"%";
    function compare() {
      const h=+budget.value, fit=h===m, high=1/(m*m);
      const total=m*m*(m-h+h*(m-1)), diff=(m-h)/total;
      get("#hiddenCount").textContent=h;
      const top=high-diff, alt=h+" hidden level"+(h===1?"":"s");
      const chart=get("#patternChart");
      get("#patternAlt").textContent=alt;
      chart.innerHTML=Array.from({length:2*m},(_,i)=>{
        const isTop=i%m===0;
        return `<div><i style="height:${isTop?100:0}%"></i><i style="height:${100*(isTop?top:diff)/high}%"></i><b>${i}</b></div>`;
      }).join("");
      chart.setAttribute("aria-label",`Shared choices from 0 to ${2*m-1}. At 0 and ${m}, independent pairs give ${fmt(high)} and the source with ${alt} gives ${fmt(top)}. Elsewhere they give zero and ${fmt(diff)}.`);
      get("#patternPeak").textContent="Both choose 0 or both choose "+m;
      get("#peakRates").textContent=fmt(high)+" vs "+fmt(top);
      get("#restRates").textContent="0% vs "+fmt(diff);
      if (fit) {
        tell("patternVerdict","Every outcome can match.",
          "With "+m+" suitably spaced hidden levels, a stationary source can reproduce even the cases where the settings differ. The source can choose its link energies and how to supply the meters.");
      } else {
        const g=divisor(m-h,total);
        tell("patternVerdict","The closest fit misses by "+((m-h)/g)+"/"+(total/g)+".",
          "That’s about "+(+(100*diff).toFixed(4))+" percentage points. Any stationary source with at most "+alt+" must miss at least one of these probabilities by that much. This example misses all of them by exactly that amount.");
      }
    }
    budget.oninput=compare;
    presets(cases,([key])=>{m=+key;budget.max=m;budget.value=m-1;compare();},"3");

    // A fixed three-level example isolates the distinction between size and spacing.
    const place=$$("h2",article).find(h=>h.textContent.includes("wrong levels"));
    if (place) {
      const box=document.createElement("section");
      box.className="intervention-lab";
      box.id="spectrumTrial";
      box.setAttribute("aria-labelledby","spectrumTrialHeader");
      box.innerHTML=`<h3 id="spectrumTrialHeader">Try a three-level clock. Which hidden energies would work?</h3>
        <p>Choose any subset of six integer energies for the hidden system. Each step of six gives the same phase. Assume twelve choices per person, enough to test all six energies.</p>
        <div class="trial-tabs" role="group" aria-label="Hidden energies">${Array.from({length:6},(_,i)=>`<button type="button" data-tone="${i}" aria-pressed="${i%2===0}">${i}</button>`).join("")}</div>
        ${outcome("toneVerdict")}`;
      place.nextElementSibling.after(box);
      const tones=$$("[data-tone]",box);
      function spectrum() {
        const on=tones.map(t=>t.getAttribute("aria-pressed")==="true");
        tones.forEach((t,i)=>t.disabled=on[i] && on.filter(Boolean).length===1);
        const triple=[[0,2,4],[1,3,5]].find(u=>u.every(i=>on[i]));
        $("strong",box).textContent=triple?"A stationary explanation fits.":"The phases cannot match.";
        $("#toneVerdict p",box).textContent=triple?
          "Energies "+triple.join(", ")+" give three equally spaced phases. The source can leave other levels unused.":
          "Try all three even numbers or all three odd numbers. At least one of these groups must be present.";
      }
      tones.forEach(t=>t.onclick=()=>{t.setAttribute("aria-pressed",String(t.getAttribute("aria-pressed")!=="true"));spectrum();});
      spectrum();
    }
  }

  if (page==="decision") {
    const cases=[["2","2 choices"],["4","4 choices"],["8","8 choices"],["16","16 choices"],["64","64 choices"]];
    host.innerHTML=heading("Can the answers identify the two choices?",
      "Lina and Max each keep their number for a whole batch. A scorer reads the answers, learns the difference between the numbers, and checks which pair best explains the answers. A tie loses. All trials count.")+
      tabs("Choices per person",cases)+
      `<label for="trialRounds">Repeats of four comparisons<output id="roundCount" for="trialRounds"></output></label>
      <input type="range" min="1" step="1" id="trialRounds">
      <label for="trialPhases">Distinct phases outside the controls<output id="phaseCount" for="trialPhases"></output></label>
      <input type="range" min="1" step="1" id="trialPhases">
      <p class="trial-hint">One phase gives the same limit as full control. Extra hidden phases can help a stationary source.</p>
      <div class="trial-bars" id="decisionRates"></div>
      ${outcome("decisionVerdict")}
      <div class="trial-buttons"><button type="button" id="decisionReset">Reset to the 99% target</button></div>
      <p class="trial-hint">Numerical bounds for independent Bell pairs. The source being tested can coordinate its entire batch. The upper bound allows any joint detector and can overestimate what the actual detector can do.</p>`;
    const rounds=get("#trialRounds"), phases=get("#trialPhases");
    let m, logR;
    const overlap=(p,q)=>Math.sqrt(p*q)+Math.sqrt((1-p)*(1-q));
    function worstOverlap() {
      // Two comparisons along each axis. Equal differences give sums of equal parity.
      const rates=Array.from({length:2*m-1},(_,i)=>[Math.cos,Math.sin].map(f=>.5+f(Math.PI*i/m)/4));
      let r=0;
      for (let i=0;i<rates.length;i++) for(let j=i+2;j<rates.length;j+=2) {
        const [a,b]=rates[i], [c,d]=rates[j];
        r=Math.max(r,(overlap(a,c)*overlap(b,d))**2);
      }
      return r;
    }
    function judge(){
      const n=+rounds.value,k=+phases.value;
      const miss=(m-1)*Math.exp(n*logR);
      const low=Math.max(0,1-miss), high=1-((m-k)/m)**2;
      get("#roundCount").textContent=n;
      get("#phaseCount").textContent=k;
      get("#decisionRates").innerHTML=bars([["Bell pairs · at least",low],["Stationary · at most",high,true]]);
      // Round the lower prediction down and the ceiling up. Never promise a perfect count.
      const labels=all("#decisionRates b");
      labels[0].textContent=Math.min(9999,Math.floor(10000*low))/100+"%";
      labels[1].textContent=Math.ceil(10000*high)/100+"%";
      const need=4*n;
      const cost=need.toLocaleString("en-US")+" clock pairs and "+need.toLocaleString("en-US")+" meter pairs per batch. ";
      const gap=miss<((m-k)/m)**2;
      const title=gap?"The two ranges are separate.":k===m?"A stationary source can match every answer.":"These bounds overlap.";
      const reason=k===m?"The hidden levels need suitable energies. The source may also choose how to prepare and deliver the meters.":
        gap?(miss<1/(m*m)?"Even "+(m-1)+" hidden "+(m===2?"phase is":"phases are")+" insufficient. Exactly "+m+" suitable hidden levels can reproduce every answer.":
          "A stationary source with this limit on hidden phases cannot reach the predicted pass rate."):
        "This comparison alone cannot settle the question. Try more repeats or reduce the number of hidden phases.";
      tell("decisionVerdict",title,cost+reason);
    }
    function start(){
      const n=Math.ceil(Math.log(.01/(m-1))/logR);
      rounds.max=2*n; rounds.value=n; phases.max=m; phases.value=1; judge();
    }
    rounds.oninput=phases.oninput=judge;
    get("#decisionReset").onclick=start;
    presets(cases,([key])=>{m=+key;logR=Math.log(worstOverlap());start();},"8");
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
