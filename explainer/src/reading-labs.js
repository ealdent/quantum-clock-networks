// Small, deterministic calculations attached to the study that justifies them.
// The controls change ideal predictions and error bounds, not empirical data.
const readingLabs = {
  "case/time-gauge/1": spacingLab,
  "case/time-gauge/26": sizeLab,
  "case/time-gauge/30": coinLab,
  "case/signal-information/1": similarityLab,
  "case/clock-record-time/1": archiveLab,
  "case/clock-record-time/2": sectorLab,
  "case/clock-record-time/3": binaryLab,
  "case/path-capacity/2": signalsLab,
  "case/path-capacity/11": orbitLab,
  "case/path-capacity/17": stationaryLab,
  "case/path-capacity/20": selectionLab,
  "case/path-capacity/23": dateBitLab,
  "case/path-capacity/31": keptLab,
  "case/path-capacity/5": area=>qubitLab(area,false),
  "case/path-capacity/6": area=>qubitLab(area,true),
  "case/programmable-measurements/5": detectorLab,
  "case/programmable-measurements/6": trineLab
};

function mountReadingLab(route) {
  const lab = readingLabs[route];
  if (!lab) return;
  const area = document.createElement("section");
  area.className = "reading-lab";
  const summary = $("article.manuscript > p.summary",detail);
  summary.after(area);
  lab(area);
  area.setAttribute("aria-labelledby",$("h2",area).id);
}

function labNumber(x, digits=3) {
  return Number(x.toFixed(digits)).toLocaleString("en-US",{maximumFractionDigits:digits});
}

function spacingLab(area) {
  area.innerHTML = `<p class="kicker">Try the bound · Two qubits</p>
    <h2 id="spacingHeading">Three readings, no dates</h2>
    <p>Shuffle three equally spaced readings A, B and C. You know how strongly two qubits interacted between each pair. A longer gap gives a larger score in the range shown. Can you always identify the middle reading?</p>
    <div class="reading-controls">
      <label>Spacing · phase per step <output id="zzAngle"></output>
        <input type="range" id="zzStep" min="1" max="50" step="0.5" value="37.5" aria-describedby="zzLaw"></label>
      <label>Error per score <output id="zzErrorText"></output>
        <input type="range" id="zzError" min="0" max="50" step="0.005" value="10"></label>
    </div>
    <div class="reading-actions">
      <button type="button" id="zzBest">Use best spacing</button>
      <button type="button" id="zzTie">Make the ranges touch</button>
    </div>
    <div id="zzPlot" aria-label="Possible reported scores, from zero to one hundred percent"></div>
    <div class="reading-result" aria-live="polite"><strong id="zzVerdict"></strong><p id="zzExplain"></p></div>
    <p id="zzLaw" class="caption">We divide the sum of squared minors by 16. If the short score is x, the long score is 4x(1 − x). The dots are predictions. Bands show the allowed errors, clipped to the display range. The error is in percentage points of this score, independent of how it was estimated.</p>
    <div class="resource-links">${link("review/frames","Derivation and assumptions")}${link("proof/ReadingOrder.zz_tolerance","Sharp threshold in Lean")}</div>`;
  const get = id=>area.querySelector("#"+id);
  const x = get("zzStep"), error = get("zzError");
  const pct = v=>labNumber(v,4)+"%";
  // A half-point short-score grid makes every exact boundary a multiple of 0.005.
  function update(atLimit=false) {
    const s = +x.value, l = 4*s*(100-s)/100, bound = (3*s*100-4*s*s)/200;
    if (atLimit) error.value=String(bound);
    const e = +error.value;
    const angle = labNumber(180/Math.PI*Math.asin(Math.sqrt(s/100)),2)+"°";
    get("zzAngle").textContent = angle;
    x.setAttribute("aria-valuetext",angle+" phase per step");
    get("zzErrorText").textContent = labNumber(e,4)+" points";
    error.setAttribute("aria-valuetext",get("zzErrorText").textContent);
    get("zzPlot").innerHTML = [["A and C",s],["B and C",s],["A and B",l]].map(([label,v],i)=>{
      const low = Math.max(0,v-e), high = Math.min(100,v+e);
      return `<div class="reading-bar${i===2?" longest":""}">
        <span>${label}</span><div aria-hidden="true"><b style="left:${low}%;width:${high-low}%"></b><i style="left:${v}%"></i></div>
        <span>${pct(low)} – ${pct(high)}</span></div>`;
    }).join("");
    const ok = e < bound;
    get("zzVerdict").textContent = ok ? "C must be in the middle" : "The middle can be any label";
    const reason = ok ? "Even at the extremes, A and B have the largest score. A → C → B and B → C → A both fit." :
      "If every pair reports "+pct((s+l)/2)+", the same table fits all three possible middle labels. No rule using only those scores can guarantee the right answer.";
    get("zzExplain").textContent = reason+" A guarantee requires less than "+labNumber(bound,4)+" points of error.";
  }
  x.oninput = error.oninput = ()=>update();
  get("zzBest").onclick = ()=>{ x.value="37.5"; update(); };
  get("zzTie").onclick = ()=>update(true);
  update();
}

function archiveLab(area) {
  area.innerHTML = `<p class="kicker">Try the limit · The same four qubits</p>
    <h2 id="archiveHeading">Could someone have stored both answers?</h2>
    <p>Imagine a supplier stores a list of probe states before learning which reader will be used. It can report a different label for each reader. A trusted test checks the reported state against that label on every trial.</p>
    <div class="reading-controls">
      <label>Required cycle score <output id="archiveNeed"></output>
        <input type="range" id="archiveCycle" min="0" max="90" step="0.5" value="45" aria-describedby="archiveUnit"></label>
      <label>Highest possible switch score <output id="archiveBest"></output>
        <span id="archiveMean"></span></label>
    </div>
    <div class="reading-actions">
      <button type="button" data-arc="45">Best equal scores</button>
      <button type="button" data-arc="90">Perfect cycle</button>
      <button type="button" data-arc="0">Perfect switches</button>
    </div>
    <div id="archiveChart"></div>
    <div class="reading-result"><strong id="archiveVerdict" aria-live="polite"></strong>
      <p>Choosing the quantum measurement on a fixed paired state gives 100% on either test. The choice selects different ways of producing the same average state. A single list with label changes alone cannot do that.</p></div>
    <p class="caption" id="archiveUnit">The score is an average projection probability. Six stored states suffice on the curved boundary. Here the source must average to the completely mixed state on the trusted four-dimensional subspace. Neither score measures elapsed time.</p>
    <div class="resource-links">${link("review/readers","Why six entries suffice")}${link("proof/ReaderArchive.tested_frontier","Upper bound")}${link("proof/ReaderArchive.perfect_reading","Quantum readout")}${link("case/clock-record-time/2","What does reading disturb?")}</div>`;
  const get = id=>area.querySelector("#"+id);
  const range = get("archiveCycle");
  const pct = n=>labNumber(n,4)+"%";
  function update() {
    const a=+range.value*Math.PI/180, x=75+25*Math.sin(a), y=75+25*Math.cos(a);
    get("archiveNeed").textContent=pct(x);
    get("archiveBest").textContent=pct(y);
    get("archiveMean").textContent=pct((x+y)/2)+" mean score";
    range.setAttribute("aria-valuetext",pct(x)+" cycle score");
    get("archiveVerdict").textContent = +range.value===45 ? "The best common score is "+pct(x) :
      "Giving one reader more certainty limits the other";
    get("archiveChart").innerHTML=[["Cycle",x],["Switches",y]].map(([name,score])=>
      `<div class="reading-bar"><span>${name}</span><div aria-hidden="true"><b style="left:0;width:${score}%"></b><i style="left:${score}%"></i></div><span>${labNumber(100-score,4)} points short</span></div>`).join("");
  }
  range.oninput=update;
  area.querySelectorAll("[data-arc]").forEach(b=>b.onclick=()=>{range.value=b.dataset.arc;update();});
  update();
}

function sectorLab(area) {
  area.innerHTML = `<p class="kicker">Try the tradeoff · Four clock levels</p>
    <h2 id="sectorHeading">What remains after a reading?</h2>
    <p>Start with matching clock and probe labels. In one run check the reported transformation on a probe entangled with a reference. In another run check whether the clock and probe labels still match after reading. Choose a required score on the first test.</p>
    <div class="reading-controls">
      <label>Required reading score <output id="sectorNeed"></output>
        <input type="range" id="sectorScore" min="25" max="100" step="any" value="100" aria-describedby="sectorScope"></label>
      <div>Best remaining match <output id="sectorKeep"></output></div>
    </div>
    <div class="reading-actions orbit-presets">
      <button type="button" data-pair="25">Preserve every match</button>
      <button type="button" data-pair="list">Match the list’s ceiling</button>
      <button type="button" data-pair="100">Perfect reading</button>
    </div>
    <div id="sectorPlot"></div>
    <div class="reading-result"><strong id="sectorVerdict" aria-live="polite"></strong><p id="sectorMeaning"></p></div>
    <p id="sectorScope" class="caption">Both settings have this exact curve. A clock-only measurement attains it. The failure rate refers to the original pairing test. Energy conservation during readout is a separate requirement.</p>
    <div class="resource-links">${link("case/clock-record-time/1","Which list?")}${link("review/readers","Calculation")}${link("proof/PairedTest.survival_le","Upper bound")}${link("proof/PairedTest.each_setting","Attainment")}${link("proof/PairedTest.above_mean","Two settings")}</div>`;
  const get = id=>area.querySelector("#"+id);
  const range=get("sectorScore"), ceiling=100*(6+Math.SQRT2)/8;
  const pct=n=>labNumber(n,4)+"%";
  function update() {
    const f=+range.value, keep=Math.min(100,(Math.sqrt(f)+Math.sqrt(3*(100-f)))**2/4);
    get("sectorNeed").textContent=pct(f);
    get("sectorKeep").textContent=pct(keep);
    range.setAttribute("aria-valuetext",pct(f)+" required score");
    get("sectorPlot").innerHTML=[["Reading",f],["Pairing",keep]].map(([name,score])=>
      `<div class="reading-bar"><span>${name}</span><div aria-hidden="true"><b style="left:0;width:${score}%"></b><i style="left:${score}%"></i></div><span>${pct(score)} pass</span></div>`).join("");
    get("sectorVerdict").textContent=f===25 ? "All pairings can survive" : "At least "+pct(100-keep)+" of pairings fail";
    get("sectorMeaning").textContent=Math.abs(f-ceiling)<1e-8 ?
      "This is the highest score a shared list of prewritten states can give both readers. Beat that average and at least one reader must disturb more pairings than this." :
      f===25 ? "A random label already scores one quarter. No interaction is needed." :
      "Even with repairs and extra storage, keeping more pairings would miss the requested score. Include every report, including failed attempts.";
  }
  range.oninput=update;
  area.querySelectorAll("[data-pair]").forEach(b=>b.onclick=()=>{
    range.value=b.dataset.pair==="list" ? ceiling : b.dataset.pair;
    update();
  });
  update();
}

function binaryLab(area) {
  area.innerHTML=`<p class="kicker">Try the bound · One bit</p>
    <h2 id="binaryHeading">Can we read the bit and put the device back?</h2>
    <p>Two labels stand for 0 and 1. Two more test the phase between them. Leave the clock alone and let the reader repair everything else. On separate runs, test whether the device is still in its original allowed space.</p>
    <div class="reading-controls">
      <label>Accuracy on the two bit labels <output id="bitAccuracy"></output>
        <input type="range" id="bitReport" min="50" max="100" value="90" step="0.1" aria-describedby="bitScope"></label>
      <div>Best return over all four labels <output id="bitKeep"></output></div>
    </div>
    <div class="reading-actions">
      <button type="button" data-bit="50">Guess</button><button type="button" data-bit="90">Nine in ten</button><button type="button" data-bit="100">Perfect report</button>
    </div>
    <div class="reading-result"><strong id="bitLoss" aria-live="polite"></strong>
      <p id="bitReason"></p></div>
    <p class="caption" id="bitScope">Every state in the original space must have the same calibrated clock state. These four labels encode a binary question. The previous four-transformation test uses different states and operations.</p>
    <div class="resource-links">${link("review/binary","Where is the bit?")}${link("proof/MemoryRecord.universal","One decoder")}${link("proof/BinaryRecord.physical","Limit with repairs")}${link("proof/BinaryRecord.sharp","Exact cost")}</div>`;
  const get=id=>area.querySelector("#"+id);
  const range=get("bitReport");
  function update() {
    const a=+range.value,e=(100-a)/100,loss=43.75*(1-2*Math.sqrt(e*(1-e)));
    get("bitAccuracy").textContent=labNumber(a)+"%";
    range.setAttribute("aria-valuetext",labNumber(a)+" percent accuracy");
    get("bitKeep").textContent=labNumber(100-loss,4)+"%";
    get("bitLoss").textContent=a===50 ? "A guess can leave every state intact" :
      "At least "+labNumber(loss,4)+"% fail the return test";
    get("bitReason").textContent=a===50 ? "No information is required to score one half on equally likely labels." :
      "One fixed measurement reaches this limit for every input in the allowed space. It may require access to the entire system outside the clock.";
  }
  range.oninput=update;
  area.querySelectorAll("[data-bit]").forEach(b=>b.onclick=()=>{range.value=b.dataset.bit;update();});
  update();
}

function signalsLab(area) {
  area.innerHTML=`<p class="kicker">Compare two codes · Pure signals</p>
    <h2 id="codesHeading">When is a third message useful?</h2>
    <p>The first code sends either endpoint with equal probability. The other spends half its path reaching a middle signal. It sends that signal 13.93% of the time and splits the rest evenly. Compare the information in the two average states.</p>
    <div class="reading-controls">
      <label>Path length in radians <output id="codeLength"></output>
        <input type="range" id="codeBudget" min="1.3" max="1.55" step="any" value="1.45" aria-describedby="codeScope"></label>
      <div>Three minus two, in nats <output id="codeGap"></output></div>
    </div>
    <div class="reading-actions">
      <button type="button" data-code="1.43">1.43 radians</button>
      <button type="button" data-code="exact">Certified example</button>
      <button type="button" data-code="1.45">1.45 radians</button>
    </div>
    <div id="codePlot"></div>
    <div class="reading-result"><strong id="codeVerdict" aria-live="polite"></strong><p id="codeMeaning"></p></div>
    <p class="caption" id="codeScope">Bars show Holevo information on a 0 to 1 nat scale. One nat is about 1.44 bits. The slider uses ordinary floating-point arithmetic. Lean proves a strict win at the highlighted length and every larger budget. The exact first transition remains open.</p>
    <div class="resource-links">${link("case/path-capacity/5","Why two levels fall short")}${link("review/paths","Derivation and limits")}${link("proof/PathMoments.three_levels","Continuous dimension proof")}${link("case/path-capacity/11","One fixed Hamiltonian")}${link("proof/PathCode.crossing","Certified example")}${link("check/path-capacity/certificate","Exact arithmetic")}${link("case/path-capacity/3","Search more codes")}${link("proof/PathFlow.from_integral","Finite support")}</div>`;
  const get=id=>area.querySelector("#"+id), range=get("codeBudget"), exactLength=1.44036603428;
  const entropy=eigs=>eigs.reduce((s,x)=>s-x*Math.log(x),0);
  function update(certified=false) {
    const L=certified?exactLength:+range.value;
    const p=0.139297634,r=0.270853333,a=(1-p)/2, x=Math.cos(L);
    const u=a*(1-r),s=1-u,z=Math.sqrt(s*s-4*a*p*(r-x));
    const binary=entropy([(1+x)/2,(1-x)/2]),ternary=entropy([u,(s-z)/2,(s+z)/2]);
    const delta=ternary-binary, near=Math.abs(delta)<1e-10;
    get("codeLength").textContent=labNumber(L,11);
    range.setAttribute("aria-valuetext",labNumber(L,11)+" radians");
    get("codeGap").textContent=certified ? "> 0.0000000000003" : (delta>=0?"+":"")+delta.toPrecision(5);
    get("codePlot").innerHTML=[["Two",binary],["Three",ternary]].map(([name,H])=>
      `<div class="reading-bar"><span>${name}</span><div aria-hidden="true"><b style="left:0;width:${100*H}%"></b><i style="left:${100*H}%"></i></div><span>${H.toFixed(7)} nats</span></div>`).join("");
    get("codeVerdict").textContent=certified ? "The triple wins even though the bars look equal" :
      near ? "Too close to call from this calculation" :
      delta>0 ? "The triple carries more information" : "The pair beats this particular triple";
    get("codeMeaning").textContent=certified ?
      "Lean proves the displayed margin. This triple beats any number of qubit messages and any pair in any finite dimension. The separate rational program certifies a smaller margin." :
      "Two pure signals achieve the qubit limit even when more labels are available. The displayed triple uses a third level and need not be the best triple.";
  }
  range.oninput=()=>update();
  area.querySelectorAll("[data-code]").forEach(b=>b.onclick=()=>{
    const exact=b.dataset.code==="exact";
    range.value=exact ? exactLength : b.dataset.code;update(exact);
  });
  update();
}

function orbitChart(svg,L,sender,partner,target=null,retention=false) {
  const bit=target!==null;
  const lower=bit ? .5 : 0;
  const a=sender(L), b=partner(L);
  const left=retention ? .5 : 0, span=retention ? .5 : Math.PI/2;
  const labels=retention?["50","62.5","75","87.5","100"]:["0","π/8","π/4","3π/8","π/2"];
  const x=l=>43+325*(l-left)/span, y=i=>174-158*(i-lower)/(1-lower);
  const ticks=bit?[.5,.625,.75,.875,1]:[0,.25,.5,.75,1];
  const path=f=>Array.from({length:101},(_,i)=>{
    const l=left+i*span/100;
    return (i?"L":"M")+x(l).toFixed(3)+" "+y(f(l)).toFixed(3);
  }).join("");
  svg.innerHTML=`
    <g fill="currentColor" font-size="13" text-anchor="end">
      ${ticks.map(v=>`<path d="M43 ${y(v)}h325" stroke="#bfcebf" stroke-width="0.8"/>
        <text x="36" y="${y(v)+4}">${bit?labNumber(100*v,1):v}</text>`).join("")}
    </g>
    <g fill="currentColor" font-size="13" text-anchor="middle">
      ${labels.map((t,i)=>`<text x="${x(left+i*span/4)}" y="198">${t}</text>`).join("")}
    </g>
    <path d="M${x(L)} 16V174" stroke="currentColor" stroke-dasharray="3 3"/>
    <path d="${path(sender)}" fill="none" stroke="var(--rust)" stroke-width="2.6"/>
    <path d="${path(partner)}" fill="none" stroke="var(--sea)" stroke-width="2.6" stroke-dasharray="6 3"/>
    ${bit?`<path d="M43 ${y(target)}h325" fill="none" stroke="var(--deep)" stroke-width="1.25" stroke-dasharray="1 3" stroke-linecap="round"/>
      <path d="M${x(L)-4} ${y(target)}l4 -4 4 4 -4 4Z" fill="var(--deep)"/>`:""}
    <circle cx="${x(L)}" cy="${y(a)}" r="6.4" stroke="var(--panel)" fill="var(--rust)"/>
    <circle cx="${x(L)}" cy="${y(b)}" r="4.2" stroke="var(--panel)" fill="var(--sea)"/>`;
}

// At each L and required retention fraction q, choose the least allowed half-gap.
// The two admissibility tests coincide at full retention and below the sender threshold.
function retainedOptima(L,q) {
  const stop=Math.PI/2, full=1/(1+Math.cos(L));
  let pure=L, mixed=L;
  if (L>0 && q>full) {
    pure=Math.acos(Math.max(0,Math.min(1,1/q-1)));
    let a=L,b=stop;
    for(let i=0;i<54;++i){
      const x=(a+b)/2;
      if(q*(1+(L/x)*Math.cos(x))>1) a=x;
      else b=x;
    }
    mixed=b;
    if(q===1) pure=mixed=stop;
  }
  const score=x=>L===0 ? .5 : .5+.5*(L/x)*Math.sin(x);
  return {full,pure,mixed,anyPure:score(pure),qubit:score(mixed)};
}

function keptLab(area) {
  area.innerHTML=`<p class="kicker">Count the failures · One guess per successful preparation</p>
    <h2 id="keepTitle">What if you only get to guess sometimes?</h2>
    <p>Someone reports getting 80% right. They also tell you how often the clock failed to give a reading. Could measuring a partner in a stationary pair explain both numbers?</p>
    <p>We compare two clocks under the same rule. When all attempts are included, each clock must have its initial energy populations, with no coherence between different energies. The receiver sees only the successful signals.</p>
    <div class="reading-controls">
      <label>Maximum motion <output id="keepL" for="keepLength"></output>
        <input type="range" id="keepLength" min="0" max="${Math.PI/2}" step="any" value="${Math.PI/4}"></label>
      <label>Fraction of attempts kept <output id="keepQ" for="keepFraction"></output>
        <input type="range" id="keepFraction" min="0.5" max="1" step="any" value="0.8"></label>
    </div>
    <div class="reading-actions orbit-presets">
      <button type="button" data-kept="all">Keep all</button>
      <button type="button" data-kept="four">4 of 5</button>
      <button type="button" data-kept="eight">8 of 11</button>
      <button type="button" data-kept="two">2 of 3</button>
      <button type="button" data-kept="full">Match sender</button>
      <button type="button" data-kept="reset">Reset to π/4</button>
    </div>
    <p>Best chance of a correct guess among the readings kept</p>
    <div class="orbit-key">
      <div>Pure clock · any finite size<strong id="keepPure"></strong></div>
      <div>Two levels · mixing allowed<strong id="keepMixed"></strong></div>
    </div>
    <svg class="orbit-chart" viewBox="0 0 384 209" role="img" aria-labelledby="keepChartCaption"></svg>
    <p class="caption" id="keepChartCaption">The horizontal axis shows the percentage of attempts kept. Height gives the percentage of guesses correct. The dotted line marks 80%. Keeping less than half gives the same limits as keeping half.</p>
    <div class="reading-result" aria-live="polite"><strong id="keepDecision"></strong>
      <p id="keepCount"></p><p id="keepBoundary"></p></div>
    <details><summary>What changes in the two clocks?</summary>
      <p id="keepDesign"></p>
      <p>Each clock uses one fixed evolution law. The budget measures how far the signal actually moves. For a mixed clock this can be smaller than the energy spread would suggest.</p>
    </details>
    <p class="caption">The preparation can fail before a guess. The receiver must answer on every signal received. The two labels are equally common among successes. These are exact probability limits, subject to rounding here. The optimum with more than two levels and mixed signals remains open here for intermediate rates.</p>
    <div class="resource-links">${link("review/kept","Read the argument")}${link("case/path-capacity/23","Count every trial")}${link("proof/ChosenDate.classification","Which pure clocks tie?")}${link("proof/MixedDate.Fit.maximum","Mixed qubit theorem")}${link("case/path-capacity/32","Exact 80% test")}${link("proof/MixedDate.quarter","Exact 8/11 example")}</div>`;
  const get=id=>area.querySelector("#"+id), l=get("keepLength"), r=get("keepFraction");
  const settings={all:1,four:.8,eight:8/11,two:2/3}, pct=z=>labNumber(100*z,4)+"%";
  const angle=()=>Math.abs(+l.value-Math.PI/2)<1e-12?Math.PI/2:+l.value;
  function draw(){
    const L=angle(), q=+r.value;
    const {full,pure,mixed,anyPure,qubit}=retainedOptima(L,q);
    get("keepL").textContent=(Math.abs(L-Math.PI/4)<1e-12?"π/4":L===Math.PI/2?"π/2":labNumber(L,5))+
      (L===1?" radian":" radians");
    get("keepQ").textContent=pct(q);
    l.setAttribute("aria-valuetext",get("keepL").textContent);
    r.setAttribute("aria-valuetext",pct(q));
    for(const k of area.querySelectorAll("[data-kept]:not([data-kept=reset])")){
      const v=k.dataset.kept==="full"?full:settings[k.dataset.kept];
      k.setAttribute("aria-pressed",Math.abs(q-v)<1e-12);
    }
    get("keepPure").textContent=pct(anyPure);
    get("keepMixed").textContent=pct(qubit);
    orbitChart(area.querySelector("svg"),q,g=>retainedOptima(L,g).anyPure,g=>retainedOptima(L,g).qubit,.8,true);
    get("keepDecision").textContent=anyPure>=.8-1e-12?"Both can reach 80%":
      qubit>=.8-1e-12?"Only the mixed qubit model reaches 80%":"Neither model can reach 80%";
    get("keepCount").textContent="Per 100 attempts on average, you get "+labNumber(100*q,2)+
      " guesses. At the two optima that gives "+labNumber(100*q*anyPure,2)+" correct answers with a pure clock or "+
      labNumber(100*q*qubit,2)+" when mixing is allowed.";
    get("keepBoundary").textContent=L===0?"With no motion the two labels are indistinguishable.":
      L===Math.PI/2?"Both can reach 100% without any failures.":
      "Either can match the sender’s "+pct(.5+.5*Math.sin(L))+" if it keeps at most "+pct(full)+" of attempts.";
    const p=pure>0 ? .5*(1-Math.sqrt(Math.max(0,1-(L/pure)**2))):0;
    get("keepDesign").textContent=L===0?"Use a constant state.": "The pure clock rotates through "+
      labNumber(2*pure,5)+" radians with populations "+pct(p)+" and "+pct(1-p)+
      ". The best qubit rotates through "+labNumber(2*mixed,5)+" radians with equal populations and "+
      pct(L/mixed)+" of the maximum possible coherence.";
  }
  for(const k of area.querySelectorAll("[data-kept]")) k.onclick=()=>{
    const id=k.dataset.kept;
    if(id==="reset"){l.value=Math.PI/4;r.value=.8;}
    else r.value=id==="full"?1/(1+Math.cos(angle())):settings[id];
    draw();
  };
  l.oninput=r.oninput=draw;
  draw();
}

function dateBitLab(area) {
  area.innerHTML=`<p class="kicker">One decision per signal · All trials count</p>
    <h2 id="bitTimeTitle">Was the clock at the start or the end?</h2>
    <p>Each answer is equally likely. A sender can choose the date and give you the corresponding state. Could someone give you equally good evidence by reading only the other half of a stationary pair? Both have the same limit on how far the signal can move.</p>
    <div class="reading-controls">
      <label>Maximum motion <output id="bitL" for="bitLength"></output>
        <input type="range" id="bitLength" min="0" max="${Math.PI/2}" step="any" value="${Math.PI/4}"></label>
      <label>Proposed chance of a correct guess <output id="bitQ" for="bitTarget"></output>
        <input type="range" id="bitTarget" min="50" max="100" step="0.1" value="80"></label>
    </div>
    <div class="reading-actions orbit-presets">
      <button type="button" data-prob="example">80% at π/4</button>
      <button type="button" data-prob="edge">75% at π/4</button>
      <button type="button" data-prob="above">90% at π/4</button>
      <button type="button" data-prob="end">Perfect at π/2</button>
    </div>
    <div class="orbit-key">
      <div>Best sender<strong id="bitFree"></strong></div>
      <div>Best stationary partner<strong id="bitPartner"></strong></div>
    </div>
    <svg class="orbit-chart" viewBox="0 0 384 209" role="img" aria-labelledby="bitChartCaption"></svg>
    <p class="caption" id="bitChartCaption">Correct guesses in percent against maximum motion in radians. The solid and dashed curves give the two limits. The dotted horizontal line marks the proposed probability.</p>
    <div class="reading-result" aria-live="polite"><strong id="bitDecision"></strong>
      <p id="bitWhy"></p></div>
    <details><summary>Build the two optimal clocks</summary>
      <p id="bitBuild"></p>
      <p>Both give the start and end with equal chance. At a positive budget up to π/2, every stationary optimum must use these two dates, even if more dates were allowed. This fixes the dates without specifying all optimal devices.</p>
    </details>
    <p class="caption">Each decision uses a single system. The limits allow mixed signals and any finite dimension. The partner model assumes additive energy, one fixed evolution law and no operation on the signal. An observed percentage from a finite sample has statistical uncertainty.</p>
    <div class="resource-links">${link("review/datebit","How the experiment works")}${link("proof/DateBit.angular_maximum","Stationary optimum")}${link("proof/DateBit.sender_maximum","Sender optimum")}${link("proof/DateBit.Orbit.exact","Why two dates?")}${link("case/path-capacity/17","Compare bits over many runs")}${link("case/path-capacity/31","What if some attempts fail?")}</div>`;
  const get=id=>area.querySelector("#"+id), angle=get("bitLength"), target=get("bitTarget");
  const settings={example:[Math.PI/4,80],edge:[Math.PI/4,75],above:[Math.PI/4,90],end:[Math.PI/2,100]};
  const sender=l=>(1+Math.sin(l))/2, partner=l=>.5+l/Math.PI;
  const pct=x=>labNumber(100*x,4)+"%";
  function draw() {
    const L=Math.abs(+angle.value-Math.PI/2)<1e-12?Math.PI/2:+angle.value;
    const q=+target.value/100, a=sender(L), b=partner(L);
    for(const k of area.querySelectorAll("[data-prob]")){
      const [l0,p0]=settings[k.dataset.prob];
      k.setAttribute("aria-pressed",Math.abs(L-l0)<1e-12&&p0===+target.value);
    }
    get("bitL").textContent=(Math.abs(L-Math.PI/4)<1e-12?"π/4":L===Math.PI/2?"π/2":labNumber(L,5))+
      (L===1?" radian":" radians");
    get("bitQ").textContent=pct(q);
    angle.setAttribute("aria-valuetext",get("bitL").textContent);
    target.setAttribute("aria-valuetext",pct(q));
    get("bitFree").textContent=pct(a);
    get("bitPartner").textContent=pct(b);
    orbitChart(area.querySelector("svg"),L,sender,partner,q);
    const fitsPartner=q<=b+1e-12, fitsSender=q<=a+1e-12;
    get("bitDecision").textContent=fitsPartner?"Both can reach "+pct(q):
      fitsSender?"Only the sender can reach "+pct(q):"Neither can reach "+pct(q);
    get("bitWhy").textContent=fitsPartner?
      (L===0?"Without motion, guessing at random is optimal.":Math.abs(q-b)<1e-12?
      "The proposed rate is exactly the stationary ceiling. Even a perfectly matched result would leave both explanations possible.":
      "A stationary pair can supply enough information. The receiver can always lower the score by guessing at random on some trials."):
      fitsSender?"The proposed rate exceeds the stationary ceiling by "+labNumber(100*(q-b),4)+
      " percentage points. This would rule out this particular preparation if the budget and the rate were known exactly.":
      "Even a sender choosing the date cannot achieve that rate at this budget. Check the motion limit or look for other clues reaching the receiver.";
    const u=(1-Math.sqrt(Math.max(0,1-(2*L/Math.PI)**2)))/2;
    get("bitBuild").textContent=L===0?"Use a constant state in either experiment.":
      "The sender puts half the population in each energy level. Their relative phase changes by "+
      labNumber(2*L,5)+" radians. The partner uses a half turn with energy populations "+pct(u)+" and "+pct(1-u)+".";
  }
  for(const k of area.querySelectorAll("[data-prob]")) k.onclick=()=>{
    [angle.value,target.value]=settings[k.dataset.prob];draw();
  };
  angle.oninput=target.oninput=draw;
  draw();
}

// Both curves use an angular budget with orthogonality at π/2. The
// sender uses a qubit, the stationary comparison allows any finite dimension.
function stationaryLab(area) {
  area.innerHTML=`<p class="kicker">All outcomes count · Pure signals</p>
    <h2 id="pairTitle">Who chooses the time?</h2>
    <p>A sender can choose when to stop a two-level clock. A second team tries to do as well by reading only the partner of a signal in a stationary pair. They may use as many levels as they like. Give both teams the same limit on how far the state can move.</p>
    <div class="reading-controls">
      <label>Maximum angle traveled <output id="pairL" for="pairBudget"></output>
        <input type="range" id="pairBudget" min="0" max="${Math.PI/2}" step="any" value="1.5"></label>
      <label>What can the partner reader detect?
        <select id="pairRule"><option value="free">Energy and relative phase</option>
        <option value="invariant">Only within each energy</option></select></label>
    </div>
    <div class="reading-actions orbit-presets">
      <button type="button" data-pair="half">π/4</button>
      <button type="button" data-pair="one">1 radian</button>
      <button type="button" data-pair="sample">1.5 radians</button>
      <button type="button" data-pair="full">π/2</button>
    </div>
    <div class="orbit-key">
      <div>Sender · Two levels<strong id="pairFree"></strong></div>
      <div>Partner · Any size<strong id="pairLimit"></strong></div>
    </div>
    <svg class="orbit-chart" viewBox="0 0 384 209" role="img" aria-labelledby="pairCaption"></svg>
    <p class="caption" id="pairCaption">Maximum information in bits against angular budget in radians. The dots show the two scores at the selected budget. Both assume a receiver who can compare phases.</p>
    <div class="reading-result" aria-live="polite"><strong id="pairVerdict"></strong><p id="pairHow"></p></div>
    <p class="caption">The score is Holevo information, relevant to communication over many uses. At 1.5 radians a sender with a third level does better still. The graph stops at π/2, the last budget covered by the stationary optimum.</p>
    <div class="resource-links">${link("case/path-capacity/23","Try a single guess")}${link("review/stationary","How the proof works")}${link("proof/RemoteTime.maximum","Optimum in Lean")}${link("proof/RemoteTime.equality","Which signals tie?")}${link("proof/RemoteTime.silent","Reader without a phase reference")}${link("case/path-capacity/11","Give the sender a third level")}${link("case/path-capacity/20","What if failures go missing?")}</div>`;
  const get=id=>area.querySelector("#"+id), angle=get("pairBudget"), rule=get("pairRule");
  const settings={half:Math.PI/4,one:1,sample:1.5,full:Math.PI/2};
  const bits=q=>q>0&&q<1?-q*Math.log2(q)-(1-q)*Math.log2(1-q):0;
  const population=l=>(1-Math.sqrt(Math.max(0,1-(2*l/Math.PI)**2)))/2;
  const sender=l=>bits(Math.sin(l/2)**2);
  const partner=l=>rule.value==="free"?bits(population(l)):0;
  function draw() {
    const L=Math.abs(+angle.value-settings.full)<1e-12?settings.full:+angle.value;
    const a=sender(L), b=partner(L), q=population(L);
    const invisible=rule.value==="invariant";
    for(const k of area.querySelectorAll("[data-pair]"))
      k.setAttribute("aria-pressed",Math.abs(L-settings[k.dataset.pair])<1e-12);
    get("pairL").textContent=labNumber(L,6)+(L===1?" radian":" radians");
    angle.setAttribute("aria-valuetext",get("pairL").textContent);
    get("pairFree").textContent=a.toFixed(6)+" bits";
    get("pairLimit").textContent=b.toFixed(6)+" bits";
    orbitChart(area.querySelector("svg"),L,sender,partner);
    get("pairVerdict").textContent=L===0?"Both signals stand still":
      invisible?"The partner cannot supply any changing pure signal":
      L===settings.full?"Both can now carry a full bit":
      a-b<5e-7?"The difference is below the displayed precision":
      "The sender gains "+labNumber(a-b,6)+" bits";
    get("pairHow").textContent=L===0?"With no spread in energy, the physical state stays the same for every date.":
      invisible?"Each reading must leave the signal stationary. This rules out a changing pure orbit, even if the whole pair is entangled. Joint measurements on both parts obey a different rule.":
      "The best partner uses two energies and gives the start or end with equal chance. The phase turns by π. The two energy populations are "+
      labNumber(q*100,4)+"% and "+labNumber((1-q)*100,4)+"%. "+
      (L===settings.full?"The endpoint signals are orthogonal.":"The sender uses equal populations and a smaller phase turn.");
  }
  angle.oninput=rule.onchange=draw;
  for(const k of area.querySelectorAll("[data-pair]")) k.onclick=()=>{angle.value=settings[k.dataset.pair];draw();};
  draw();
}

const orbitSettings={example:[1,1/8],pair:[1,0],thirds:[2*Math.PI/3,1/3],repeat:[Math.PI,1/3]};

// Center the three dates. Normalize the mean by the fixed, dephased
// marginal. This matrix has unit diagonal, unlike the signal's Gram matrix.
function selectionLab(area) {
  area.innerHTML=`<p class="kicker">Discarded trials · One fixed starting state</p>
    <h2 id="selectedTitle">How many failures could be hidden?</h2>
    <p>Read only the partner of a three-level system. Before the reading, the system has populations 9/32, 7/16 and 9/32 with no coherence between energies. A success has to give the intended signal at the reported date. Among successes the date frequencies must also be right.</p>
    <div class="reading-controls">
      <label>Duration <output id="filterT" for="filterTime"></output>
        <input type="range" id="filterTime" min="0" max="${Math.PI}" step="any" value="1"></label>
      <label>Middle date among successes <output id="filterP" for="filterPrior"></output>
        <input type="range" id="filterPrior" min="0" max="1" step="any" value="0.125"></label>
    </div>
    <div class="reading-actions orbit-presets">
      <button type="button" data-trial="example">Certified example</button>
      <button type="button" data-trial="pair">Endpoints only</button>
      <button type="button" data-trial="thirds">Thirds of a cycle</button>
      <button type="button" data-trial="repeat">One full cycle</button>
    </div>
    <p class="caption" id="filterDist"></p>
    <div class="orbit-key">
      <div>Minimum failures<strong id="filterMiss"></strong></div>
      <div>Maximum successes<strong id="filterBest"></strong></div>
    </div>
    <div class="reading-controls"><label>Fraction you want to keep <output id="filterQ" for="filterKeep"></output>
      <input type="range" id="filterKeep" min="0" max="100" step="1" value="60"></label></div>
    <div class="filter-limit" aria-hidden="true"><span></span><i></i></div>
    <p class="caption">The marker must stay inside the green region or on its boundary. Rates refer to probabilities over repeated independent runs.</p>
    <div class="reading-result" aria-live="polite"><strong id="filterVerdict"></strong><p id="filterReason"></p></div>
    <details><summary>Where the threshold comes from</summary>
      <p id="filterMath"></p>
      <p>We keep the three physical energies fixed at −2, 0 and 2, even at zero duration. At that endpoint every date gives the same pure signal. Preparing that fixed coherent state from this particular mixed marginal still requires selection.</p>
      <p>Lean certifies the example at duration 1. The controls use floating-point approximations. The construction permits phase-sensitive measurements on the partner.</p></details>
    <div class="resource-links">${link("review/stationary","See the measurement")}${link("proof/RemoteTime.Example.exact_rate","Exact threshold in Lean")}${link("proof/RemoteTime.best_rate","General formula")}${link("case/path-capacity/11","See the three signals")}${link("case/path-capacity/17","Keep every reading")}</div>`;
  const get=id=>area.querySelector("#"+id), time=get("filterTime"), prior=get("filterPrior"), keep=get("filterKeep");
  function draw() {
    const T=+time.value,p=+prior.value,q=+keep.value;
    const a=p+(1-p)*Math.cos(T), b=p+(1-p)*Math.cos(2*T);
    const top=Math.max(1-b,1+(b+Math.hypot(b,Math.sqrt(8)*a))/2);
    const rate=Math.min(100,100/top), allowed=q<=rate+1e-10;
    for(const k of area.querySelectorAll("[data-trial]")){
      const [t0,p0]=orbitSettings[k.dataset.trial];
      k.setAttribute("aria-pressed",Math.abs(T-t0)+Math.abs(p-p0)<1e-12);
    }
    get("filterT").textContent=labNumber(T,5)+(T===1?" time unit":" time units");
    get("filterP").textContent=labNumber(100*p,3)+"%";
    get("filterQ").textContent=q+"%";
    for(const [el,id] of [[time,"filterT"],[prior,"filterP"],[keep,"filterQ"]])
      el.setAttribute("aria-valuetext",get(id).textContent);
    get("filterDist").textContent="Among successes, "+labNumber(50*(1-p),3)+"% report the start, "+
      labNumber(100*p,3)+"% the midpoint and "+labNumber(50*(1-p),3)+"% the end.";
    get("filterMiss").textContent=labNumber(100-rate,6)+"%";
    get("filterBest").textContent=labNumber(rate,6)+"%";
    area.querySelector(".filter-limit span").style.width=rate+"%";
    area.querySelector(".filter-limit i").style.left=q+"%";
    get("filterVerdict").textContent=q===0?"Nothing left to compare":
      allowed?"Keeping "+q+"% is possible":"Keeping "+q+"% is impossible";
    get("filterReason").textContent=q===0?"Zero success is always allowed. It produces no signal.":
      rate>100-1e-10?"The three phases cancel on average. The stationary pair can supply this distribution even if every trial counts.":
      allowed?"A phase measurement with a failure flag works. Looking only at the retained trials could hide the difference between this stationary source and a sender who chose the dates.":
      "The requested successes would leave an impossible state for the failures. Try reducing the fraction kept, or choose thirds of a cycle.";
    get("filterMath").textContent="Scale the desired average by the inverse square root of the initial marginal on both sides. After centering the phases, its diagonal entries are one, the neighboring entries are "+
      labNumber(a,8)+" and the two outer entries are "+labNumber(b,8)+". Its largest eigenvalue is "+
      labNumber(top,8)+". Taking the reciprocal gives the largest possible success probability.";
  }
  for(const k of area.querySelectorAll("[data-trial]")) k.onclick=()=>{
    [time.value,prior.value]=orbitSettings[k.dataset.trial];draw();
  };
  time.oninput=prior.oninput=keep.oninput=draw;
  draw();
}

function orbitLab(area) {
  area.innerHTML=`<p class="kicker">One Hamiltonian · Three energy levels</p>
    <h2 id="dialTitle">How much does the date tell you?</h2>
    <p>Start with the same state every time. Send it at the start, halfway through or at the end. The receiver gets only the state. Change how long the clock runs or how often each date is used.</p>
    <div class="reading-controls">
      <label>Duration <output id="dialT"></output>
        <input type="range" id="dialTime" min="0" max="${Math.PI}" step="any" value="1"></label>
      <label>Chance of the middle date <output id="dialP"></output>
        <input type="range" id="dialPrior" min="0" max="1" step="any" value="0.125"></label>
    </div>
    <div class="reading-actions">
      <button type="button" data-dial="example">Certified example</button>
      <button type="button" data-dial="pair">Endpoints only</button>
      <button type="button" data-dial="thirds">Thirds of a cycle</button>
      <button type="button" data-dial="repeat">One full cycle</button>
    </div>
    <div class="dial-clocks" id="dialClocks"></div>
    <p class="caption">The hands show the two moving phases relative to the middle energy. The percentages give the probabilities of sending each date. Fixed energies of −2, 0 and 2 give an angular cost of <strong id="dialLength"></strong>.</p>
    <div id="dialBars"></div>
    <div class="reading-result"><strong id="dialVerdict" aria-live="polite"></strong>
      <p id="dialDetail"></p></div>
    <details><summary>Check the calculation</summary>
      <p>One step has overlap <span id="dialNear"></span> and the two endpoints have overlap <span id="dialFar"></span>. A negative overlap also has a phase. The entropy depends on all three overlaps together.</p>
      <p>The average state has eigenvalues <span id="dialSpectrum"></span>. Its entropy is the information shown for this clock. The second bar is the best two-level path at the same angular budget.</p></details>
    <p class="caption">The bars use a common scale from 0 to log₂ 3 bits. This is Holevo information for coding and collective decoding. Lean checks the default example. The sliders use floating-point arithmetic.</p>
    <div class="resource-links">${link("case/path-capacity/20","Could a stationary pair fake it?")}${link("case/path-capacity/17","All outcomes count")}${link("review/orbit","Energy and time")}${link("proof/PathClock.Dial.separation","The comparison in Lean")}${link("proof/PathClock.Clock.length_iff","Exact path length")}${link("case/path-capacity/2","Change the path freely")}</div>`;
  const get=id=>area.querySelector("#"+id), time=get("dialTime"), prior=get("dialPrior");
  const settings=orbitSettings;
  const entropy=xs=>xs.reduce((s,x)=>x>0?s-x*Math.log2(x):s,0);
  function show() {
    const T=+time.value,p=+prior.value,a=(1-p)/2,L=1.5*T;
    const preset=Object.keys(settings).find(k=>Math.abs(T-settings[k][0])+Math.abs(p-settings[k][1])<1e-12);
    for(const b of area.querySelectorAll("[data-dial]")) b.setAttribute("aria-pressed",b.dataset.dial===preset);
    get("dialT").textContent=labNumber(T,5)+(T===1?" time unit":" time units");
    get("dialP").textContent=labNumber(p*100,3)+"%";
    time.setAttribute("aria-valuetext",get("dialT").textContent);
    prior.setAttribute("aria-valuetext",get("dialP").textContent);
    get("dialLength").textContent=labNumber(L,6)+" radians";
    get("dialClocks").innerHTML=[a,p,a].map((w,i)=>{
      const x=33*Math.sin(i*T),y=-33*Math.cos(i*T);
      return `<div><svg viewBox="-48 -48 96 96" role="img" aria-label="Phases at time ${labNumber(i*T/2,4)}">
        <circle r="41" fill="none" stroke="#9eb4a9" stroke-width="1.5"/>
        <path d="M0 -41v6 M41 0h-6 M0 41v-6 M-41 0h6" fill="none" stroke="currentColor" stroke-width="1.5"/>
        <path d="M0 -38v38" stroke="currentColor" stroke-dasharray="2 3"/>
        <g stroke-linecap="round"><path d="M0 0L${x} ${y}" stroke="var(--sea)" stroke-width="4"/>
        <path d="M0 0L${-x*.72} ${y*.72}" stroke="var(--rust)" stroke-width="3.4"/></g>
        <circle r="3" fill="var(--deep)"/></svg>
        <strong>${["Start","Halfway","End"][i]}</strong><span>${labNumber(100*w,2)}%</span></div>`;
    }).join("");
    const u=(7+9*Math.cos(T))/16, v=(7+9*Math.cos(2*T))/16;
    const odd=a*(1-v),s=1-odd,det=a*p*(1+v-2*u*u);
    const d=Math.sqrt(Math.max(0,s*s-4*det));
    const eigs=[odd,(s-d)/2,(s+d)/2].map(x=>Math.max(0,x));
    const r=(1-Math.cos(Math.min(L,Math.PI/2)))/2;
    const H=entropy(eigs),cap=entropy([r,1-r]),gap=H-cap;
    get("dialNear").textContent=labNumber(u,8);
    get("dialFar").textContent=labNumber(v,8);
    get("dialSpectrum").textContent=eigs.map(x=>labNumber(x,9)).join(", ");
    get("dialBars").innerHTML=[["Clock",H,"dialInfo"],["Qubit",cap,"dialCap"]].map(([title,info,id])=>
      `<div class="reading-bar"><span>${title}</span><div aria-hidden="true"><b style="left:0;width:${100*info/Math.log2(3)}%"></b></div><span id="${id}">${info.toFixed(7)} bits</span></div>`).join("");
    get("dialVerdict").textContent=preset==="example"?"A narrow win over one bit":
      Math.abs(T-Math.PI)<1e-12?"The clock comes back to its start":
      Math.abs(gap)<1e-9?"The two scores match to this precision":
      gap>0?"This clock beats the qubit limit":"The best qubit path does better";
    get("dialDetail").textContent=preset==="example"?
      "Lean certifies between 1.0002996 and 1.0002999 bits. The clock beats even the absolute one-bit ceiling of a qubit.":
      Math.abs(T-Math.PI)<1e-12?"The two outer dates prepare the same state. Only two different signals remain.":
      preset==="thirds"?"Equally spaced phases and equal weights cancel all off-diagonal entries of the average state in the energy basis.":
      "The difference from the qubit limit is "+(gap>1e-9?"+":"")+labNumber(gap,7)+" bits. Changing the date probabilities does not change the orbit.";
  }
  time.oninput=prior.oninput=show;
  for(const b of area.querySelectorAll("[data-dial]")) b.onclick=()=>{
    [time.value,prior.value]=settings[b.dataset.dial];show();
  };
  show();
}

function qubitLab(area, noisy) {
  area.innerHTML=`<p class="kicker">Two physical levels · Any number of messages</p>
    <h2 id="qTitle">Can a middle reading help?</h2>
    <p>Pick the two states that carry the most information for this budget. Give a third state, halfway along the path, some of their probability. The path stays the same length. What changes is which readings you send.</p>
    <div class="reading-controls">
      <label>Angular budget <output id="qLength"></output>
        <input id="qAngle" type="range" min="0" max="120" step="0.5" value="60"></label>
      <label>Minimum source entropy <output id="qNoise"></output>
        <input id="qBits" type="range" min="0" max="1" step="0.01" value="${noisy ? 0.4 : 0}" aria-describedby="qExplain"></label>
      <label>Probability of the middle <output id="qSplit"></output>
        <input id="qMiddle" type="range" min="0" max="100" step="1" value="33"></label>
    </div>
    <div class="reading-actions">
      <button type="button" data-qubit="90,0,0">One clean bit</button>
      <button type="button" data-qubit="60,0,33">Add a middle reading</button>
      <button type="button" data-qubit="90,0.4,25">Noisy source</button>
    </div>
    <div class="qubit-display">
      <svg id="qDisk" viewBox="-114 -114 228 228" role="img" aria-labelledby="qDiagram">
        <title id="qDiagram">Qubit states in a slice of the Bloch ball</title>
        <circle r="100" fill="#fffdf7" stroke="#7f998c" stroke-width="1.4" />
        <path d="M-100 0H100M0 -100V100" stroke="#cad7ce"/>
        <path id="qArc" fill="none" stroke="var(--sea)" stroke-width="2.5" stroke-dasharray="4 3"/>
        <g id="qDots"></g>
      </svg>
      <div>
        <div class="reading-bar"><span>Best pair</span><div aria-hidden="true"><b id="qBarBest"></b></div><span id="qBest"></span></div>
        <div class="reading-bar longest"><span>This mix</span><div aria-hidden="true"><b id="qBarTrial"></b></div><span id="qTrial"></span></div>
        <p class="caption">The circle is a slice of the Bloch ball. Pure states lie on the rim. Teal dots mark the best pair. The rust dot is the middle reading. Filled dot area scales with probability. Empty dots have zero weight. Both bars run from zero to one bit.</p>
      </div>
    </div>
    <div class="reading-result" aria-live="polite"><strong id="qVerdict"></strong><p id="qReason"></p></div>
    <p id="qExplain" class="caption">The noise setting is a lower bound on the average entropy of the prepared states, in bits. Fully mixed states have one bit of entropy. The score is Holevo information, an upper bound on what one measurement can recover. The budget counts Bures angles in state space.</p>
    <div class="resource-links">${link("review/qubit","See the derivation")}${link("case/path-capacity/10","Which states must appear?")}${link("proof/PathMoments.Source.optimal_iff","Equality in Lean")}${link("proof/PathMoments.attain","Noise theorem")}${link("case/path-capacity/2","Give it a third level")}</div>`;
  const get=id=>area.querySelector("#"+id);
  const angle=get("qAngle"),noise=get("qBits"),middle=get("qMiddle");
  // Entropy in bits from a Bloch radius. Invert on the smaller eigenvalue.
  function h(p) {
    if (p <= 0 || p >= 1) return 0;
    return -p*Math.log2(p) - (1-p)*Math.log2(1-p);
  }
  const bitString=x=>labNumber(x,5)+(Math.abs(x-1)<1e-7?" bit":" bits");
  const cap=x=>Math.min(1,Math.max(0,x));
  function update() {
    const degrees=+angle.value, L=degrees*Math.PI/180, s=+noise.value, t=+middle.value/100;
    let lo=0,hi=0.5;
    for (let i=0;i<55;i++) {
      const p=(lo+hi)/2;
      if (h(p)<s) lo=p; else hi=p;
    }
    const p=s===0 ? 0 : (lo+hi)/2, w=2*Math.sqrt(p*(1-p));
    const r=Math.max(w,degrees>=90 ? 0 : Math.cos(L));
    const used=Math.acos(r), x=Math.sqrt(cap(1-r*r)), z=Math.sqrt(cap(r*r-w*w));
    // Orthogonal pure endpoints also admit a pure midpoint on the north axis.
    const m=r===0 ? 1 : cap(z/r);
    const best=cap(h((1-z)/2)-s);
    const trial=Math.min(best,cap(h((1-(1-t)*z-t*m)/2)-(1-t)*s-t*h((1-m)/2)));
    get("qLength").textContent=labNumber(degrees)+"° · "+labNumber(L)+" radians";
    get("qNoise").textContent=bitString(s);
    get("qSplit").textContent=middle.value+"%";
    for (const [input,text] of [[angle,"qLength"],[noise,"qNoise"],[middle,"qSplit"]]) {
      input.setAttribute("aria-valuetext",get(text).textContent);
    }
    get("qBarBest").style.width=100*best+"%";
    get("qBarTrial").style.width=100*trial+"%";
    get("qBest").textContent=bitString(best);
    get("qTrial").textContent=bitString(trial);
    get("qArc").setAttribute("d",Array.from({length:81},(_,i)=>{
      const a=used*(i/40-1);
      return (i===0?"M":"L")+(100*Math.sin(a)).toFixed(3)+" "+(-100*m*Math.cos(a)).toFixed(3);
    }).join(""));
    get("qDots").innerHTML=[[-x,z,(1-t)/2,"sea"],[x,z,(1-t)/2,"sea"],[0,m,t,"rust"]]
      .map(([a,b,prob,color])=>`<circle cx="${100*a}" cy="${-100*b}" r="${prob?12*Math.sqrt(prob):3}" fill="${prob?`var(--${color})`:"#fffdf7"}" stroke="${prob?"white":`var(--${color})`}" stroke-width="1.5"/>`).join("");
    get("qDiagram").textContent="Qubit states. Each endpoint has probability "+labNumber(50*(1-t))+"%. The middle has "+middle.value+"%. The pair uses "+labNumber(used*180/Math.PI)+" degrees.";
    get("qVerdict").textContent=s===1 ? "Every preparation is fully mixed" : degrees===0 ?
      "All three positions give the same state" : t===0 ? "The pair reaches the ceiling" :
      t===1 ? "Sending one state carries no information" :
      best-trial<0.000005 ? "The loss is below the displayed precision" :
      "Adding the middle costs "+bitString(best-trial);
    get("qReason").textContent=s===1 || degrees===0 ? "There is no way to tell the messages apart." :
      "The best pair uses "+labNumber(used*180/Math.PI,3)+"°. "+
      (used<L-1e-9 ? "Its average state is already completely mixed. More length cannot improve the score." :
      "No continuous qubit path can beat it at the same budget and noise level.");
  }
  for (const input of [angle,noise,middle]) input.oninput=update;
  area.querySelectorAll("[data-qubit]").forEach(b=>b.onclick=()=>{
    [angle.value,noise.value,middle.value]=b.dataset.qubit.split(",");
    update();
  });
  update();
}

function detectorLab(area) {
  area.innerHTML=`<p class="kicker">Program memory · Small-error limit</p>
    <h2 id="programHeading">How much does another outcome cost?</h2>
    <p>A sharp test splits the system into groups of orthogonal states. Each group lights one lamp. The detector must handle every choice of groups, with the program as its only instruction.</p>
    <div class="reading-controls">
      <label>System levels <output id="programD"></output>
        <input type="range" id="programSize" min="2" max="16" value="6"></label>
      <label>Named outcomes <output id="programM"></output>
        <input type="range" id="programLabels" min="1" max="12" value="3"></label>
    </div>
    <div class="reading-actions">
      <button type="button" data-program="6,2">Two lamps</button>
      <button type="button" data-program="6,3">Three lamps</button>
      <button type="button" data-program="6,6">One per level</button>
      <button type="button" data-program="6,9">Spare labels</button>
    </div>
    <p class="caption">Most expensive group sizes · Each square represents one dimension</p>
    <div id="programGroups" class="program-groups"></div>
    <div class="reading-result"><strong id="programRate" aria-live="polite"></strong>
      <p id="programCalc"></p><p id="programEffect"></p></div>
    <p class="caption">One device covers all sharp tests with these labels and all their finite mixtures. The exponent gives the leading growth. The theorem leaves the additive constant in the qubit count undetermined.</p>
    <div class="resource-links">${link("proof/ProgMenu.menu_scaling","Minimum dimension")}${link("proof/ProgMenu.memory_law","Qubit cost")}${link("case/programmable-measurements/6","What mixtures miss")}${link("review/programming","Derivation")}</div>`;
  const get=id=>area.querySelector("#"+id),size=get("programSize"),labels=get("programLabels");
  function update() {
    const d=+size.value, m=+labels.value;
    const ranks=Array.from({length:m},(_,j)=>Math.floor(d/m)+(j<d%m?1:0));
    const squares=ranks.reduce((s,k)=>s+k*k,0), exp=(d*d-squares)/2;
    get("programD").textContent=d;get("programM").textContent=m;
    get("programGroups").innerHTML=ranks.map((k,j)=>
      `<span role="group" aria-label="Group ${j+1}"><span aria-hidden="true">${"<i></i>".repeat(k)}</span>${k}</span>`).join("");
    get("programRate").textContent=exp ? "Growth exponent "+exp : "One program level is enough";
    get("programCalc").textContent=exp ?
      "Square the number of levels, subtract the sum of squared group sizes and halve. ("+d+"² − "+squares+") / 2 = "+exp+"." :
      "With one possible report the detector always lights the same lamp.";
    get("programEffect").textContent=!exp ? "" :
      (m>=d ? "All groups have size one or zero. Extra labels no longer raise the exponent. " : "")+
      "At an error of 2⁻ⁿ the leading term is "+exp+" × n qubits.";
    area.querySelectorAll("[data-program]").forEach(b=>b.setAttribute("aria-pressed",b.dataset.program===d+","+m));
  }
  size.oninput=labels.oninput=update;
  area.querySelectorAll("[data-program]").forEach(b=>b.onclick=()=>{
    [size.value,labels.value]=b.dataset.program.split(",");update();
  });
  update();
}

function trineLab(area) {
  area.innerHTML=`<p class="kicker">Three lamps · One qubit</p>
    <h2 id="trineHeading">The outcome that should never happen</h2>
    <p>Send signal A. The ideal detector can light B or C, never A. Try B or C and the same rule applies. Compare that device with the best mixture of sharp tests. It picks a pair of lamps at random and tests which one to light.</p>
    <div class="reading-controls">
      <label>Input vector angle <output id="trineDegrees"></output>
        <input type="range" min="0" max="180" id="trineInput" value="0"></label>
      <div>Total variation error <output id="trineError"></output></div>
    </div>
    <div class="reading-actions">
      <button type="button" data-trine="0">Signal A</button>
      <button type="button" data-trine="120">Signal B</button>
      <button type="button" data-trine="60">Signal C</button>
      <button type="button" data-trine="15">Between signals</button>
    </div>
    <p class="caption">Outcome probability · Filled bar for the ideal detector, dot for the mixture</p>
    <div id="trinePlot"></div>
    <div class="reading-result"><strong id="trineResult" aria-live="polite"></strong>
      <p>Even an arbitrarily long list of sharp tests cannot beat 4.466 percentage points of worst-case error, rounded. The three-test mixture attains the exact bound.</p></div>
    <p class="caption">The slider sends real unit vectors (cos θ, sin θ). Negating a vector leaves all probabilities unchanged. The proof covers complex and mixed input states as well. A general three-outcome detector can perform the ideal measurement exactly.</p>
    <div class="resource-links">${link("proof/ProgMenu.Trine.closest","Exact distance")}${link("proof/ProgMenu.Trine.best_mem","Three tests")}${link("review/programming","Proof in words")}</div>`;
  const get=id=>area.querySelector("#"+id), input=get("trineInput");
  function update() {
    const degrees=+input.value, ideal=[], approx=[],names=["A","B","C"];
    get("trineDegrees").textContent=degrees+"°";
    input.setAttribute("aria-valuetext",degrees+" degrees");
    get("trinePlot").innerHTML=[0,120,60].map((a,i)=>{
      const x=Math.cos((degrees-a)*Math.PI/180)**2;
      const p=2*(1-x)/3,q=1/3+Math.sqrt(3)*(1-2*x)/6;
      ideal.push(p);approx.push(q);
      return `<div class="reading-bar${p<1e-12?" longest":""}"><span>Lamp ${names[i]}</span><div aria-hidden="true"><b style="left:0;width:${100*p}%"></b><i style="left:${100*q}%"></i></div><span>${labNumber(100*p)}% vs ${labNumber(100*q)}%</span></div>`;
    }).join("");
    const err=0.5*ideal.reduce((s,p,i)=>s+Math.abs(p-approx[i]),0),missing=ideal.findIndex(p=>p<1e-12);
    get("trineError").textContent=labNumber(100*err)+"%";
    get("trineResult").textContent=missing<0 ? "This input allows all three outcomes" :
      "The mixture lights "+names[missing]+" on "+labNumber(100*approx[missing])+"% of these trials";
    area.querySelectorAll("[data-trine]").forEach(b=>b.setAttribute("aria-pressed",+b.dataset.trine===degrees%180));
  }
  input.oninput=update;
  area.querySelectorAll("[data-trine]").forEach(b=>b.onclick=()=>{input.value=b.dataset.trine;update()});
  update();
}

function sizeLab(area) {
  area.innerHTML=`<p class="kicker">A universe with three field energies · Exact example</p>
    <h2 id="sizeHeading">Does one time work for all three?</h2>
    <p>If the energies are 0, 1 and 2, two copies at energy 1 should keep pace with one at 0 and one at 2. This detector compares those alternatives. A single clock running at any rate predicts a flat line. Move along the curve to see what the size equation predicts.</p>
    <div class="reading-controls">
      <label>Size s <output id="sizeValue"></output>
        <input type="range" id="sizeStep" min="0" max="720" value="0" aria-describedby="sizeLaw"></label>
      <label>Population at energy 1 <output id="sizeMiddle"></output>
        <input type="range" id="sizeWeight" min="0" max="100" value="50"></label>
    </div>
    <div class="reading-actions">
      <button type="button" data-size-step="0">Start</button>
      <button type="button" data-size-step="90">Midpoint</button>
      <button type="button" data-size-step="180">Trough</button>
      <button type="button" data-size-step="360">Next peak</button>
      <button type="button" id="sizeReset">Balance the levels</button>
    </div>
    <div class="wave-heading"><span>Yes probability</span><strong id="sizeProb"></strong></div>
    <div class="size-wave" aria-hidden="true">
      <div><span>50%</span><span>25%</span><span>0%</span></div>
      <svg viewBox="0 0 600 140" preserveAspectRatio="none">
        <path class="size-grid" d="M0 0H600 M0 70H600 M0 140H600 M150 0V140 M300 0V140 M450 0V140"></path>
        <path class="size-base" id="sizeBase"></path>
        <path class="size-curve" id="sizeCurve"></path>
        <path class="size-cursor" id="sizeCursor"></path>
      </svg>
      <b id="sizeMark"></b>
    </div>
    <div class="wave-axis" aria-hidden="true"><span>s = 1</span><span id="sizeHalf"></span><span id="sizeEnd"></span></div>
    <p class="caption" id="sizePred"></p>
    <div class="reading-result" aria-live="polite"><strong id="sizeVerdict"></strong><p id="sizeReason"></p></div>
    <p class="caption" id="sizeLaw">Here q = 0 and k = 1. The equation has constant coefficients. The three phases advance at rates 1, √2 and √3 per unit of size. Each copy has the same state. Only the two-copy comparison sees the mismatch. These are calculated probabilities.</p>
    <div class="resource-links">${link("review/size","Why the test works")}${link("case/time-gauge/30","Try two sources of noise")}${link("proof/SizeTest.two_copies","Equivalence in Lean")}</div>`;
  const get=id=>area.querySelector("#"+id),position=get("sizeStep"),middle=get("sizeWeight");
  const rate=2*Math.SQRT2-1-Math.sqrt(3);
  const size=angle=>labNumber(1+angle*Math.PI/(180*rate),2);
  const pct=p=>labNumber(100*p,2)+"%";
  get("sizeHalf").textContent=size(360);
  get("sizeEnd").textContent=size(720);
  function update() {
    const a=+position.value,p=+middle.value/100,x=(1-p)/2;
    const mean=x*x+p*p/2,amp=Math.SQRT2*x*p,signal=d=>mean+amp*Math.cos(d*Math.PI/180);
    const y=p=>140-280*p,at=signal(a);
    get("sizeValue").textContent=size(a);
    get("sizeMiddle").textContent=pct(p);
    position.setAttribute("aria-valuetext","Size "+size(a));
    middle.setAttribute("aria-valuetext",pct(p));
    get("sizeProb").textContent=pct(at);
    get("sizeBase").setAttribute("d",`M0 ${y(mean)}H600`);
    get("sizeCurve").setAttribute("d",Array.from({length:241},(_,i)=>
      (i?"L":"M")+i*2.5+" "+y(signal(3*i)).toFixed(4)).join(" "));
    get("sizeCursor").setAttribute("d",`M${a*5/6} 0V140`);
    get("sizeMark").style.left=a/7.2+"%";
    get("sizeMark").style.top=y(at)/1.4+"%";
    get("sizePred").textContent=`Solid curve · two copies. Dashed line · best constant prediction, ${pct(mean)}. One copy always reports the levels in proportions ${pct(x)}, ${pct(p)}, ${pct(x)}.`;
    get("sizeVerdict").textContent=amp>0 ? `The same test ranges from ${pct(mean-amp)} to ${pct(mean+amp)}` : "The signal disappears";
    get("sizeReason").textContent=amp>0 ?
      `The curve repeats every ${labNumber(2*Math.PI/rate,2)} size units. Any prediction that settles down misses by at least ${labNumber(100*amp,2)} percentage points at some arbitrarily large sizes.` :
      "One of the alternatives is absent. The remaining levels admit a common time. The three-level obstruction requires all three.";
    area.querySelectorAll("[data-size-step]").forEach(b=>b.setAttribute("aria-pressed",+b.dataset.sizeStep===a));
  }
  position.oninput=middle.oninput=update;
  area.querySelectorAll("[data-size-step]").forEach(b=>b.onclick=()=>{position.value=b.dataset.sizeStep;update()});
  get("sizeReset").onclick=()=>{middle.value="50";update()};
  update();
}

function coinLab(area) {
  area.innerHTML=`<p class="kicker">Two copies · One coin or two?</p>
    <h2 id="coinHeading">Give both copies the same noise</h2>
    <p>The three levels have probabilities 25%, 50% and 25%. A proposed clock sometimes reverses the sign of the lowest amplitude. Share one flip across both copies, or flip independently for each. Either way, every one-copy statistic agrees between the models.</p>
    <div class="reading-controls">
      <label>Chance of a sign flip <output id="coinWeight"></output>
        <input type="range" min="0" max="100" value="50" id="coinBias"></label>
      <div>Chance the copies differ <output id="coinSplit"></output></div>
    </div>
    <div class="reading-actions">
      <button type="button" data-flip="0">No flip</button>
      <button type="button" data-flip="50">Fair coin</button>
      <button type="button" data-flip="100">Always flip</button>
    </div>
    <p><strong>One yes/no test</strong> combines the comparison at total energy 2 with a check for symmetry at energy 1. The shaded band shows the range of the actual field. Each dot is a prediction.</p>
    <div id="coinPlot"></div>
    <div class="reading-result" aria-live="polite"><strong id="coinVerdict"></strong><p id="coinReason"></p></div>
    <p class="caption">This control shows one test and one family of preparations. The proof uses sixteen tests and allows every independent pair of identical noisy states with converging predictions. Its 30.18-point lower bound concerns the worst test, so a particular test can have a smaller error.</p>
    <div class="resource-links">${link("case/time-gauge/26","Change the size")}${link("review/size","Derive the bounds")}${link("proof/SizeTest.separation","All three results in Lean")}</div>`;
  const get=id=>area.querySelector("#"+id),bias=get("coinBias"),pct=x=>labNumber(x*100,2)+"%";
  function update() {
    const p=+bias.value/100,split=2*p*(1-p),c=7/16,r=Math.SQRT2/8;
    // A shared flip preserves both exchange coherences. Different signs lose
    // 1/16 of symmetric weight at energy 2 and 1/4 at energy 1.
    const shared=c+(1-2*p)*r,independent=shared-5*split/16;
    get("coinWeight").textContent=pct(p);
    bias.setAttribute("aria-valuetext",pct(p));
    get("coinSplit").textContent="0% shared · "+pct(split)+" independent";
    get("coinPlot").innerHTML=[["One coin",shared],["Two coins",independent]].map(([label,v],i)=>
      `<div class="reading-bar${i?" longest":""}"><span>${label}</span><div aria-hidden="true"><b style="left:${(c-r)*100}%;width:${200*r}%"></b><i style="left:${100*v}%"></i></div><span>${pct(v)} yes</span></div>`).join("");
    get("coinVerdict").textContent=split===0 ? "The two preparations coincide" :
      `The joint predictions differ by ${labNumber(100*5*split/16,3)} points`;
    get("coinReason").textContent=`The field ranges from ${pct(c-r)} to ${pct(c+r)}. The largest error on this test is ${labNumber(100*(r+Math.abs(c-shared)),2)} points with one coin and ${labNumber(100*(r+Math.abs(c-independent)),2)} with two.`;
    area.querySelectorAll("[data-flip]").forEach(b=>b.setAttribute("aria-pressed",+b.dataset.flip===+bias.value));
  }
  bias.oninput=update;
  area.querySelectorAll("[data-flip]").forEach(b=>b.onclick=()=>{bias.value=b.dataset.flip;update()});
  update();
}

function similarityLab(area) {
  area.innerHTML=`<p class="kicker">Three pure signals · Equal probabilities</p>
    <h2 id="similarityHeading">How much can the three signals encode?</h2>
    <p>The starting signals lie in a plane. Each pair has inner product −½. Change that common inner product for all three pairs. A larger magnitude makes a pair harder to distinguish. A third dimension can still make the whole set more informative.</p>
    <div class="reading-controls">
      <label>Signed inner product <output id="signalOverlap"></output>
        <input type="range" id="signalInner" min="-0.5" max="1" step="0.005" value="0.625"></label>
      <div>Capacity <output id="signalCapacity"></output></div>
    </div>
    <div class="reading-actions">
      <button type="button" data-inner="-0.5">Start in a plane</button>
      <button type="button" data-inner="0">Orthogonal</button>
      <button type="button" data-inner="0.5">Flip the sign</button>
      <button type="button" data-inner="0.625">Closer pairs</button>
      <button type="button" data-inner="1">Identical</button>
    </div>
    <p>Each bar is one eigenvalue of the average state. More evenly spread weights give higher entropy. Dots mark the starting weights.</p>
    <div id="signalPlot"></div>
    <div class="reading-result" aria-live="polite"><strong id="signalVerdict"></strong><p id="signalReason"></p></div>
    <p class="caption">The matrix of inner products is unchanged by any permutation of the three labels. Averaging label probabilities cannot lower the entropy, so equal probabilities give capacity here. These bits describe coding over many uses with joint decoding.</p>
    <div class="resource-links">${link("review/signals","The 1999 question")}${link("proof/SignalInfo.jozsa_schlienz_capacity_increase","Exact example in Lean")}${link("review/mixed","What if the signals are noisy?")}</div>`;
  const get=id=>area.querySelector("#"+id),inner=get("signalInner");
  function update() {
    const x=+inner.value,y=(1-x)/3,weights=[(1+2*x)/3,y,y];
    const bits=weights.reduce((s,p)=>s-(p?p*Math.log2(p):0),0);
    get("signalOverlap").textContent=labNumber(x);
    get("signalCapacity").textContent=labNumber(bits,5)+(bits===1?" bit":" bits");
    get("signalPlot").innerHTML=weights.map((p,j)=>
      `<div class="reading-bar${j?"":" longest"}"><span>Weight ${j+1}</span><div aria-hidden="true"><b style="left:0;width:${100*p}%"></b><i style="left:${j?50:0}%"></i></div><span>${labNumber(p,5)}</span></div>`).join("");
    const relation=Math.abs(x)>0.5?"Closer pairs":Math.abs(x)<0.5?"Less similar pairs":"Same pairwise similarity";
    get("signalVerdict").textContent=relation+(Math.abs(bits-1)<1e-10?" · same capacity":
      " · "+labNumber(Math.abs(bits-1),5)+" bits "+(bits>1?"gained":"lost"));
    const rank=weights.filter(p=>p>0).length;
    get("signalReason").textContent=`The span has dimension ${rank}. The squared overlap of every pair is ${labNumber(100*x*x,3)}%, compared with 25% at the start. `+
      (x===1?"No information survives when all three signals coincide.":
       x===-0.5?"Try “Closer pairs” to open the third dimension.":
       x===0?"All three signals can be distinguished perfectly.":
       x===0.5?"The sign of the three-way product changes even though each pair is as distinguishable as before.":
       "Pairwise similarity alone cannot rank the information in a whole ensemble.");
    area.querySelectorAll("[data-inner]").forEach(b=>b.setAttribute("aria-pressed",+b.dataset.inner===x));
  }
  inner.oninput=update;
  area.querySelectorAll("[data-inner]").forEach(b=>b.onclick=()=>{inner.value=b.dataset.inner;update()});
  update();
}
