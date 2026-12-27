// Small, deterministic calculations attached to the study that justifies them.
// The controls change ideal predictions and error bounds, not empirical data.
const readingLabs = {
  "case/time-gauge/1": spacingLab,
  "case/clock-record-time/1": archiveLab,
  "case/clock-record-time/2": sectorLab,
  "case/clock-record-time/3": binaryLab,
  "case/path-capacity/2": signalsLab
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
    <div class="reading-actions">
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
    <p class="caption" id="codeScope">Bars show Holevo information on a 0 to 1 nat scale. One nat is about 1.44 bits. The slider uses ordinary floating-point arithmetic. Only the highlighted example has a separate proof of this tiny gap.</p>
    <div class="resource-links">${link("review/paths","Derivation and limits")}${link("check/path-capacity/certificate","Exact arithmetic")}${link("case/path-capacity/3","Search more codes")}${link("proof/PathFlow.from_integral","Finite support")}</div>`;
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
    get("codeGap").textContent=certified ? "> 0.0000000000001" : (delta>=0?"+":"")+delta.toPrecision(5);
    get("codePlot").innerHTML=[["Two",binary],["Three",ternary]].map(([name,H])=>
      `<div class="reading-bar"><span>${name}</span><div aria-hidden="true"><b style="left:0;width:${100*H}%"></b><i style="left:${100*H}%"></i></div><span>${H.toFixed(7)} nats</span></div>`).join("");
    get("codeVerdict").textContent=certified ? "The triple wins even though the bars look equal" :
      near ? "Too close to call from this calculation" :
      delta>0 ? "The triple carries more information" : "The pair beats this particular triple";
    get("codeMeaning").textContent=certified ?
      "The rational certificate keeps lower and upper bounds throughout. A strict win rules out every two-signal code here. The first length where a pair loses could be smaller." :
      "The two-signal benchmark is optimal among pairs. This one triple need not be the best triple. Comparing the two does not locate a global transition.";
  }
  range.oninput=()=>update();
  area.querySelectorAll("[data-code]").forEach(b=>b.onclick=()=>{
    const exact=b.dataset.code==="exact";
    range.value=exact ? exactLength : b.dataset.code;update(exact);
  });
  update();
}
