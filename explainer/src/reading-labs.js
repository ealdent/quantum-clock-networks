// Small, deterministic calculations attached to the study that justifies them.
// The controls change ideal predictions and error bounds, not empirical data.
const readingLabs = {
  "case/time-gauge/1": spacingLab,
  "case/clock-record-time/1": archiveLab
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
    <div class="resource-links">${link("review/readers","Why six entries suffice")}${link("proof/ReaderArchive.tested_frontier","Upper bound")}${link("proof/ReaderArchive.perfect_reading","Quantum readout")}</div>`;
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
