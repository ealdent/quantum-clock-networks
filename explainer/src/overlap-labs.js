// All rows in these experiments coexist as alternatives. Only the reader
// chooses a hypothesis. No update rule or sequence of visits is simulated.
function overlapRing() {
  const cells = [0,1,2,3,4,5];
  const words = Array.from({length:64}, (_, n) => n.toString(2).padStart(6,"0"));
  const back = i => (i+5)%6, ahead = i => (i+1)%6;
  const bad = (a,i) => (a[i] === a[back(i)]) === (i === 0);
  const count = a => cells.filter(i => a[i] === "1").length;
  return {cells,words,back,ahead,bad,count};
}

// The two-bank and stack experiments share these three local comparisons.
function overlapPairs() {
  const {cells,words,back,ahead,bad} = overlapRing();
  const pairs = [];
  for (const a of words) {
    if (cells.filter(i => bad(a,i)).length !== 1) continue;
    for (const b of words) {
      const differs = i => a[i] !== b[i];
      if (cells.some(i => differs(i) && bad(a,i) === bad(a,ahead(i)))) continue;
      if (cells.some(i => bad(a,i) && differs(i) === differs(back(i)))) continue;
      const k = cells.find(differs);
      pairs.push({a,b,k,side:bad(a,k) ? "A" : "B"});
    }
  }
  return pairs;
}

// 780. Hold the source and pads fixed and enumerate every possible lamp
// string for each report.
function overlapRecords(article) {
  const {cells,words,ahead,count} = overlapRing();
  const pairs = overlapPairs(), lamps = "011010";
  function neighbours(row) {
    const changed = (a,b) => cells.filter(i => a[i] !== b[i]);
    return pairs.filter(other => {
      const u = changed(row.a,other.a), v = changed(row.b,other.b);
      return u.length === 1 && v.length === 1 && (u[0] === row.k || v[0] === row.k)
        && (u[0] === ahead(v[0]) || v[0] === ahead(u[0]));
    }).sort((x,y) => count(x.a)-count(y.a));
  }
  const key = row => row.a+"/"+row.b;
  const options = pairs.map(r => `<option value="${key(r)}">${r.a} / ${r.b}</option>`).join("");
  $("p",article).insertAdjacentHTML("afterend", `
    <section class="echo overlap-lab" id="overlapRecords" aria-label="What the two records establish">
      <div class="echo-top"><strong>Was answer 3 new?</strong><button id="pairReset">Reset</button></div>
      <div class="echo-fields">
        <label>Observed flags in A / B<select id="matchPair">${options}</select></label>
        <label>Suppose I also occupied<select id="matchPrior"></select></label>
      </div>
      <div class="overlap-actions">
        <label class="echo-angle"><input id="matchParity" type="checkbox" checked>Read the parity bit</label>
        <button id="matchSwap">Exchange A and B</button>
      </div>
      <p class="memory-key">A flag of 1 exposes a lamp. A question mark means either answer fits. The orange column is where the flags differ. Check which bank has a broken bond ending there.</p>
      <div class="overlap-panes">
        <div class="overlap-pane" id="matchHere"></div>
        <div class="overlap-pane" id="matchThere"></div>
      </div>
      <p id="pairGain"></p>
      <div class="memory-story" aria-live="polite"><strong id="matchClaim"></strong><p id="matchWhy"></p></div>
      <details class="overlap-detail"><summary>Which lamp patterns fit?</summary>
        <p>These are all the possibilities with the same pads and marks. A lit flag reveals that lamp. A question mark means both answers still fit.</p>
        <div id="matchSources"></div></details>
      <div class="memory-links"><a href="#emergence/783">Build the parity display</a>
        <a href="#emergence/787">Derive the pairing</a><a href="#emergence/792">Test two copies</a>
        <a href="#emergence/796">Add more banks</a>
        <a href="#emergence/801">Check the two flags</a><a href="#emergence/802">Choose the probes</a></div>
    </section>`);
  const here = $("#matchPair"), prior = $("#matchPrior"), parity = $("#matchParity");
  const inspect = r => {
    const possible = words.filter(q => (!parity.checked || count(q)%2 === count(lamps)%2)
      && cells.every(i => q[i] === lamps[i] || (r.a[i] === "0" && r.b[i] === "0")));
    const answers = cells.map(i => possible.every(q => q[i] === lamps[i]) ? lamps[i] : "?").join("");
    return {possible,answers};
  };
  function sheet(title,r,view) {
    const line = (label,word,index) => `<tr><th scope="row">${label}</th>${cells.map(i =>
      `<td${i === index ? ' class="memory-change"' : ""}>${word[i]}</td>`).join("")}</tr>`;
    const n = view.possible.length;
    return `<b>${title}</b>
      <table class="memory-sheet" aria-label="${title}">
        <thead><tr><th scope="col">Cell</th>${cells.map(i => `<th scope="col">${i+1}</th>`).join("")}</tr></thead>
        <tbody>${line("A flags",r.a,r.k)}${line("B flags",r.b,r.k)}${line("Answers",view.answers)}</tbody>
      </table>
      <div class="overlap-read">Break in <b>${r.side}</b> at cell ${r.k+1} · ${parity.checked ? "Odd" : "Parity hidden"}</div>
      <div class="overlap-total">${n} possible lamp ${n === 1 ? "pattern" : "patterns"}</div>`;
  }
  function draw() {
    const r = pairs.find(p => key(p) === here.value);
    const t = pairs.find(p => key(p) === prior.value);
    const current = inspect(r), alt = t && inspect(t);
    const index = r.k+1;
    $("#overlapRecords strong").textContent = `Was answer ${index} new?`;
    $("#matchHere").innerHTML = sheet("Observed pair",r,current);
    $("#matchThere").innerHTML = t ? sheet("Proposed earlier pair",t,alt) :
      `<b>No earlier occupation</b><p>The two banks are present together. Nothing says that this resident ever had another report.</p>`;
    const list = (name,v) => `<p><b>${name}</b> ${v.possible.map(q=>`<code>${q}</code>`).join(" ")}</p>`;
    $("#matchSources").innerHTML = list("Observed",current)+(t ? list("Proposed",alt) : "");
    const open = alt && alt.answers[r.k] === "?";
    const gain = open && current.possible.every(q => alt.possible.includes(q));
    const known = mask => mask[r.k] === "1" || (parity.checked && count(mask) === 5);
    $("#pairGain").textContent = known(r.a) && known(r.b) ?
      `Both banks know answer ${index}. Parity supplies it under the dark flag.` :
      `Only ${known(r.a) ? "A" : "B"} knows answer ${index}. Does that mean I learned it?`;
    $("#matchClaim").textContent = !t ? "The match alone gives no acquisition." :
      gain ? `Yes, if I occupied that pair. Answer ${index} was open.` :
      open ? "One answer replaces another." : `No. That pair already gives answer ${index}.`;
    $("#matchWhy").textContent = !t ?
      "Compare either neighbour with this reading. The banks give no date to any of them." :
      `Both pairs put the break in ${r.side} at their mismatch. ${gain ?
        "The observed pair rules out half of the earlier possibilities." :
        open ? "Neither report reconstructs the other. This fails the full test for a gain." :
        alt.answers === current.answers ? "The two pairs determine exactly the same answers." :
        "The proposed pair determines more answers than the observed one."}`;
  }
  function choose(priorIndex=0) {
    const r = pairs.find(p => key(p) === here.value);
    prior.replaceChildren(...neighbours(r).map(p => new Option(p.a+" / "+p.b,key(p))),
      new Option("No earlier pair",""));
    prior.selectedIndex = priorIndex;
    draw();
  }
  here.onchange = () => choose();
  prior.onchange = parity.onchange = draw;
  $("#matchSwap").onclick = () => {
    const t = prior.value.split("/").reverse().join("/");
    here.value = here.value.split("/").reverse().join("/");
    choose();
    prior.value = t;
    draw();
  };
  const reset = () => {
    here.value = "111000/110000";
    parity.checked = true;
    choose();
  };
  $("#pairReset").onclick = reset;
  reset();
}

// 783. Test both candidate displays on all relay strings. The wires show
// each local relation opened at the seam, with r6 on both ends.
function overlapWiring(article) {
  const {cells,words,back,bad} = overlapRing();
  const switches = kind => cells.map(i =>
    `<button aria-label="${kind} ${i+1}" aria-pressed="false"></button>`).join("");
  const display = b => `<div class="overlap-pane" id="relay${b}">
    <div class="relay-title"><b>Display ${b}</b><span></span></div>
    <div class="relay-graph" aria-hidden="true"></div>
    <p class="relay-meta"></p></div>`;
  $("p",article).insertAdjacentHTML("afterend", `
    <section class="echo overlap-lab" id="overlapWiring" aria-label="Six local relay equations">
      <div class="echo-top"><strong>Which display fits?</strong><button id="wireReset">Reset</button></div>
      <p class="memory-key">Try a different static device. Choose its hidden lamp settings and flags. Only the display and notebook are visible to the resident.</p>
      <div class="wire-grid">
        <span>Cell</span>${cells.map(i=>`<span>${i+1}</span>`).join("")}
        <b>Lamp</b>${switches("Lamp")}
        <b>Flag</b>${switches("Flag")}
        <b>Failure</b>${cells.map(()=>'<span class="wire-fault"></span>').join("")}
      </div>
      <label class="echo-angle"><input id="wireOpen" type="checkbox">Omit the relay check between cells 6 and 1</label>
      <div class="overlap-panes">${display(0)}${display(1)}</div>
      <div class="memory-story" aria-live="polite"><strong id="wireAnswer"></strong><p id="wireReason"></p></div>
      <details class="overlap-detail"><summary>Read the wiring</summary>
        <p>The two tracks represent the two relay values. A crossing means the neighbouring values must differ. Start on either track at the left. A closed ring requires both ends to agree because they represent the same relay at cell 6. The dashed gap removes one condition.</p>
        <p>Each card tests all 64 possible relay strings. The buttons choose a configuration for the calculation. They give the resident no means to send a distant signal.</p></details>
      <div class="memory-links"><a href="#emergence/784">Why this rule?</a><a href="#emergence/795">Is stationarity enough?</a></div>
    </section>`);
  const controls = $$(".wire-grid button"), cut = $("#wireOpen");
  function set(button,value) {
    button.setAttribute("aria-pressed",value === "1");
    button.textContent = value;
  }
  function diagram(bits) {
    const path = start => {
      let level = start;
      const y = () => level ? 48 : 16;
      let d = `M12 ${y()}`;
      for (const i of cells) {
        const x = 12+48*i;
        if (!i && cut.checked) { d = `M60 ${y()}`; continue; }
        d += ` C${x+22} ${y()}`;
        level ^= bits[i];
        d += ` ${x+26} ${y()} ${x+48} ${y()}`;
      }
      return `<path d="${d}" stroke="${start ? "#9e431f" : "#0c5957"}" fill="none" stroke-width="3.5" stroke-linecap="round"/>`;
    };
    return `<svg viewBox="0 0 312 64" focusable="false">
      ${cut.checked ? '<path d="M12 16h26 M12 48h26" stroke="#506366" stroke-width="2" stroke-dasharray="4 4"/>' : ""}
      ${path(0)}${path(1)}
      ${[...cells,6].map(i=>[16,48].map(y=>`<circle cx="${12+48*i}" cy="${y}" r="4.7" stroke="#fbfaf6" fill="#192f32" stroke-width="2"/>`).join("")).join("")}
      </svg>`;
  }
  function draw() {
    const [q,a] = [0,6].map(k => controls.slice(k,k+6).map(b => b.textContent).join(""));
    const faults = cells.map(i=>bad(a,i));
    $$(".wire-fault").forEach((el,i) => {
      el.textContent = faults[i] ? "1" : "0";
      el.classList.toggle("failed",faults[i]);
    });
    const fits = [0,1].map(b => {
      const bits = cells.map(i => Number(q[i]) ^ (faults[i] && b));
      const valid = words.filter(r => cells.every(i => (!i && cut.checked)
        || (r[back(i)] ^ r[i]) === bits[i]));
      const card = $("#relay"+b);
      card.classList.toggle("relay-fit",valid.length > 0);
      $(".relay-title span",card).textContent = valid.length+" solutions";
      $(".relay-graph",card).innerHTML = diagram(bits);
      $(".relay-meta",card).textContent = valid.length ? valid.join(" or ") : "The ends disagree";
      return valid.length;
    });
    const odd = fits[1] !== 0;
    $("#wireAnswer").textContent = cut.checked ? "Both readings fit." :
      `Only ${Number(odd)} fits. The lamp parity is ${odd ? "odd" : "even"}.`;
    $("#wireReason").textContent = cut.checked ?
      "With one relay condition missing, each proposed display has two possible completions." :
      `${faults.filter(Boolean).length} failed ${faults.filter(Boolean).length === 1 ? "bond" : "bonds"}. Try changing any flag. Only changing a lamp reverses the required bit.`;
  }
  controls.forEach(b => b.onclick = () => { set(b,b.textContent === "1" ? "0" : "1"); draw(); });
  cut.onchange = draw;
  function reset() {
    cut.checked = false;
    controls.forEach((b,i) => set(b,"011010111000"[i]));
    draw();
  }
  $("#wireReset").onclick = reset;
  reset();
}

// 792. The right-hand hypothesis always reverses the bias. If it also
// reverses the phase the density matrices are related by bank exchange.
function overlapPhase(article) {
  const meter = (name,title,signed=false) => `<div class="phase-meter${signed ? " signed" : ""}">
    <span>${title}</span><b id="${name}"></b>
    <div aria-hidden="true"><i></i></div></div>`;
  function panel(id,name) {
    return `<div class="overlap-pane">
      <div class="relay-title"><b>${name}</b><span id="phase${id}"></span></div>
      ${meter("order"+id,"Ordered match")}
      ${meter("tie"+id,"Two verdicts agree")}
      ${meter("signal"+id,"Coherent product",true)}
    </div>`;
  }
  $("p",article).insertAdjacentHTML("afterend", `
    <section class="echo overlap-lab" id="overlapPhase" aria-label="Two-pair phase experiment">
      <div class="echo-top"><strong>Can the pairs tell left from right?</strong><button id="phaseReset">Reset</button></div>
      <div class="echo-fields">
        <label>Matching bias <output id="phaseValue" for="phaseBias"></output>
          <input type="range" id="phaseBias" min="0" max="100" step="1" value="80"></label>
        <label>Rival hypothesis<select id="phaseSign">
          <option value="same">Reverse only the bias</option>
          <option value="opposite">Reverse bias and phase</option>
        </select></label>
      </div>
      <div class="overlap-panes">${panel("Left","This pair") + panel("Right","Rival pair")}</div>
      <div class="memory-story" aria-live="polite"><strong id="phaseClaim"></strong><p id="phaseWhy"></p></div>
      <p class="memory-key">The ordered match requires named banks. Both lower tests allow a shared exchange of names. The last scale runs from −1 to +1 and needs coherent access to the probe.</p>
      <div class="memory-links"><a href="#emergence/791">Try a single pair</a>
        <a href="#check/time/check_clock_pair_phase">See the matrix test</a><a href="#emergence/780">Return to the two banks</a></div>
    </section>`);
  const bias = $("#phaseBias"), choice = $("#phaseSign");
  function bar(id,value,signed=false) {
    const label = $("#"+id), fill = $("i",label.parentNode);
    label.textContent = signed ? (value < 0 ? "−" : value > 0 ? "+" : "")+Math.abs(value).toFixed(4)
      : Number((100*value).toFixed(2))+"%";
    fill.style.width = (signed ? 50 : 100)*Math.abs(value)+"%";
    fill.style.left = (signed ? 50+50*Math.min(value,0) : 0)+"%";
    fill.classList.toggle("negative",value<0);
  }
  function draw() {
    const n = Number(bias.value), other = choice.value === "opposite";
    $("#phaseValue").textContent = n+"%";
    bias.setAttribute("aria-valuetext",n+" percent");
    for (const [side,k,sign] of [["Left",n,1],["Right",100-n,other ? -1 : 1]]) {
      const p = k/100;
      $("#phase"+side).textContent = k+"%, "+(sign === 1 ? "+i" : "−i");
      bar("order"+side,p);
      bar("tie"+side,p*p+(1-p)*(1-p));
      bar("signal"+side,sign*(2*p-1)*2*Math.sqrt(p*(1-p)),true);
    }
    const same = n === 50 && !other;
    const distinguish = !other && n !== 0 && n !== 100 && n !== 50;
    $("#phaseClaim").textContent = same ? "The two hypotheses coincide." : distinguish ?
      "The coherent product separates them." : "Every anonymous copy test agrees.";
    $("#phaseWhy").textContent = same ? "Reversing a 50% bias leaves it unchanged." : distinguish ?
      "The agreement rates coincide. The opposite signs distinguish the hypotheses when the relative phase is fixed." :
      "Exchanging A and B in every pair maps one state to the other up to a common phase. Extra independent copies cannot settle the choice.";
  }
  bias.oninput = choice.onchange = draw;
  $("#phaseReset").onclick = () => { bias.value = "80"; choice.value = "same"; draw(); };
  draw();
}

// 796. Enumerate the legal spatial layouts instead of assuming a translation.
// Fix the hidden data for this count. Separately count source words compatible
// with an entire visible layout.
function overlapStack(article) {
  const {cells} = overlapRing(), pairs = overlapPairs();
  const anchors = [...new Set(pairs.map(row => row.a))];
  const links = new Map(anchors.map(a => [a,pairs.filter(row => row.a === a)]));
  const options = items => items.map(x => `<option>${x}</option>`).join("");
  $("p",article).insertAdjacentHTML("afterend", `
    <section class="echo overlap-lab" id="overlapStack" aria-label="Compare stacks of adjacent records">
      <div class="echo-top"><strong>Which layouts fit?</strong><button id="stackReset">Reset</button></div>
      <div class="echo-fields">
        <label>Number of banks<select id="stackSize">${options(Array.from({length:12},(_,i) => i+2))}</select></label>
        <label>Flags in bank 1<select id="stackAnchor">${options(anchors)}</select></label>
      </div>
      <div class="overlap-actions">
        <label class="echo-angle"><input id="stackStraight" type="checkbox" checked>Forbid 010 and 101 down any column</label>
        <label class="echo-angle"><input id="stackParity" type="checkbox" checked>Read parity</label>
      </div>
      <p class="memory-key">Read down each layout to compare neighbouring banks in space. A 1 exposes a lamp. An equals sign marks where the two layouts agree.</p>
      <table class="memory-sheet stack-sheet" aria-label="Two possible layouts and the remaining lamp patterns for each">
        <thead><tr><th scope="col">Bank</th><th scope="col">Layout A</th><th scope="col">Layout B</th></tr></thead>
        <tbody id="stackRows"></tbody><tfoot id="stackCounts"></tfoot>
      </table>
      <div class="memory-story" aria-live="polite">
        <strong id="stackSummary"></strong><p id="stackWhy"></p><p id="stackRead"></p>
      </div>
      <div class="memory-links"><a href="#emergence/797">Which answers are new?</a>
        <a href="#emergence/798">What can four banks measure?</a>
        <a href="#check/time/check_clock_stacks">Check the counts</a></div>
    </section>`);
  const size = $("#stackSize"), anchor = $("#stackAnchor");
  const straight = $("#stackStraight"), parity = $("#stackParity");
  function draw() {
    const m = Number(size.value);
    let lines = [[anchor.value]];
    for (let j=1; j<m; j++) {
      lines = lines.flatMap(line => links.get(line[j-1])
        .filter(({b}) => !straight.checked || j === 1 ||
          cells.every(i => line[j-2][i] === line[j-1][i] || line[j-1][i] === b[i]))
        .map(({b}) => [...line,b]));
    }
    const a = lines.find(line => line.slice(1).every((b,j) =>
      links.get(line[j]).some(row => row.b === b && row.side === "A")));
    const b = lines.length === 2 ? lines.find(line => line !== a) :
      lines.find(line => line.every((word,j) => word === a[j%2]));
    const apart = a.filter((word,j) => word !== b[j]).length;
    const wordCell = word => `<td>${cells.map(i =>
      `<span class="flag-${word[i]}">${word[i]}</span>`).join("")}</td>`;
    $("#stackRows").innerHTML = a.map((word,j) =>
      `<tr><th scope="row">${j+1}${word === b[j] ? " =" : ""}</th>${wordCell(word)}${wordCell(b[j])}</tr>`).join("");
    const direct = [a,b].map(line => cells.filter(i => line.some(word => word[i] === "1")).length);
    const counts = direct.map(d => 2 ** Math.max(0,6-d-Number(parity.checked)));
    const row = (label,[left,right]) => `<tr><th scope="row">${label}</th><td>${left}</td><td>${right}</td></tr>`;
    $("#stackCounts").innerHTML = row("Exposed",direct)+row("Patterns",counts);
    $("#stackSummary").textContent = `${lines.length} layouts fit. The two shown differ at ${apart} ${apart === 1 ? "bank" : "banks"}.`;
    $("#stackWhy").textContent = m === 2 ? "Two banks give no triple to check. Each possible match fixes a different second bank." :
      straight.checked ? "Fixing bank 2 would settle the rest. These two layouts differ in as few banks as possible." :
      "Each contact now allows either choice. Layout B repeats the same two banks as often as needed.";
    const explain = !parity.checked ? "Every hidden lamp can vary independently." :
      direct.includes(5) ? "Parity gives the one unexposed lamp when five are visible." :
      direct.some(d => d < 5) ? "Any two hidden lamps can flip together without changing parity." :
      "Every lamp is directly visible somewhere in each layout.";
    $("#stackRead").textContent = `The bottom row counts the lamp patterns consistent with each report. ${explain} The banks have positions, with no dates attached.`;
  }
  size.onchange = anchor.onchange = straight.onchange = parity.onchange = draw;
  const reset = () => {
    size.value = "6";
    anchor.value = "000000";
    straight.checked = parity.checked = true;
    draw();
  };
  $("#stackReset").onclick = reset;
  reset();
}

// 802. Every inference below uses the selected discrepancy bits alone.
// Exhibit a pair with the same A flags in both alignments whenever a
// detector set leaves a blind spot.
function overlapProbes(article) {
  const {cells,back} = overlapRing(), pairs = overlapPairs();
  const key = r => r.a+"/"+r.b;
  const select = pairs.map(r => `<option value="${key(r)}">${r.a} / ${r.b}</option>`).join("");
  const discrepancy = (r,i) => (r.a[back(i)] !== r.b[i]) !== (i === 0);
  const gates = cells.map(i => `<button type="button" aria-pressed="false">
    <span>${i === 0 ? "¬" : ""}A${back(i)+1}</span><b></b><span>B${i+1}</span>
  </button>`).join("");
  $("p",article).insertAdjacentHTML("afterend", `
    <section class="echo overlap-lab" id="overlapProbes" aria-label="Choose local probes">
      <div class="echo-top"><strong>Which way do the banks line up?</strong><button id="diagReset">Reset</button></div>
      <div class="echo-fields">
        <label>Actual flags in A / B<select id="diagPair">${select}</select></label>
        <label>Connected probes<select id="diagSet">
          <option value="101010">Odd sites</option><option value="010101">Even sites</option>
          <option value="111111">All six</option><option value="000000">None</option>
          <option value="custom" disabled>Custom</option></select></label>
      </div>
      <p class="memory-key">Tap a probe to connect or disconnect it. Each compares the indicated flags. Probe 1 inverts A6 at the seam. Only connected results enter the decision.</p>
      <div class="diag-gates" id="diagGates">${gates}</div>
      <div class="diag-key"><span>= Agree</span><span>≠ Differ</span><span>– Off</span></div>
      <div class="memory-story" aria-live="polite">
        <strong id="diagVerdict"></strong><p id="diagReport"></p><p id="diagCover"></p>
      </div>
      <div class="overlap-actions" id="diagOptions" hidden>
        <button id="diagBlind">Show an ambiguous pair</button><button id="diagOther">Switch its alignment</button>
      </div>
      <div class="memory-links"><a href="#emergence/801">Test for a new answer</a>
        <a href="#emergence/803">Try just one probe</a><a href="#emergence/804">Recover the joint table</a>
        <a href="#check/time/check_clock_contacts">Check every pair</a></div>
    </section>`);
  const actual = $("#diagPair"), preset = $("#diagSet");
  const buttons = [...$("#diagGates").querySelectorAll("button")];
  let enabled = [];
  function draw() {
    const row = pairs.find(r => key(r) === actual.value);
    const reading = r => cells.map(i => !enabled[i] ? "–" : discrepancy(r,i) ? "≠" : "=").join("");
    const bits = reading(row), m = enabled.filter(Boolean).length;
    buttons.forEach((button,i) => {
      button.setAttribute("aria-pressed",String(enabled[i]));
      button.setAttribute("aria-label",`Probe ${i+1}, ${i === 0 ? "inverted " : ""}A${back(i)+1} and B${i+1}, ${
        !enabled[i] ? "off" : discrepancy(row,i) ? "different" : "agree"}`);
      button.classList.toggle("diag-hit",bits[i] === "≠");
      $("b",button).textContent = bits[i];
    });
    const mask = enabled.map(Number).join("");
    preset.value = [...preset.options].some(opt => opt.value === mask) ? mask : "custom";
    const compatible = pairs.filter(r => reading(r) === bits);
    const forward = compatible.filter(r => r.side === "A").length;
    const reverse = compatible.length - forward;
    $("#diagVerdict").textContent = forward && reverse ? "Both alignments fit." :
      forward ? "Forward alignment." : "Reverse alignment.";
    $("#diagReport").textContent = `These readings fit ${forward} forward and ${reverse} reverse pairs.`;
    const blind = pairs.filter(r => r.side === "B" && !reading(r).includes("≠"));
    const other = pairs.find(r => r.a === row.a && r.side !== row.side && reading(r) === bits);
    $("#diagCover").textContent = (m === 1 ? "One probe" : `${m} probes`) + (blind.length ?
      ` leave${m === 1 ? "s" : ""} ${blind.length} reverse pairs that look forward. Try each alignment with A fixed.` :
      ` decide every legal pair. ${m === 3 ? "Removing any probe leaves a blind spot." : "Three alternating probes would also suffice."}`);
    $("#diagOptions").hidden = !blind.length;
    $("#diagBlind").hidden = !!other;
    $("#diagOther").hidden = !other;
    $("#diagBlind").onclick = () => { actual.value = key(blind[0]); draw(); };
    $("#diagOther").onclick = () => { actual.value = key(other); draw(); };
  }
  buttons.forEach((b,i) => { b.onclick = () => { enabled[i] = !enabled[i]; draw(); }; });
  actual.onchange = draw;
  preset.onchange = () => { enabled = [...preset.value].map(b => b === "1"); draw(); };
  const reset = () => {
    actual.value = "111000/110000";
    preset.value = "101010";
    preset.onchange();
  };
  $("#diagReset").onclick = reset;
  reset();
}
