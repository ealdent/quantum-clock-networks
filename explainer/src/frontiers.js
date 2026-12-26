// A classical illustration of selection in Sampling.md. The photos never change.
function photoExperiment() {
  const photos = ["off","on","on","off"];
  const buttons = $$("[data-photos]");
  $(".photos").innerHTML = photos.map((state,i) =>
    `<div class="snapshot ${state}" role="img">
      <svg viewBox="0 0 60 66" aria-hidden="true">
        <path d="M30 0V14" stroke="currentColor" stroke-width="2"/>
        <path d="M24 14h12v8H24z" fill="currentColor"/>
        <circle cx="30" cy="33" r="11" stroke="currentColor" stroke-width="2"/>
        ${state==="on" ? '<path d="M10 33h-6m12 14-5 5m19 1v6m14-12 5 5m1-19h6" stroke="currentColor" stroke-width="2"/>' : ""}
      </svg>
      <span>Log · ${state}</span>
    </div>`).join("");
  function select(mode) {
    const selected = photos.filter(state => mode==="all" || state===mode);
    buttons.forEach(b=>b.setAttribute("aria-pressed", b.dataset.photos===mode));
    $$(".snapshot").forEach((el,i)=>{
      const chosen = mode==="all" || photos[i]===mode;
      el.classList.toggle("picked",chosen);
      el.setAttribute("aria-label",`Photo ${i+1}, lamp and log ${photos[i]}, ${chosen?"selected":"excluded"}`);
    });
    $("#photoRate").textContent = (100*selected.filter(s=>s==="on").length/selected.length)+"% on";
    $("#photoCount").textContent = selected.length+" of 4 photos";
    $("#photoLesson").textContent = {
      off:"Only the two dark lamps count. Try setting B.",
      on:"Now every selected lamp is on. The log agrees. Did anything in the photos change?",
      all:"Nothing changed in any photo. The clock just selected a different half of the collection."
    }[mode];
  }
  buttons.forEach(b=>b.onclick=()=>select(b.dataset.photos));
  select("off");
}

const reviewLabels = ["Findings", "Clocks", "Signals", "Detector proof", "Earlier problems"];
function reviewPage(row) {
  const {report} = row.target;
  const nav = data.reviews.map((v,i)=> v===report ?
    `<strong aria-current="page">${reviewLabels[i]}</strong>` : link(v.route,reviewLabels[i])).join("");
  detail.innerHTML += `<div class="kicker">Research assessment · December 2026</div>
    <h1>${esc(report.title)}</h1>
    <nav class="resource-links" aria-label="Research assessments">${nav}</nav>
    <article class="manuscript">${report.html}</article>
    <details class="tex"><summary>Original text and equations</summary>${codeBlock(report.source)}</details>
    <nav class="prev-next">${link("overview","← The main question")}${original(report.path,"Markdown")}${link("frontiers","All experiments →")}</nav>`;
  wrapMath();
}

// This file runs inside the reader's closure. The response factors are from
// Joint-test, eq. (5). Only their vanishing matters for a ranking.
function maskExperiment() {
  const letters = "ABC";
  const grid = $("#maskGrid");
  const pop = n => (n & 1) + ((n >> 1) & 1) + ((n >> 2) & 1);
  const orders = ["ABC", "ACB", "BAC", "BCA", "CAB", "CBA"];
  const dial = $("#maskDial");
  let masks = [0, 1, 7], visible = true;
  grid.innerHTML = '<span>Lab</span><span>1</span><span>2</span><span>3</span><span>Cells</span>' +
    [...letters].map((name, i) => '<b>'+name+'</b>' + [0,1,2].map(j =>
      `<button aria-label="Lab ${name}, cell ${j+1}" data-mask-cell="${3*i+j}"></button>`).join("")+
      '<span class="cell-count"></span>').join("");
  function paint() {
    const edges = [];
    masks.forEach((a,i) => {
      $$(".cell-count",grid)[i].textContent = pop(a);
      masks.forEach((b,j) => {
        if (visible && (b & ~a)) edges.push([letters[i],letters[j]]);
      });
    });
    const fits = orders.filter(r => edges.every(([i,j]) => r.indexOf(i) < r.indexOf(j)));
    $$("button",grid).forEach((button,k) => {
      button.setAttribute("aria-pressed", Boolean(masks[Math.floor(k/3)] & (1<<(k%3))));
    });
    dial.textContent = visible ? "Hide dial" : "Reveal dial";
    dial.setAttribute("aria-pressed",visible);
    $("#maskResult").textContent = fits.length === 1 ? [...fits[0]].join(" → ") :
      fits.length ? "Order ambiguous" : "No order fits";
    $("#maskCount").textContent = fits.length + " of 6 orders";
    $("#maskReason").textContent = !visible ? "The lamps alone look like fair coins. All six orders fit." :
      !fits.length ? "Two labs each have a cell the other lacks. Each would have to come first." :
      fits.length > 1 ? "Identical rows leave a tie. The theorem assumes distinct rows. Here we also show what the ranking rule does with duplicates." :
      "The sets nest. A smaller set comes first. Invert the cells to reverse the order without changing distances.";
  }
  grid.onclick = event => {
    const button = event.target.closest("button");
    if (!button) return;
    const k = +button.dataset.maskCell;
    masks[Math.floor(k/3)] ^= 1 << (k%3);
    paint();
  };
  $("#maskReset").onclick = () => { masks = [0,1,7]; visible = true; paint(); };
  $("#maskCross").onclick = () => { masks = [1,2,7]; visible = true; paint(); };
  $("#maskInvert").onclick = () => { masks = masks.map(a => 7^a); paint(); };
  dial.onclick = () => { visible = !visible; paint(); };
  paint();
}

const inquiryGroups = [
  ["01", "Order, action and witnesses", "Which observations require a history?", 0,3],
  ["02", "From geometry to a readable record", "What must an observer in a gravity model be able to do?", 3,10],
  ["03", "Information in quantum signals", "Which differences can any measurement reveal?", 10,11]
];
const inquiryTitles = new Map(data.frontiers.map(g => [g.id,g.short]));
function prepareInquiries() {
  photoExperiment();
  maskExperiment();
  for (const report of data.reviews) {
    add(report.route,"","guide",report.title,report.source,
      "Novelty and open problems",{kind:"review",report});
  }
  const panel = $("#chapters .nav-bottom");
  panel.insertAdjacentHTML("beforebegin", "<p>New studies</p>" + data.frontiers.map((g,i) =>
    `<a href="#${g.id}"><span>${15+i}</span> ${esc(g.short)}</a>`).join(""));
  add("frontiers","","guide","Can a reading establish a history?",
    data.frontiers.map(g=>g.title+" "+g.takeaway).join(" "), "Overview of the new studies",{kind:"map"});
  for (const [i,g] of data.frontiers.entries()) {
    filter.add(new Option((15+i)+"  "+g.short,g.id));
    add(g.id,g.id,"guide",g.title,[g.takeaway,g.relation,g.status].join(" "),"Study overview",{kind:"group",g});
    for (const e of g.experiments) {
      add(e.route,g.id,"guide",e.title,[e.finding,e.argument,e.lean,e.limits].join(" "),
        "Experiment and limits",{kind:"case",g,e});
    }
  }
  for (const note of data.notes) {
    add(note.route,note.book,"note",note.title,note.source,note.path.slice(10),note);
  }
}

function inquiryMap() {
  const chapters = inquiryGroups.map(([n,name,q,start,end]) =>
    `<section class="topic-block"><div class="kicker">Part ${n} · ${esc(name)}</div>
      <h2>${esc(q)}</h2>
      ${data.frontiers.slice(start,end).map((g,j) =>
        `<a class="topic-row" href="#${g.id}"><span>${15+start+j}</span>
        <div><strong>${esc(g.title)}</strong><p>${esc(g.takeaway)}</p>
        <small>${g.experiments.length} investigation${g.experiments.length===1?"":"s"} · ${modules.filter(m=>m.book===g.id).reduce((a,m)=>a+m.declarations.length,0)} Lean results</small></div><b>→</b></a>`).join("")}</section>`).join("");
  detail.innerHTML += `<div class="kicker">Research map · Working results</div>
    <h1>Can a reading establish a history?</h1>
    <article class="manuscript"><p class="summary">A clock can tell us how to sort observations. A stronger test asks whether a physical intervention left a record that another observer can verify. The gap between these tests runs through the new studies.</p>
    <p>${link("review","Which results look new?")} · ${link("review/clocks","What would show time emerges?")} · ${link("review/problems","Earlier open problems")}</p>
    <div class="scope"><h3>What appears new here?</h3>
    <ul>
      <li>${link("case/clock-emergence/1","Agreement without a sequence.")} Switch responses and distances between probes can agree on one ranking because both depend on the same fixed connections. A test of either one can miss that shared cause.</li>
      <li>${link("case/observer-arrow/8","Two displays can pick a direction together.")} In a four-spin model, either display alone leaves the two directions tied. Matching signs select one order and opposite signs select its reverse. This preference survives even with no transmission along the path.</li>
      <li>${link("case/jt-capacity/1","A stable bit can become unreadable.")} In the reduced gravity model, the spectrum of the reader’s old memory and the remaining gravitational phase jointly limit success. Even an arbitrarily long future along the exterior branch need not give a good readout.</li>
      <li>${link("case/curve-information/1","An information bound on any finite graph.")} For fixed label probabilities and lower bounds on pairwise similarity, the proposed optimum can be reached with pure signals. The written proof goes beyond the formalized matrix inequalities.</li>
    </ul>
    <p>These are candidates for review. Each investigation distinguishes the written argument from the exact Lean statements and numerical tests. Priority and the physical reductions remain open to independent scrutiny.</p></div>
    <h2>Nine snapshots or eleven readings?</h2>
    <p>They answer different questions about the same six-level example. ${link("case/clock-emergence/3","Nine unordered snapshots")} suffice to recover a consecutive block up to reversal, if the step promise holds. ${link("direction","Eleven labelled dates")} are needed for the first guaranteed advantage in distinguishing the step from its inverse under an unknown common frame. Neither experiment infers a succession of events from the presence of a clock alone.</p>
    <div class="resource-links">${browse("frontiers","note","All research notes")}${browse("frontiers","lean","New Lean results")}${browse("frontiers","check","Reproduced checks")}${link("literature","Prior work on the papers")}${link("note/curve-information/Literature.md","Signal literature")}</div>
    ${chapters}</article>`;
}

const crossLinks = {
  "clock-emergence":["time","direction","internal","internal-observer"],
  "internal-observer":["internal","clock-emergence","observer-arrow"],
  "observer-arrow":["arrow","internal-observer","order"],
  "black-hole-time":["time","jt-clock-review","jt-observer"],
  "jt-clock-review":["black-hole-time","jt-observer"],
  "jt-observer":["jt-clock-review","jt-autonomy","internal-observer"],
  "jt-autonomy":["jt-observer","jt-memory"],
  "jt-memory":["jt-autonomy","jt-classical"],
  "jt-classical":["jt-memory","jt-capacity"],
  "jt-capacity":["jt-classical","curve-information","dimension"],
  "curve-information":["jt-capacity","time","direction"]
};
function investigationLinks(items) {
  if (!items.length) return "";
  const ordered = ["note","lean","check","source"];
  const entries = items.map(route=>byRoute.get(route));
  return ordered.map(type => {
    const list = entries.filter(r => type==="lean" ? r.target.declarations :
      r.type===type && !r.target.declarations);
    if (!list.length) return "";
    const heading = {note:"Derivations",lean:"Formal proofs",check:"Programs and results",source:"Verification files"}[type];
    return `<div class="study-evidence"><h3>${heading}</h3>` + list.map(r => {
      const m = r.target;
      if (!m.declarations) return `<p>${link(r.route,r.title)}${type==="check"?" · "+esc(m.path.split("/").slice(2,-1).join("/")):""}</p>`;
      return `<details><summary>${esc(r.title)} · ${m.declarations.length} results</summary><p>${link(r.route,"Open full module →")}</p>
        <ul class="directory">${m.declarations.map(d=>`<li>${link("proof/"+d[0],d[0])}</li>`).join("")}</ul></details>`;
    }).join("")+"</div>";
  }).join("");
}

function readerLimit() {
  return `<section class="reader-limit" aria-label="Binary reader calculation">
    <h3>How much of a stable bit can you read?</h3>
    <p>Two values are equally likely. Your old memory starts in the same state for both. Give the reader less phase separation to see what happens farther out on the exterior branch.</p>
    <label for="readerSpectrum">Old memory · eigenvalues</label>
    <select id="readerSpectrum">
      <option value="0.4,0.4,0.1,0.1">Correlated pair · 0.4, 0.4, 0.1, 0.1</option>
      <option value="0.5,0.5">Fully mixed · 0.5, 0.5</option>
      <option value="1,0">Pure · 1, 0</option>
      <option value="0.6,0.3,0.1">Three levels · 0.6, 0.3, 0.1</option>
    </select>
    <label for="readerPhase">Available half phase difference B · <output id="phaseValue"></output></label>
    <input type="range" min="0" max="180" value="90" id="readerPhase">
    <div><span id="spectrumGap"></span><strong id="readerScore" aria-live="polite"></strong></div>
    <p id="readerExplanation"></p>
    <small>This evaluates the proposed supremum with a known memory basis. It takes B as input. The ${link("note/jt-capacity/gravity/Spectrum.md","derivation")} obtains B from the geometry.</small>
  </section>`;
}

function setReaderLimit() {
  const phase = $("#readerPhase"), spectrum = $("#readerSpectrum");
  function update() {
    const values = spectrum.value.split(",").map(Number);
    const half = Math.floor(values.length/2);
    const gap = values.slice(0,half).reduce((s,v,i)=>s + v - values.at(-1-i),0);
    const degrees = +phase.value;
    const probability = (1 + gap*Math.sin(Math.min(degrees,90)*Math.PI/180))/2;
    $("#phaseValue").textContent = degrees+"°";
    $("#spectrumGap").textContent = "Γ = "+gap.toFixed(2);
    $("#readerScore").textContent = (100*probability).toFixed(1)+"% success";
    $("#readerExplanation").textContent = gap===0 ? "No phase can help a fully mixed independent memory." :
      degrees===0 ? "No phase separation remains. Even a pure memory can only guess." :
      degrees>=90 ? "The phase contribution has reached its maximum. Only the difference between the upper and lower halves of the spectrum matters. An odd middle level drops out." :
      "The advantage over a coin flip is half the spectral difference Γ times the sine of B.";
  }
  phase.oninput = spectrum.onchange = update;
  update();
}

function inquiry(row) {
  const {g,e,kind} = row.target;
  if (kind==="review") return reviewPage(row);
  if (kind==="map") return inquiryMap();
  const paths = crossLinks[g.id];
  const pos = g.experiments.indexOf(e);
  const adjacent = (s,tag) => s ? link(s.route,tag+s.title) : link(g.id,"All investigations");
  const proofText = s => esc(s).replace(/[A-Za-z][\w']*(?:\.[\w']+)+/g,
    id => byRoute.has("proof/"+id) ? link("proof/"+id,id) : id);
  detail.innerHTML += `<div class="kicker">${link("frontiers","New studies")} · ${esc(g.short)}${e?" · "+(pos+1)+" / "+g.experiments.length:""}</div>
    <h1>${esc(row.title)}</h1>
    <article class="manuscript">
    <p class="summary">${esc(e?e.finding:g.takeaway)}</p>
    ${e ? `${row.route==="case/jt-capacity/1"?readerLimit():""}<h2>How the argument works</h2><p>${esc(e.argument)}</p>
      <div class="scope"><h3>What Lean checks</h3><p>${proofText(e.lean)}</p>
      <h3>What remains conditional</h3><p>${esc(e.limits)}</p></div>
      ${investigationLinks(e.items)}
      <nav class="prev-next">${adjacent(g.experiments[pos-1],"← ")}${adjacent(g.experiments[pos+1],"Next · ")}</nav>` :
    `<div class="resource-links">${link(g.overview,"Full research note")}${browse(g.id,"lean","Lean results")}${checks.some(c=>c.book===g.id)?browse(g.id,"check","Calculations"):""}</div>
      <h2>How this fits</h2><p>${esc(g.relation)}</p>
      <p class="revision">${esc(g.status)}</p>
      <h2>Follow the evidence</h2>${g.experiments.map((study,i)=>
        `<a class="topic-row" href="#${study.route}"><span>${String(i+1).padStart(2,"0")}</span>
        <div><strong>${esc(study.title)}</strong><p>${esc(study.finding)}</p></div><b>→</b></a>`).join("")}
      ${investigationLinks(g.items)}
      <h2>Connected studies</h2><div class="resource-links">${paths.map(k=>link(k,label(k))).join("")}</div>`}
    </article>`;
  if ($("#readerPhase",detail)) setReaderLimit();
}

function researchNote(row) {
  const n = row.target;
  const parent = byRoute.get(n.parent);
  detail.innerHTML += `<div class="kicker">Research note · ${esc(label(n.book))}</div>
    <h1>${esc(row.title)}</h1>
    <div class="resource-links">${link(parent.route,"← "+parent.title)}${original(n.path,"Original Markdown")}</div>
    <p class="caption">Unreviewed source. For archived commands replace <code>pending/</code> with <code>processed/</code>. ${link("evidence","Verification scope")}</p>
    <article class="manuscript">${n.html}</article>
    <details class="tex"><summary>Original text and equations</summary>${codeBlock(n.source)}</details>
    <nav class="prev-next">${link(parent.route,"← "+parent.title)}${link("frontiers","All new studies →")}</nav>`;
  wrapMath();
}
