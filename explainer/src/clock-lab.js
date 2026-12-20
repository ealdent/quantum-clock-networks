"use strict";

// The blind decoder is given an output word with null for a missing record.
// The generating origin never enters the test of candidate explanations.
function createClockLab(clocks) {
  const panel = document.getElementById("clockLab");
  const get = id => document.getElementById(id);
  const each = (selector, fn) => panel.querySelectorAll(selector).forEach(fn);
  const pct = x => x === 0 ? "0%" : (100*x).toFixed(x < .001 ? 5 : 2) + "%";
  const ints = n => Array.from({length:n}, (_, i) => i);
  const sites = ints(6);
  const next = i => (i+1)%6;
  const prev = i => (i+5)%6;
  const set = (id, s) => { get(id).textContent = s; };
  function choices(menu, count, selected) {
    menu.replaceChildren(...ints(count).map(i => new Option(String(i), String(i))));
    menu.value = Math.min(selected, count-1);
  }
  function show(name, test) {
    const known = Array.from(panel.querySelectorAll("[data-pane]")).some(p => p.dataset.pane === name);
    if (!known) name = "records";
    each("[data-lab]", b => b.setAttribute("aria-pressed", b.dataset.lab === name));
    each("[data-pane]", p => { p.hidden = p.dataset.pane !== name; });
    if (name === "bell") {
      bellTest = ["order","payload","trial","neighbors"].includes(test) ? test : "order";
      if (test) {
        get("bellAxis").value = "fixed";
        get("bellCopy").value = "arrows";
        get("bellSize").value = 6;
        get("bellKeep").value = 100;
      }
      bell();
    }
    if (name === "twins") {
      meter = ["balanced","matched","local"].includes(test) ? test : "wall";
      twins();
    }
    if (name === "register") {
      source = ["time","energy"].includes(test) ? test : "shared";
      if (test) get("bankB").value = 0;
      banks();
    }
    return known;
  }
  each("[data-lab]", b => b.onclick = () => {
    show(b.dataset.lab);
    history.replaceState(null, "", "#time?lab=" + b.dataset.lab);
  });

  // In each diagram, edge i joins i to its clockwise neighbor.
  const point = (i, r) => [160+r*Math.sin(i*Math.PI/3), 156-r*Math.cos(i*Math.PI/3)];
  function arrow(x, y, angle, length, cls, width = 3) {
    return `<g transform="translate(${x} ${y}) rotate(${angle})" class="${cls}">
      <path d="M0 0H${length-5}" stroke="currentColor" stroke-width="${width}" stroke-linecap="round"/>
      <path d="M${length-11} -6L${length+1} 0L${length-11} 6Z" fill="currentColor"/></g>`;
  }
  function draw(id, desc, nodes, edges, value, label) {
    const word = nodes.map((b,i) => i + " " + (b === null ? "empty" : b)).join(", ");
    const lines = sites.map(i => {
      const [x,y] = point(i, 109), [u,v] = point(next(i), 109);
      if (edges[i] === 0) return `<path class="lab-track" d="M${x} ${y}L${u} ${v}"/>`;
      if (edges[i] === null) return `<path class="lab-doubt" d="M${x} ${y}L${u} ${v}"/>
        <circle cx="${(x+u)/2}" cy="${(y+v)/2}" r="12" fill="#f5e0ce"/>
        <text class="lab-question" x="${(x+u)/2}" y="${(y+v)/2+6}">?</text>`;
      const d = edges[i];
      return arrow((x+u)/2-d*(u-x)*.25, (y+v)/2-d*(v-y)*.25,
        Math.atan2(d*(v-y),d*(u-x))*180/Math.PI, 54.5, "clock-solid");
    }).join("");
    const circles = nodes.map((b, i) => {
      const [x,y] = point(i, 109), [u,v] = point(i, 141);
      return `<circle class="lab-node${b === null ? " lab-empty" : ""}" cx="${x}" cy="${y}" r="20"/>
        <text class="lab-index" x="${u}" y="${v+5}">${i}</text>
        <text class="lab-symbol" x="${x}" y="${y+7}">${b ?? "–"}</text>`;
    }).join("");
    const route = edges.map((e,i) => e === null ? i+" to "+next(i)+" disputed" :
      e ? (e>0 ? i+" to "+next(i) : next(i)+" to "+i) : "").filter(Boolean).join(", ");
    get(id).innerHTML = `<title id="${desc}">${word}. ${route || "No arrows"}. ${value} ${label}</title>
      ${lines}${circles}<text class="lab-number" x="160" y="157">${value}</text>
      <text class="lab-index" x="160" y="179">${label}</text>`;
  }

  function writeBits(p, first, size, at) {
    const y = Array(6).fill(null);
    const edges = Array(6).fill(0);
    if (size) {
      const t = (first+at)%6;
      y[t] = p[t];
      for (let r = 0; r+1 < size; r++) edges[(first+r)%6] = r < at ? -1 : 1;
      for (let k = 1; k < size; k++) {
        const r = (t+k)%6, l = (t-k+6)%6;
        if (at+k < size) y[r] = p[r] ^ y[prev(r)];
        if (at-k >= 0) y[l] = p[l] ^ y[next(l)];
      }
    }
    return {y, edges, root:(first+at)%6};
  }

  function decode(p, y) {
    const size = y.filter(b => b !== null).length;
    const first = size ? sites.find(i => y[i] !== null && y[prev(i)] === null) : 0;
    // With unobserved settings, every candidate can be re-encoded.
    const fits = ints(size || 6).map(k => writeBits(p || sites.map(() => 0), first, size, k))
      .filter(a => !p || a.y.every((v,i) => v === y[i]));
    const edges = sites.map(i => fits.every(a => a.edges[i] === fits[0].edges[i]) ? fits[0].edges[i] : null);
    return {roots:fits.map(a => a.root), edges, certain:edges.filter(Boolean).length};
  }

  const origin = get("recordOrigin"), length = get("recordSize"), arm = get("recordArm");
  choices(origin, 6, 0);
  choices(length, 6, 5);
  choices(arm, 5, 3);
  let bits = "001101";
  function records() {
    const p = [...bits].map(Number), t = +origin.value, m = +length.value, a = +arm.value;
    const hidden = get("recordHide").checked;
    const back = Math.max(m-1-a, 0);
    const word = writeBits(p, (t+6-back)%6, m, back);
    const count = Math.max(0,m-1);
    const answer = decode(hidden ? null : p, word.y);
    draw("recordRing","recordDesc",word.y,answer.edges,answer.certain+" / "+count,"arrows known");
    set("recordRoots", m ? (answer.roots.length === 1 ? "Only origin " : "Possible origins · ") +
      answer.roots.join(", ") : "All six origins fit");
    set("recordNote", !m ? "No clock has written yet." : !count ? "There is one record and no edge." :
      hidden ? "With unknown inputs any active site can reproduce all the outputs." :
      answer.certain === count ? "Every arrow is forced by the visible bits." :
      "Each disputed edge can point either way without changing any visible bit.");
    set("recordActual", m ? "The actual origin is "+t+". Counterclockwise steps · "+back :
      "No source has activated. The free wall sits at "+t+".");
    each("#recordBits button", (b,i) => {
      b.querySelector("b").textContent = p[i];
      b.setAttribute("aria-pressed", p[i] === 1);
      b.setAttribute("aria-label", "Site " + i + ", input " + p[i] + ". Toggle input.");
    });
    each("[data-bits]", b => b.setAttribute("aria-pressed", b.dataset.bits === bits));
    // The rate is the exact prior mean for this setting, without conditioning.
    let sum = 0, perfect = 6;
    for (const start of sites) {
      for (let size = 1; size <= 5; size++) {
        for (let k = 0; k < size; k++) {
          const {y} = writeBits(p,start,size,k);
          const c = decode(hidden ? null : p,y).certain;
          sum += c;
          if (c === size-1) perfect++;
        }
      }
    }
    set("recordRate", `Mean known · ${(sum/96).toFixed(3)} of 2.5 arrows. Complete in ${perfect}/96 histories.`);
    return {known:answer.certain, roots:answer.roots, outputs:word.y};
  }
  for (const i of sites) {
    const button = document.createElement("button");
    button.innerHTML = `<span>${i}</span><b></b>`;
    button.onclick = () => {
      bits = bits.slice(0,i)+(1-Number(bits[i]))+bits.slice(i+1);
      records();
    };
    get("recordBits").append(button);
  }
  each("[data-bits]", b => b.onclick = () => { bits = b.dataset.bits; records(); });
  origin.onchange = arm.onchange = get("recordHide").onchange = records;
  length.onchange = () => {
    choices(arm, Math.max(1, +length.value), +arm.value);
    arm.disabled = +length.value < 2;
    records();
  };
  records();

  let writing = "120000";
  function mask(i) { return Math.max(0, Number(writing[i])-1); }
  function occupied(i) { return writing[i] !== "0"; }
  function locked(i) { return !!((mask(prev(i)) & 2) || (mask(next(i)) & 1)); }
  function redraw(message = "") {
    const m = sites.filter(occupied).length;
    const edges = sites.map(i => mask(next(i)) & 1 ? 1 : mask(i) & 2 ? -1 : 0);
    const x = sites.map(i => !occupied(i) ? null : locked(i) ? "×" : "✓");
    const probability = clocks.weights[writing] || 0;
    draw("writeRing","writeDesc",x,edges,pct(probability),"flip weight");
    each("#writeSites button", (b,i) => {
      b.setAttribute("aria-pressed", occupied(i));
      b.setAttribute("aria-label", `Site ${i}. ${locked(i) ? "In use" : occupied(i) ? "Erase record" : "Write record"}.`);
      b.querySelector("b").textContent = locked(i) ? "×" : occupied(i) ? "−" : "+";
      b.classList.toggle("blocked", locked(i));
    });
    each("[data-word]", b => b.setAttribute("aria-pressed", writing === b.dataset.word));
    set("writeStat", m+" / 6 occupied · " + edges.filter(Boolean).length + " receipts");
    const loop = writing === "222222" || writing === "333333";
    set("writeNote", message || (loop ? "Every site is cited. The loop is consistent locally, yet unreachable from blank." :
      "Choose + to write, − to erase. A cross means another site relies on that record."));
    const q = +get("wallColors").value;
    const roots = [...writing].filter(k => k === "1").length;
    const legal = m < 6 && roots === 1 && !writing.includes("4");
    const weight = q === 2 ? (!m || loop ? 1/3 : 0) : !m ? 6/96 : legal ? 1/96 : 0;
    const why = q === 2 ? "The rule closes. Only blank and the two full loops contribute in this control." :
      (q === 4 ? "Two independent ground modes. " : "One ground ray. ") +
      (!m ? "The origin can sit at any empty site." : legal ? "One origin, at most one parent per clock." :
       "One origin and a single open interval are required.");
    set("writeWall", `Color model · ${pct(weight)} for this word. ${why}`);
  }
  for (const i of sites) {
    const b = document.createElement("button");
    b.innerHTML = `<span>${i}</span><b></b>`;
    b.onclick = () => {
      if (locked(i)) {
        const readers = [mask(prev(i)) & 2 ? prev(i) : null, mask(next(i)) & 1 ? next(i) : null]
          .filter(k => k !== null);
        redraw(`Cannot erase ${i}. Cited by ${readers.join(" and ")}. Undo the readers first.`);
        return;
      }
      const digit = occupied(i) ? 0 : 1+Number(occupied(prev(i)))+2*Number(occupied(next(i)));
      writing = writing.slice(0,i)+digit+writing.slice(i+1);
      redraw();
    };
    get("writeSites").append(b);
  }
  each("[data-word]", b => b.onclick = () => { writing = b.dataset.word; redraw(); });
  get("wallColors").onchange = () => redraw();
  redraw();

  const nRange = get("clockN"), dRange = get("clockD");
  const choose3 = m => m*(m-1)*(m-2)/6;
  const volume = n => 1+n*(n-1)/2;
  function range() {
    const n = +nRange.value;
    dRange.max = n-1;
    const d = +dRange.value, B = volume(n), total = n*B;
    set("clockSites", n);
    set("clockSteps", d);
    const one = k => choose3(n+1-k), both = k => one(k) + one(n-k);
    const x = k => 42+(k-1)/(n-2)*272, y = h => 222-540*h/total;
    const vertical = [0,10,20,30].map(r => `<path class="lab-track" d="M42 ${222-5.4*r}H314"/>
      <text x="18" y="${226-5.4*r}" class="lab-index">${r}%</text>`).join("");
    const ticks = [...new Set([1,Math.floor(n/2),n-1])].map(k =>
      `<text class="lab-index" x="${x(k)}" y="242">${k}</text>`).join("");
    function series(f, color) {
      const points = ints(n-1).map(k => x(k+1)+","+y(f(k+1))).join(" ");
      return `<g class="${color}"><polyline fill="none" stroke="currentColor" stroke-width="2.5" points="${points}"/>
        <circle cx="${x(d)}" cy="${y(f(d))}" r="5" fill="currentColor" stroke="white" stroke-width="1.5"/></g>`;
    }
    get("routePlot").innerHTML = `<title id="plotDesc">${n} sites, ${d} steps. Both directions ${pct(both(d)/total)}. One lane ${pct(one(d)/total)}.</title>
      <text class="lab-index" x="174" y="22">Unconditional probability</text>${vertical}${ticks}
      <path class="lab-track" d="M${x(d)} 42V222"/>
      ${series(both, "clock-solid")}${series(one,"clock-warm")}
      <text class="lab-index" x="177" y="266">Clockwise steps to target</text>`;
    set("routeMass", `${both(d).toLocaleString("en-US")} of ${total.toLocaleString("en-US")} histories · ${pct(both(d)/total)}`);
    const lane = one(d)/total;
    set("routeNote", `Clockwise lane · ${pct(lane)}. Other direction · ${pct(one(n-d)/total)}. A zero input always gives zero.`);
    const rate = 4*Math.sin(Math.PI/n)**2;
    const fmt = a => a.toExponential(2).replace(/e-(\d+)/, (_, digits) =>
      " × 10⁻"+[...digits].map(d => "⁰¹²³⁴⁵⁶⁷⁸⁹"[d]).join(""));
    const tilt = n%2 === 0 && 2*d === n ?
      ` With the triangular preparation error it takes only ${fmt(6/(B*(2*d*d+1)))} excess energy to lower the response to ${pct(both(d)/total*3*(d-2)*(2*d-1)/(10*(2*d*d+1)))}.` :
      " Choose the farthest target at an even size to see the effect of a preparation error.";
    set("routeGap", `Gap bounds · ${fmt(rate/B/(1+n*rate))} to ${fmt(rate/B)}.${tilt}`);
  }
  nRange.oninput = () => {
    if (+dRange.value === Math.floor((Number(dRange.max)+1)/2)) {
      dRange.max = +nRange.value-1;
      dRange.value = Math.floor(+nRange.value/2);
    }
    range();
  };
  dRange.oninput = range;
  function far(n) {
    nRange.value = n;
    dRange.max = n-1;
    dRange.value = Math.floor(n/2);
    range();
  }
  get("clockFar").onclick = () => far(+nRange.value);
  get("clockSmall").onclick = () => far(6);
  get("clockLarge").onclick = () => far(320);
  range();

  function hands() {
    const n = +get("handN").value;
    get("handD").max = n-2;
    get("handD").min = 2-n;
    const d = +get("handD").value, amp = +get("spinState").value;
    const corrected = get("axisReset").checked;
    const theta = corrected ? 0 : Math.PI * ({parity:1, quarter:.5, half:1/n, turn:2/n})[get("spinStep").value];
    const count = k => Math.floor((n-Math.abs(k))/2)+Number(!k);
    const avg = amp*ints(n-1).reduce((s,k) => s+(k ? 2 : 1)*count(k)*Math.cos(k*theta), 0)/volume(n);
    const angle = d*theta, deg = Math.round(Math.atan2(Math.sin(angle),Math.cos(angle))*180/Math.PI);
    set("handSites", n);
    set("handLag", d > 0 ? "+"+d : d);
    set("handStat", `Lag probability · ${count(d)}/${volume(n)} or ${pct(count(d)/volume(n))}`);
    const resolved = amp === 1 ? "Above the separable ceiling." : "At the separable ceiling.";
    const residual = Math.abs(avg)<.0005 ? "0.000" : avg.toFixed(3);
    set("handNote", `Known lag · ${deg}°, contrast ${amp.toFixed(1)}. ${resolved} Ignoring lag gives ${residual} on the real axis.`);
    function phasor(value, radians, cls, width) {
      if (Math.abs(value)<.10) {
        return `<circle cx="${160+value*111}" cy="141" r="4" fill="currentColor" class="${cls}"/>`;
      }
      return arrow(160,141,value < 0 ? 180 : -radians*180/Math.PI,111*Math.abs(value),cls,width);
    }
    get("handPlot").innerHTML = `<title id="handDesc">${deg} degrees, fringe ${amp}, unresolved ${residual}</title>
      <circle cx="160" cy="141" r="111" fill="#fcfcf6" stroke="#a4c3b6"/>
      <circle cx="160" cy="141" r="55.5" fill="none" stroke="#8b9e9a" stroke-dasharray="4 4"/>
      <path class="lab-track" d="M49 141H271M160 30V252"/>
      <text class="lab-index" x="292" y="146">1</text><text class="lab-index" x="28" y="146">−1</text>
      <text class="lab-index" x="160" y="18">i</text><text class="lab-index" x="160" y="274">−i</text>
      ${phasor(amp,angle,"clock-solid",6)}${phasor(avg,0,"clock-warm",3)}
      <circle cx="160" cy="141" r="2.5" fill="#264a4b"/>`;
  }
  each('[data-pane="hands"] input,[data-pane="hands"] select', el => el.oninput = hands);
  hands();

  // Traverse the actual orbits, including the second one for q=4.
  // The prepared amplitude is constant across all 16 records at a given pair.
  const step = get("hiddenStep");
  const gcd = (a, b) => b ? gcd(b, a%b) : a;
  function hidden() {
    const q = +get("hiddenCount").value, prep = get("hiddenMode").value;
    const g = gcd(6, q), L = 6*q/g;
    step.max = L-1;
    const k = +step.value;
    const modes = ints(g).map(a => ints(L).map(j => {
      const t = j%6, c = (j+a)%q;
      const angle = prep === "winding" ? 2*Math.PI*j/L : 0;
      const r = prep === "tilt" ? Math.min(t, 6-t) : 1;
      return {t, c, angle, r, x:r*Math.cos(angle), y:r*Math.sin(angle)};
    }));
    const rows = modes.flat();
    let total = 0, hits = 0, overlap = 0, kinetic = 0;
    for (const wave of modes) {
      let real = 0, imag = 0;
      wave.forEach(({t,r,x,y}, j) => {
        real += x;
        imag += y;
        const b = wave[(j+1)%L];
        kinetic += (x-b.x)**2 + (y-b.y)**2;
        total += r*r;
        // Nonblank records have two arm lengths adding to at most four.
        // An arm must pass through 0 and continue another three steps.
        for (let left=0; left<=4; left++) for (let right=0; right+left<=4; right++) {
          if (left >= t+3 || right >= (6-t)%6+3) hits += r*r;
        }
      });
      overlap += (real**2 + imag**2)/L;
    }
    const hit = hits/(2*volume(6)*total), energy = kinetic/(volume(6)*total);
    const a = modes[0][k], b = modes[0][(k+1)%L];
    const move = `(${a.t}, ${a.c}) → (${b.t}, ${b.c})`;
    const gap = 4*Math.sin(Math.PI/L)**2;
    const info = `${g === 1 ? "One cycle" : "Two cycles"} of length ${L}.`;
    set("slideLabel", `${k+1} / ${L}`);
    set("slideNote", `${move}. ${info} Both indices advance by one.`);
    set("hiddenRead", `Joint hit · 1/${Math.round(1/hit)} or ${pct(hit)}`);
    set("hiddenState", `Ground-space probability · ${pct(overlap/total < 1e-14 ? 0 : overlap/total)}. Excess energy · ${energy.toFixed(6)}.`);
    const explanation = {
      winding:"The phases add to zero on every cycle. This wave is orthogonal to all ground states, yet even interference tests on the inputs and records see no change.",
      flat:"Each pair has equal amplitude. Every ground wave gives the same input and record statistics, even with two independent cycles.",
      tilt:"Moving weight away from site 0 removes most successful paths. This change is visible without measuring any bond color."
    };
    set("hiddenExplain", explanation[prep] + ` Gap bounds · ${(gap/(16*(1+6*gap))).toFixed(6)} to ${(gap/16).toFixed(6)}.`);
    const col = i => 68+i*44, row = i => 63+i*(q === 7 ? 37 : 45);
    const label = (x,y,s) => `<text class="lab-index" x="${x}" y="${y}">${s}</text>`;
    const grid = rows.map(site => {
      const {t,c,angle,r} = site, radius = 15*r/(prep === "tilt" ? 3 : 1);
      const active = site === a || site === b;
      return `<g transform="translate(${col(t)} ${row(c)})">
        <rect x="-18" y="-18" width="36" height="36" rx="8" fill="${active ? '#fce9d7' : '#e5eee7'}" stroke="${active ? '#ad5225' : 'none'}" stroke-width="${site === a ? 2.5 : 1.3}"/>
        ${r ? `<circle r="${radius}" fill="${active ? '#e6ad84' : '#a5d3c2'}"/>
        <g transform="rotate(${-angle*180/Math.PI})"><path d="M0 0H${radius-1}" stroke="#103e39" stroke-width="2.2"/>
        <circle cx="${radius-1}" r="2.5" fill="#103e39"/></g>` : `<circle r="2" fill="#859c93"/>`}
      </g>`;
    }).join("");
    const gridPlot = get("phaseGrid");
    gridPlot.setAttribute("viewBox", `0 0 320 ${row(q-1)+25}`);
    gridPlot.innerHTML = `<title id="hiddenDesc">${info} Slide ${move}. ${explanation[prep]}</title>
      ${label(178,15,"Wall position")}${sites.map(i => label(col(i),36,i)).join("")}
      <g transform="translate(14 ${row((q-1)/2)}) rotate(-90)">${label(0,0,"Bond color")}</g>
      ${ints(q).map(i => label(33,row(i)+5,i)).join("")}${grid}`;
  }
  each('[data-pane="hidden"] select', el => el.onchange = hidden);
  step.oninput = hidden;
  hidden();
  // Each point is a new four-setting experiment with one fixed preparation.
  // The curve varies the fraction of untouched trials between experiments.
  let bellTest = "order";

  // The height is zero at the blank, then increases by 1/k. At level
  // k there are k possible records. Exactly one misses the chosen partner.
  function lowEnergy(n, B) {
    let h = 1, J = 0, missed = 0, tv = 1/B;
    const squares = [];
    for (let k=1; k<n; k++) {
      if (k > 1) h += 1/(k-1);
      J += k*h*h;
      missed += h*h;
      squares.push(h*h);
    }
    squares.forEach((x, j) => { tv += (j+1)*Math.abs(x/J-1/B); });
    return {energy:(2*h-1)/J, tv:tv/2, exchange:1-missed/J};
  }

  function localBell(n, b, tuned) {
    const K = n-2, R = (K+5)/3, B = volume(n);
    // Compute the Bell excess separately, including very small positive
    // values near the cutoff. d and s are the two signed sines on side A.
    let a = 1, d = 0, c = Math.min(1, n/(2*K)), s = Math.sqrt(1-c*c);
    if (n === 4) [a,d,c,s] = [24/25,-7/25,4/5,3/5];
    const gain = () => (K*b-2)*s*s - 2*K*b*d*s - K*(b+R)*d*d -
      2*(1-c)**2 - K*(a-c)**2 - K*(K-1)/3*(1-a)**2;
    if (tuned) {
      // The constructive threshold test and the one-angle optimum.
      // Use the better of these and the original calibration.
      const original = {a,d,c,s,gain:gain()};
      const slope = b/(b+R);
      s = Math.sqrt(Math.max(0, (K*b*(1+slope)-2)/(2*(K+5))));
      d = -slope*s;
      a = Math.sqrt(1-d*d);
      c = Math.sqrt(1-s*s);
      const trial = {a,d,c,s,gain:gain()};
      a = 1;
      d = 0;
      c = Math.min(1, (1+2/K)/(1+b));
      s = Math.sqrt(1-c*c);
      const best = [original,trial,{a,d,c,s,gain:gain()}].sort((x,y) => y.gain-x.gain)[0];
      ({a,d,c,s} = best);
    }
    return {value:2+(n-1)/(n*B)*gain(), first:Math.atan2(d,a), second:Math.atan2(s,c)};
  }

  function bell() {
    const order = bellTest === "order", trial = bellTest === "trial";
    const local = bellTest === "neighbors", all = get("bellCopy").value === "full";
    const size = get("bellSize"), keep = +get("bellKeep").value/100;
    // Only the fixed-bond item includes the three-site negative control.
    const prior = +size.value;
    size.min = local ? 3 : 4;
    size.step = local ? 1 : 2;
    size.value = local ? prior : Math.ceil(prior/2)*2;
    const n = +size.value;
    set("bellRing", local ? "Ring size" : "Even ring");
    get("bellSettings").hidden = trial;
    get("trialData").hidden = !trial;
    const tuned = !trial && get("bellAxis").value === "tuned";
    const B = volume(n), Z = 1-2/B, X = 1-n/B;
    const p = (n-1)*(n-2)/(6*B), r = p*(n-3)/n;
    const profile = trial && lowEnergy(n, B);
    function predicted(b) {
      if (local) return localBell(n, b, tuned).value;
      if (trial) return Math.SQRT2*(1+b*profile.exchange);
      if (order) return tuned ? 2*Math.hypot(Z,b*X) : Math.SQRT2*(Z+b*X);
      const v = all ? b : 1;
      const term = tuned ? Math.hypot(p,v*r) : (p*p+v*r*r)/Math.hypot(p,r);
      return 2*(1-p-(1-v)*(p-r)+term);
    }
    let lo = 0, hi = 1;
    if (local && tuned) {
      const K = n-2, R = (K+5)/3, t = K*R-2;
      hi = 4*R/(Math.sqrt(t*t+16*K*R)+t);
    } else {
      for (let k=0; k<50; k++) {
        const mid = (lo+hi)/2;
        if (predicted(mid)>2) hi = mid;
        else lo = mid;
      }
    }
    const value = predicted(keep), delta = value-2;
    const label = Math.abs(delta)>0 && Math.abs(delta)<.000005 ?
      `2 ${delta>0 ? "+" : "−"} ${Math.abs(delta).toExponential(2)}` : value.toFixed(5);
    const who = {
      order:"One lab controls even sites, the other odd sites, including their incoming colors. A joint exchange reverses one recorded arrow. Neither lab needs a data bit.",
      neighbors:"Only clocks 0 and 1 are measured, each with its incoming color. A root and the neighbor that read it can exchange their roles. No other site is touched.",
      trial:"Use the alternating labs on a low-energy trial state. The environment learns just one bit in the copied trials, which lab holds the wall. The energy and all snapshot probabilities stay fixed.",
      payload:"Two adjacent labs measure an output bit and its copy. Flipping both preserves the direction of every arrow. The other clocks are untouched."
    };
    set("bellWho", who[bellTest]);
    set("bellN", n+" sites");
    set("bellPct", Math.round(100*keep)+"%");
    set("bellRead", `Score ${label} · ${delta > 0 ? "Above" : delta === 0 ? "At" : "Below"} 2`);
    set("bellThreshold", predicted(0)>2 ? "Above 2 even when every arrow is copied." :
      predicted(1)<=2 ? "These settings never exceed 2 at this size." :
      `Above 2 for more than ${(100*hi).toFixed(2)}% untouched (rounded).`);
    let info, note = "A stationary ground state. Retuning maximizes the score within this measurement family.";
    if (local) {
      const {first,second} = localBell(n, keep, tuned);
      const degrees = angle => (angle*180/Math.PI).toFixed(2)+"°";
      info = `Clock 0 uses ${degrees(first)} and ${degrees(second)}. Clock 1 uses the opposite angles in its own basis. Copying just the arrows suffices to erase the exchange.`;
      note = "The graph magnifies scores around 2. Retuning takes the best of three explicit choices. This reaches the exact cutoff for the two-angle family. The maximum at each visibility may be higher.";
    } else if (trial) {
      set("trialEnergy", profile.energy.toFixed(6));
      set("trialTV", pct(profile.tv));
      info = `The sign correlation is 1. The exchange correlation is ${(keep*profile.exchange).toFixed(4)}. Copying the side of the wall suppresses exactly this second term.`;
      note = "Both preparations have zero amplitude on the empty ring. Distance is total variation from uniform ground snapshots. Energy is above the minimum, in model units. The axes are fixed.";
    } else if (order) {
      info = `Sign correlation ${Z.toFixed(4)}. Exchange correlation ${(keep*X).toFixed(4)}. Copying just the arrows destroys the exchange in those trials. Copying everything has the same effect.`;
    } else {
      info = all ? "Copying the values destroys two contributions. Even a bit with no copy at its neighbor can lose interference." :
        "The score stays flat. This experiment can detect a quantum bit even when every arrow has been copied. Switch to Full record to let the values leak too.";
    }
    set("bellWhy", info + ` Score with every trial copied · ${predicted(0).toFixed(5)}. With no copies · ${predicted(1).toFixed(5)}.`);
    set("bellNote", note);
    each("[data-bell]", el => el.setAttribute("aria-pressed", el.dataset.bell === bellTest));
    each("[data-keep]", el => el.setAttribute("aria-pressed", el.dataset.keep === get("bellKeep").value));

    const ticks = local ? [1.85,1.9,1.95,2,2.05] : [1,1.5,2,2.5,3];
    const x = t => 44+248*t, y = s => 230-184*(s-ticks[0])/(ticks[4]-ticks[0]);
    const trace = ints(101).map(i => `${i?"L":"M"}${x(i/100)} ${y(predicted(i/100))}`).join("");
    const text = (a,d,s) => `<text class="lab-index" x="${a}" y="${d}">${s}</text>`;
    get("bellChart").innerHTML = `<title id="bellDesc">Predicted Bell score ${label} at ${Math.round(100*keep)}% untouched. ${info}</title>
      ${text(168,20,local ? "Bell score · detail" : "Bell score")}
      <rect class="bell-window" x="44" y="46" width="248" height="${y(2)-46}" fill="#deeee4" rx="4"/>
      ${ticks.map(s => text(21,y(s)+5,s)+`<path class="${s===2?"bell-rule":"lab-track"}" d="M44 ${y(s)}h248"/>`).join("")}
      ${[0,.25,.5,.75,1].map(b => text(x(b),251,100*b+"%")).join("")}
      ${text(168,278,"Untouched trials")}
      <path class="bell-curve" d="${trace}"/>
      <path class="bell-hover" d="M${x(keep)} ${y(value)}V230"/>
      <circle cx="${x(keep)}" cy="${y(value)}" r="6.5" fill="var(--sea)" stroke="white" stroke-width="2"/>`;
  }
  each("[data-bell]", el => el.onclick = () => {
    bellTest = el.dataset.bell;
    bell();
    history.replaceState(null, "", "#time?lab=bell&test="+bellTest);
  });
  each("[data-keep]", el => el.onclick = () => { get("bellKeep").value = el.dataset.keep; bell(); });
  each('[data-pane="bell"] select', el => el.onchange = bell);
  each('[data-pane="bell"] input', el => el.oninput = bell);
  bell();

  // Keep the wall index even when no clock has written. In each of the
  // 96 pictures a single flip leaves the legal subspace. The joint flip
  // of the two rows RL or TR has an equally weighted partner.
  function observerMeans(k, l) {
    function diagonal(side, question, row) {
      const sign = side ? -1 : 1, c = question ? .75 : 1;
      if (row === "R") return sign*c;
      if (row === (side ? "L" : "T")) return -sign*c;
      return (row === "D" && !question) ? -sign : sign;
    }
    const inputs = sites.map(() => 0);
    let x = 0, y = 0, z = 0, total = 0;
    for (const first of sites) for (const count of sites) for (const at of ints(count || 1)) {
      const {y:values, edges} = writeBits(inputs, first, count, at);
      const row = i => values[i] === null ? "D" : edges[prev(i)] === 1 ? "L" :
        edges[i] === -1 ? "T" : "R";
      const a = diagonal(0, k, row(0)), b = diagonal(1, l, row(1));
      x += a;
      y += b;
      z += a*b;
      if (k && l && ["RL","TR"].includes(row(0)+row(1))) z -= 7/16;
      total++;
    }
    return [x/total, y/total, z/total];
  }
  const pairs = ["00","01","10","11"];
  const means = pairs.map(ij => observerMeans(+ij[0], +ij[1]));
  let ask = "11", force = "read";
  function memory() {
    each("[data-ask]", b => b.setAttribute("aria-pressed", ask === b.dataset.ask));
    each("[data-force]", b => b.setAttribute("aria-pressed", force === b.dataset.force));
    const eta = +get("memoryEta").value/1000;
    const [x, y, z] = means[pairs.indexOf(ask)];
    const score = eta*eta*means.reduce((acc, v, j) => acc+(j === 3 ? -1 : 1)*v[2], 0);
    function cell(a, b) {
      if (!a && !b) return (1-eta)**2;
      if (!a || !b) return (1-eta)*eta*(1+a*x+b*y)/2;
      return eta*eta*(1+a*x+b*y+a*b*z)/4;
    }
    const signs = [0, 1, -1], names = ["Blank", "+", "−"];
    get("answerCells").innerHTML = signs.map((a,i) =>
      `<tr><th scope="row">${names[i]}</th>` + signs.map(b => {
        const p = Math.max(0, cell(a,b));
        const label = p === 0 ? "0%" : p < .00001 ? "&lt;0.001%" :
          (100*p).toFixed(p < .01 ? 3 : 2) + "%";
        return `<td data-p="${p}" style="--mass:${Math.sqrt(p)}">${label}</td>`;
      }).join("") + "</tr>").join("");
    const fixes = force === "read" ? 0 : force === "both" ? 2 : 1;
    set("answerCaption", "Answers given questions " + ask);
    set("memoryPair", 25*2**fixes + "%");
    set("memoryEnergy", String(fixes/2));
    set("memoryPct", (100*eta).toFixed(1)+"%");
    set("memoryRead", "Bell score · " + score.toFixed(6));
    set("memoryStat", (score > 2 ? "Above" : "Within") +
      " the classical bound of 2. Both reply in " + pct(eta*eta) + " of trials.");
    const intro = !fixes ? "Read both fair settings. One trial in four has this pair." :
      fixes === 1 ? "Fix " + force.toUpperCase() + " locally. The other setting remains fair." :
      "Fix both settings. Every trial now has this pair of questions.";
    set("memoryNote", intro+" The correlation for "+ask+" is "+(eta*eta*z).toFixed(5)+
      ". Excess energy is measured with the original fair fields held fixed.");
  }
  each("[data-ask]", b => b.onclick = () => { ask = b.dataset.ask; memory(); });
  each("[data-force]", b => b.onclick = () => { force = b.dataset.force; memory(); });
  each("[data-eta]", b => b.onclick = () => { get("memoryEta").value = b.dataset.eta; memory(); });
  get("memoryEta").oninput = memory;
  memory();

  function budget() {
    const shared = get("biasShared").checked;
    const [x,y] = ["biasA","biasB"].map(id => {
      const control = get(id);
      control.disabled = shared;
      if (shared) control.value = 50;
      set(id+"Pct", control.value+"%");
      return +control.value/100;
    });
    const p = shared ? [.5,0,0,.5] : [(1-x)*(1-y), (1-x)*y, x*(1-y), x*y];
    const v = p.map(Math.sqrt);
    const fee = [[0,1],[0,2],[1,3],[2,3]].reduce((s,[a,b]) => s+(v[a]-v[b])**2/2,0);
    set("biasCost", "Minimum excess · "+fee.toFixed(5));
    set("biasLaw", pairs.map((kl,j) => kl+"  "+pct(p[j])).join("  ·  "));
  }
  each("#memoryBudget input", el => el.oninput = budget);
  budget();
  // A shape is either blank or (clockwise length, counterclockwise length).
  // Solve the shifted shape Laplacian for its unit positive eigenvector.
  // The sum rule recovers the small spacing without subtracting eigenvalues.
  const twinCache = new Map();
  function twinProfile(n) {
    if (twinCache.has(n)) return twinCache.get(n);
    const B = 1 + n*(n-1)/2;
    const r = 4*Math.sin(Math.PI/n)**2;
    const id = (a,b) => 1 + a*(n-1) - a*(a-1)/2 + b;
    const adj = ints(B).map(() => []);
    function link(i,j) { adj[i].push(j); adj[j].push(i); }
    link(0,1);
    for (let a = 0; a < n-2; ++a) {
      for (let b = 0; a+b < n-2; ++b) {
        link(id(a,b),id(a+1,b));
        link(id(a,b),id(a,b+1));
      }
    }
    let v = adj.map(() => 1/Math.sqrt(B)), next = v.slice();
    for (let k=0; ; ++k) {
      let norm=0;
      for (let i=0; i<B; ++i) {
        let y = (9-adj[i].length-(i ? 0 : r))*v[i];
        for (const j of adj[i]) y += v[j];
        next[i] = y;
        norm += y*y;
      }
      norm = Math.sqrt(norm);
      let diff=0;
      for (let i=0; i<B; ++i) {
        next[i] /= norm;
        diff = Math.max(diff,Math.abs(next[i]-v[i]));
      }
      [v,next] = [next,v];
      if (diff < 1e-15) break;
      if (k > 20000) throw new Error("Clock profile did not converge");
    }
    const sum = v.reduce((a,b) => a+b,0);
    const delta = r*v[0]/sum, V = sum/Math.sqrt(B);
    // In a copied row, off-diagonal links add the degree to the second moment.
    const copy = Math.sqrt(v.reduce((s,x,i) => {
      const d = adj[i].length + (i ? 0 : 2);
      return s + (((d-delta)**2+d)*x*x + (d*d+d)/B)/2;
    },0));
    const info = {delta,V,copy,step:2*Math.PI/(n*delta),current:v[0]**2*Math.sin(2*Math.PI/n)};
    twinCache.set(n,info);
    return info;
  }
  function twinDials(n,t,forward,wall,contrast,tuned) {
    const w = 2*Math.PI/n;
    function dial(cx,sign,on,title,color) {
      const turn = (sign*t+n)%n;
      const deg = Math.round(360*(turn>n/2 ? turn-n : turn)/n);
      const label = !on ? "No signal" : (deg>0 ? "+" : "")+deg+"°";
      const ticks = ints(n).map(i => `<circle cx="${cx+51*Math.sin(i*w)}" cy="${83-51*Math.cos(i*w)}"
        r="${i===0?4:2.4}" fill="${i===0 ? '#546861' : '#99afa6'}"/>`).join("");
      const pointer = on ? `<g transform="translate(${cx} 83) rotate(${turn*360/n})">
        <path d="M0 0V-37" stroke="${color}" stroke-width="3.5" stroke-linecap="round"/>
        <path d="M0 -48L-6 -33H6Z" fill="${color}"/><circle r="5" fill="${color}"/></g>` : "";
      return `<text class="twin-label" x="${cx}" y="17">${title}</text>
        <circle cx="${cx}" cy="83" r="51" fill="#fffef9" stroke="#b7ccc2"/>
        ${ticks}${pointer}<text class="twin-flag" x="${cx}" y="160">${label}</text>`;
    }
    const probs=ints(n).map(j => (1+contrast*Math.cos((t-j)*w))/n);
    const bar = 306/n;
    const bars=probs.map((p,j) => {
      const height = 48*n*p;
      return `<g data-answer="${j}" data-prob="${p}"><title>B reads ${j} · ${(p*100).toFixed(7)}%</title>
        <rect x="${15+(j+.1)*bar}" y="${294-height}" width="${.8*bar}" height="${height}"
          fill="${j===t?'#0c5957':'#91beb1'}" rx="3"/>
        <text x="${15+(j+.5)*bar}" y="315">${j}</text></g>`;
    }).join("");
    get("twinChart").innerHTML = `<title id="twinDesc">Two transition phases and the probability of each answer on B given A reads ${t}. ${probs.map((x,i)=>i+" at "+(x*100).toFixed(6)+"%").join(", ")}</title>
      ${dial(83,1,forward>0 && (!tuned || forward>=.5),"Forward mode","#0c5957")}
      ${dial(253,wall?-1:1,forward<1 && (!tuned || forward<.5),"Reverse mode","#ab542e")}
      <text class="twin-label" x="168" y="189">Ring B when A reads ${t}</text>
      ${bars}<path d="M15 246H321" stroke="#774020" stroke-width="1.5" stroke-dasharray="4 4"/>`;
  }
  let meter = "wall";
  function twins() {
    const n = +get("twinN").value, p = +get("twinP").value/100;
    const menu = get("twinA");
    if (menu.length !== n) choices(menu,n,menu.length ? +menu.value : 1);
    const t=+menu.value;
    const {V,delta,copy,step,current}=twinProfile(n);
    const wall=meter==="wall", local=meter==="local", tuned=meter==="matched";
    const best=Math.max(p, 1-p);
    const contrast=wall ? V**2 : local ? (delta*V/(n*(delta+2)))**2 : tuned ? best : .5;
    const ok=!wall || p===0 || p===1;
    const reverse=wall && p===0;
    const j=(2*p-1)*current;
    const error=p*(1-p)*V*Math.abs(Math.sin(2*Math.PI*t/n));
    each("[data-meter]",b=>b.setAttribute("aria-pressed",b.dataset.meter===meter));
    each("[data-forward]",b=>b.setAttribute("aria-pressed",+b.dataset.forward===Math.round(100*p)));
    set("twinPercent",Math.round(p*100)+"%");
    twinDials(n,t,p,wall,contrast,tuned);
    get("twinStatus").dataset.pass=ok?"yes":"no";
    set("twinPass",ok ? "One orbit · "+(reverse?"reverse":"forward") : "No common orbit");
    set("twinWhy",ok ? (tuned ? "Only the "+(p>=.5?"forward":"reverse")+" mode carries a phase." :
      p===1 || p===0 ? "Only one transition is present." :
      "Both transitions turn together.")+" Every reading fits B’s original equation."
      : error<1e-12 ? "The phases agree here. Try reading 1. The full set cannot fit one evolution."
      : "The transitions turn in opposite directions. The combined error here and at label 0 is at least "+error.toPrecision(4)+".");
    set("twinCaption",tuned ? "The selected phase relative to label 0" :
      p===0 || p===1 ? "One populated transition" :
      "The two phases relative to label 0");
    set("twinVisibility",contrast<.001 ? (contrast*1e6).toPrecision(4)+" ppm" : pct(contrast));
    set("twinAgree",((1+contrast)*100/n).toFixed(local ? 7 : 3)+"%");
    set("twinMax",((1+best)*100/n).toFixed(3)+"%.");
    set("twinCompare", contrast>best+1e-12 ?
      "The wall readings agree too often to come from one orbit for this source." :
      !ok ? "The guessing test is inconclusive here. The phases still rule out one orbit." :
      Math.abs(contrast-best)<1e-12 ? "This readout attains the bound." :
      "The tuned measurement can do better.");
    set("twinCurrent",j===0 ? "0" : j.toFixed(7));
    set("twinStep",ok ? step.toFixed(4) : "No fit");
    set("twinNote",wall ?
      "Read the position of a single broken color rule. Try switching from forward to an equal mix. The probabilities stay identical, even as the phase test changes."
      : local ? "Each detector uses one wall flag and its two incident currents. Contrast is measured in parts per million. It falls as 1/n¹⁰ for this design."
      : tuned ? "Compare the reference with the more probable winding on both rings. Ties select forward. Other trials still count. The choice uses the mixture, without knowing the direction on any trial."
      : "Read both windings equally across each ring. The same measurement works for every mixture. Its phase convention sets the label direction.");
    set("twinDelta",delta.toPrecision(7));
    set("twinW",(p*V).toFixed(7));
    set("twinFloor",(delta*p*V/2).toFixed(8));
    set("twinCopy",copy.toFixed(6));
    set("twinWitness","The shared preparation has zero RMS error at total energy 2 + δ. "+
      (p>0 ? "No separable quantum source can match both measurements." :
      "The forward test is blind to the pure reverse preparation. Use the conjugate test to detect it."));
  }
  get("twinN").replaceChildren(...ints(10).map(i=>new Option(String(i+3),String(i+3))));
  get("twinN").value = 6;
  each("#twinN, #twinA, #twinP",el=>el.oninput=twins);
  each("[data-forward]",b=>b.onclick=()=>{ get("twinP").value=b.dataset.forward; twins(); });
  each("[data-meter]",b=>b.onclick=()=>{
    meter=b.dataset.meter;
    history.replaceState(null,"","#time?lab=twins&test="+meter);
    twins();
  });
  twins();

  // Each label on one side has the same prior. Cell area is fixed.
  // Color represents the conditional probability, not amplitude.
  let source = "shared";
  function bankTable(d, first, lag, b) {
    const size=264/d, x=58, y=58, hit=(first-lag+d)%d;
    const number = (val,left,top,cls="") =>
      `<text x="${left}" y="${top}" class="${cls}">${val}</text>`;
    const grid=ints(d).map(i => {
      const half=(i+.5)*size;
      const cells=ints(d).map(j => {
        const p=((i-j+d)%d===lag?b:0)+(1-b)/d;
        const value=pct(p);
        return `<rect x="${x+j*size+1}" y="${y+i*size+1}" data-cell="${i}-${j}" data-prob="${p}"
          width="${size-2}" height="${size-2}" rx="3" fill="#0c5957" opacity="${.055+.945*p}">
          <title>Given A = ${i}, B = ${j} with probability ${value}</title></rect>`;
      }).join("");
      return number(i,x+half,y-10,i===hit && b>0 ? "bank-selected" : "")+
        number(i,x-14,y+half+5,i===first ? "bank-selected" : "")+cells;
    }).join("");
    const target=b ? `B reads ${hit} with probability ${pct(b+(1-b)/d)}.` :
      "All answers on B are equally likely.";
    get("bankTable").innerHTML=`<title id="bankDesc">B given A. Selected row ${first}. ${target}</title>
      ${number("Bank B",x+132,20,"bank-axis")}
      <g transform="translate(17 190) rotate(-90)">${number("Bank A",0,0,"bank-axis")}</g>
      ${grid}<rect x="${x-3}" y="${y+first*size-.5}" width="270" height="${size+1}"
        rx="4" fill="none" stroke="#ae502b" stroke-width="2" pointer-events="none"/>`;
    set("bankCaption","A reads "+first+". "+target);
  }

  function bankPairs(d) {
    const width=138/(d-1), h=150/d, r=Math.min(5.8,width*.385,h*.385);
    const pairs=ints(d).map(k => {
      const y=26+(k+.5)*h;
      return ints(d-1).map(i => {
        const x=14+width*(i+.5);
        return `<circle cx="${x}" cy="${y}" r="${r}" fill="${i<k?'#cbdad4':'#0c5957'}"/>
          <circle cx="${x+174}" cy="${y}" r="${r}" fill="${i<k?'#ad5431':'#cbdad4'}"/>`;
      }).join("");
    }).join("");
    get("bankPairs").innerHTML=`<title id="pairsDesc">${d} complementary counts, with 0 to ${d-1} excitations in bank B</title>
      <text x="83" y="17">Bank A</text><text x="257" y="17">Bank B</text>
      <path d="M170 24V176" stroke="#bacbc4"/>${pairs}`;
  }

  function banks() {
    const d=+get("bankD").value, a=get("bankA"), lag=get("bankLag");
    if (a.length!==d) {
      choices(lag,d,lag.length ? +lag.value : 0);
      choices(a,d,a.length ? +a.value : 1);
    }
    const energy=source==="energy", time=source==="time";
    const b=energy ? +get("bankB").value/100 : 1;
    const hit=b+(1-b)/d, accept=time ? 1/d : hit;
    const {delta}=twinProfile(6);
    each("[data-bank]", button=>button.setAttribute("aria-pressed",button.dataset.bank===source));
    get("bankMix").hidden=!energy;
    set("bankPct",Math.round(100*b)+"%");
    bankTable(d,+a.value,+lag.value,b);
    bankPairs(d);
    set("bankAnswer",time ? "Same readings, different state" : b===1 ? "Exact ticks at one total energy" :
      b>0 ? "Some coherence remains" : "Energy fixed, timing lost");
    set("bankReason",time ? "Each trial has a matching pair of time states for the chosen offset. The joint test detects the missing coherence." :
      b===1 ? "The readings differ by the selected offset in every trial." :
      b>0 ? "A fraction of trials lose the phase between counts. Those answers contribute a uniform background." :
      "Each trial still has the same total energy. Neither bank tells you the time on the other.");
    set("bankMechanism",time ? "Discard the result of measuring A’s time. This leaves a separable lottery of correlated answers." :
      energy ? "Record the number of excited rings and forget the result. The slider sets how often this step is skipped." :
      "Share "+(d-1)+(d===2?" excitation":" excitations")+" between the banks. The phases of the "+d+" possibilities encode the offset.");
    set("bankSize",d-1);
    set("bankStep",(2*Math.PI/(d*delta)).toFixed(4));
    set("bankHit",pct(hit));
    set("bankTest",pct(accept));
    set("bankComparison","Any separable source passes at most "+pct(1/d)+" of the time. "+
      (accept>1/d+1e-12 ? "This preparation exceeds that limit." : "This preparation reaches that limit."));
    set("bankLevels","Each column within a bank is one ring. For "+d+" ticks, each bank needs at least "+(d-1)+
      (d===2?" ring":" rings")+" when the rings use the same two energies. The next smaller bank can correctly identify at most "+
      pct((d-1)/d)+" of uniformly sampled labels.");
  }
  get("bankD").replaceChildren(...ints(11).map(i=>new Option(String(i+2),String(i+2))));
  get("bankD").value=6;
  each("#bankD, #bankA, #bankLag, #bankB",el=>el.oninput=banks);
  each("[data-bank]",button=>button.onclick=()=>{
    source=button.dataset.bank;
    if (source==="energy") get("bankB").value=0;
    history.replaceState(null,"","#time?lab=register&test="+source);
    banks();
  });
  banks();

  function selection() {
    const d=+get("selectionD").value, a=+get("selectionA").value/100, e=+get("selectionE").value/100;
    const r=4*Math.sin(Math.PI/(2*d))**2;
    const hole=a-1, wave=a*r, gap=Math.min(hole,wave);
    const pass=gap>0 ? Math.max(0,1-e/gap) : 0;
    set("selectionTicks",d);
    set("selectionCoupling",a.toFixed(2));
    set("selectionExcess",e.toFixed(2));
    set("selectionHole",hole.toFixed(4));
    set("selectionWave",wave.toFixed(4));
    set("selectionGap",gap<0 ? "—" : gap.toFixed(4));
    set("selectionPass",gap<=0 ? "—" : (Math.floor(pass*10000)/100).toFixed(2)+"%");
    const tie=Math.abs(wave-hole)<1e-10;
    set("selectionAnswer",a<1 ? "Vacancies win" : a===1 ? "Many states tie" : tie ?
      "Two errors tie" : hole<wave ? "The cheapest error is a vacancy" : "The cheapest error is a wave");
    set("selectionReason",a<1 ? "Leaving a pair unexcited saves more than it costs. The synchronized clock sits above the minimum." :
      a===1 ? "At least "+d+" orthogonal states share the lowest energy. The coupling must exceed the ring spacing to select just the clock." :
      "The clock is the unique ground state. "+(tie ? "Losing an excitation costs as much as a drift in amplitude." :
      hole<wave ? "One missing excitation costs less than shifting weight across the counts." :
      "A gentle drift in amplitudes costs less than a missing excitation."));
    set("selectionCertificate",gap<=0 ? "The minimum alone cannot certify this clock." :
      "With six sites and four colors, the gap is "+(gap*twinProfile(6).delta).toFixed(6)+". "+
      (pass>1/d+1e-12 ? "This energy already certifies entanglement. The minimum acceptance exceeds the separable ceiling of "+pct(1/d)+"." :
      "This energy bound alone cannot rule out a separable preparation. The separable ceiling is "+pct(1/d)+"."));
    const x=t=>44+91*(t-.5), y=z=>210-76*z;
    const crossing=r<1 ? Math.min(3.5,1/(1-r)) : 3.5;
    const waveEnd=Math.min(3.5,2.5/r);
    const grid=[-.5,0,1,2,2.5].map(z=>`<path d="M44 ${y(z)}H317" stroke="${z===0?'#6a8279':'#c6d4cc'}"/><text x="21" y="${y(z)+5}">${z}</text>`).join("");
    get("selectionChart").innerHTML=`<title id="selectionTitle">Energy relative to the clock. A vacancy costs ${hole.toFixed(4)} and the wave costs ${wave.toFixed(4)} spacings.</title>
      <text x="180" y="15">Energy relative to the clock / δ</text>
      <rect x="44" y="20" width="45.5" height="228" fill="#f9e5d8"/>
      ${grid}
      ${[.5,1,1.5,2,2.5,3,3.5].map(t=>`<text x="${x(t)}" y="268">${t}</text>`).join("")}
      <text x="180" y="300">Coupling a / δ</text>
      <g fill="none">
        <path stroke="#9f5a3f" stroke-dasharray="4 4" d="M${x(1)} 20V248"/>
        <path stroke="#a64c24" stroke-width="1.6" d="M44 248L317 20"/>
        <path stroke="#006860" stroke-width="1.6" d="M44 ${y(.5*r)}L${x(waveEnd)} ${y(r*waveEnd)}"/>
        <path stroke="#a64c24" stroke-width="4.5" d="M${x(1)} 210L${x(crossing)} ${y(crossing-1)}"/>
        ${crossing<3.5 ? `<path stroke="#006860" stroke-width="4.5" d="M${x(crossing)} ${y(crossing*r)}L317 ${y(3.5*r)}"/>` : ""}
        <path d="M${x(a)} 20V248" stroke="#294844" stroke-width="1.5"/>
      </g>
      <circle cx="${x(a)}" cy="${y(hole)}" r="6.4" fill="#a64c24" stroke="white" stroke-width="1.6"/>
      <path transform="translate(${x(a)},${y(Math.min(2.5,wave))})" d="${wave>2.5?'M0 -7L7 5H-7Z':'M0 -7L7 0L0 7L-7 0Z'}" fill="#006860" stroke="white" stroke-width="1.5"/>`;
  }
  each("#selectionD, #selectionA, #selectionE",el=>el.oninput=selection);
  selection();

  // t = 1/(1+λ). At t=0 only residue zero remains.
  function recordCurve(d,t) {
    let sum=1, norm=1, cost=0;
    for (let q=1;q<d;q++) {
      const c=q*(d-q), a=t/(t+(1-t)*c);
      sum+=a;
      norm+=a*a;
      cost+=c*a*a;
    }
    return {budget:Math.sqrt(6*cost/(norm*(d*d-1))), score:sum*sum/(norm*d)};
  }
  function copyMemory() {
    const d=+get("copyD").value, b=+get("copyBudget").value/100;
    const delta=twinProfile(6).delta, limit=delta*Math.sqrt((d*d-1)/6);
    const spacing=2*Math.PI/(d*delta);
    let lo=0, hi=1;
    for (let i=0;i<54;i++) {
      const m=(lo+hi)/2;
      if (recordCurve(d,m).budget<b) lo=m;
      else hi=m;
    }
    const best=recordCurve(d,b===0 || b===1 ? b : (lo+hi)/2).score;
    set("copyTicks",d);
    set("copyShare",Math.round(100*b)+"%");
    set("copyBlind",pct(1/d));
    set("copyBest",pct(best));
    set("copyNorm",(limit*b).toFixed(6));
    set("copyFull",limit.toFixed(6));
    set("copyAnswer",b===0 ? "No information" : b===1 ? "A perfect record" : pct(best)+" correct");
    set("copyReason",b===0 ? "The memory is independent of the two clocks. Every guess succeeds on one trial in "+d+"." :
      b===1 ? "A memory with "+d+" distinguishable states can now identify every common tick." :
      "Even the best measurement misses "+pct(1-best)+" of the ticks. The clocks themselves always agree.");
    set("copyScale","For six sites and four colors, one tick takes "+spacing.toFixed(4)+
      " inverse energy units. Multiplying this interval by the minimum strength for a perfect record gives "+
      (spacing*limit).toFixed(5)+". Changing the ring spacing leaves this product fixed.");
    const x=t=>46+270*t, y=t=>249-219*t;
    const ticks=[0,.25,.5,.75,1];
    const curve=ints(241).map(i=>{
      const point=recordCurve(d,i/240);
      return (i?"L":"M")+x(point.budget).toFixed(3)+" "+y(point.score).toFixed(3);
    }).join("");
    get("copyChart").innerHTML=`<title id="copyTitle">At ${Math.round(100*b)}% strength, the best prediction is ${pct(best)}. Chance is ${pct(1/d)}.</title>
      <text x="181" y="15">Correct predictions</text>
      ${ticks.map(t=>`<path d="M46 ${y(t)}H316" stroke="#c6d4cc"/>
        <text x="21" y="${y(t)+5}">${100*t}%</text><text x="${x(t)}" y="270">${100*t}%</text>`).join("")}
      <text x="181" y="300">Fraction of perfect record strength</text>
      <path d="${curve}V${y(1/d)}H46Z" fill="#007269" opacity=".09"/>
      <path d="M46 ${y(1/d)}H316" stroke="#a64c24" stroke-width="2" stroke-dasharray="5 4"/>
      <path d="M${x(b)} 249V${y(best)}H46" stroke="#294844" fill="none" stroke-width="1.4"/>
      <path d="${curve}" fill="none" stroke="#006860" stroke-width="4"/>
      <circle cx="${x(b)}" cy="${y(best)}" r="6.8" stroke="white" stroke-width="2" fill="#006860"/>`;
  }
  each("#copyD, #copyBudget",el=>el.oninput=copyMemory);
  copyMemory();

  // Use t = 1/(1+a). At t=0 the pair agrees perfectly.
  function threePoint(d,t) {
    const amplitudes=ints(d).map(q=>{
      const count=Math.max(q,d-q);
      return q===0 ? 1 : (t*count)/(d-count+t*count);
    });
    let mass=0, pair=0, sum=0;
    amplitudes.forEach((v,q)=>{
      mass+=d*v*v/Math.max(q,d-q);
      pair+=v*v;
      sum+=v;
    });
    return {pair:pair/mass, best:sum*sum/(d*mass), overlap:1/mass,
      amplitudes:amplitudes.map(v=>v/Math.sqrt(mass))};
  }
  function threeBanks() {
    const d=+get("tripleD").value, floor=+get("tripleFloor").value/1000;
    const start=threePoint(d,1);
    let lo=0, hi=1;
    for (let i=0;i<54;i++) {
      const mid=(lo+hi)/2;
      if (threePoint(d,mid).pair>floor) lo=mid;
      else hi=mid;
    }
    const flat=floor<=start.pair;
    const point=flat ? start : threePoint(d,floor===1 ? 0 : (lo+hi)/2);
    const bound=Math.max(0,1-d*(1-floor));
    set("tripleTicks",d);
    set("tripleReq",(100*floor).toFixed(1)+"%");
    set("tripleAgree",pct(point.pair));
    set("tripleBest",pct(point.best));
    set("tripleOverlap",pct(point.overlap));
    set("tripleBound",pct(bound<1e-12 ? 0 : bound));
    set("tripleAnswer",flat ? "The maximum stays flat" : floor===1 ? "The third clock is guessing" : "Tighter pairs leave less to share");
    set("tripleReason",flat ? "This state already reaches "+pct(start.pair)+" pair agreement. Lowering the requirement further gives the same result." :
      floor===1 ? "Even an arbitrary finite memory cannot beat "+pct(1/d)+" here." :
      "All three match in "+pct(point.best)+" of trials. The other trials include pairs that agree while the third clock differs.");
    set("tripleStory",d===6 && floor===.99 ?
      "Lean bounds this optimum between 30.946712% and 30.946713%. The curve uses numerical inversion." :
      "Without a pair requirement the maximum is "+pct(start.best)+". Replacing the third clock with an arbitrary finite memory cannot raise that score.");
    const x=t=>46+270*(t-.75)/.25, y=t=>249-219*t;
    const curve=ints(241).map(i=>{
      const s=threePoint(d,i/240);
      return (i?"L":"M")+x(s.pair).toFixed(3)+" "+y(s.best).toFixed(3);
    }).join("")+"L46 "+y(start.best);
    get("tripleChart").innerHTML=`<title id="tripleTitle">With ${pct(floor)} required, the best three-way score is ${pct(point.best)}. The plateau ends at ${pct(start.pair)}.</title>
      <text x="181" y="15">All three agree</text>
      ${[0,.25,.5,.75,1].map(t=>`<path d="M46 ${y(t)}H316" stroke="#c6d4cc"/>
        <text x="21" y="${y(t)+5}">${100*t}%</text>`).join("")}
      ${[75,80,85,90,95,100].map(t=>`<text x="${x(t/100)}" y="270">${t}%</text>`).join("")}
      <text x="181" y="300">Required pair agreement</text>
      <path d="${curve}V249H316Z" fill="#007269" opacity=".09"/>
      <path d="M${x(start.pair)} 30V249" stroke="#a64c24" stroke-width="2" stroke-dasharray="5 4"/>
      <path d="M${x(floor)} 249V${y(point.best)}H46" stroke="#294844" fill="none" stroke-width="1.4"/>
      <path d="${curve}" fill="none" stroke="#006860" stroke-width="4"/>
      <circle cx="${x(floor)}" cy="${y(point.best)}" r="6.8" stroke="white" stroke-width="2" fill="#006860"/>`;
    const m=d-1, total=m+Math.floor(m/2), side=24*(d+1);
    const weights=point.amplitudes.map((v,q)=>d*(v/Math.max(q,d-q))**2);
    const max=Math.max(...weights);
    let occupied=0, cells="";
    for(const a of ints(d)) {
      cells+=`<text x="10" y="${40+24*a}">${a}</text><text x="${36+24*a}" y="16">${a}</text>`;
      for(const b of ints(d)) {
        const k=total-a-b, q=(m-a-b+d)%d, w=k>=0&&k<d ? weights[q] : 0;
        if(w>0) occupied++;
        const opacity=w>0 ? .08+.92*Math.sqrt(w/max) : 0;
        cells+=`<g transform="translate(${24*(1+b)},${24*(1+a)})">
          <title>${a}, ${b}${w>0 ? ", "+k+" · weight "+pct(w) : " · no weight"}</title>
          <rect width="22" height="22" rx="3" fill="#dfe8e2"/>
          <rect width="22" height="22" rx="3" fill="#00635d" opacity="${opacity}"/>
          ${w>0 ? `<text x="11" y="16" style="fill:${opacity>.6?"white":"#092e2b"}">${k}</text>` : ""}
        </g>`;
      }
    }
    get("tripleMap").setAttribute("viewBox","0 0 "+side+" "+side);
    get("tripleMap").style.maxWidth=Math.min(320,side*1.65)+"px";
    const note=occupied+" ways to put "+total+" excitations in "+3*m+" rings";
    get("tripleMap").innerHTML=`<title id="tripleMapTitle">${note}</title>${cells}`;
    set("tripleCells",note+". Every occupied cell has the same energy.");
  }
  each("#tripleD, #tripleFloor",el=>el.oninput=threeBanks);
  each("[data-pair]",el=>el.onclick=()=>{
    get("tripleFloor").value=el.dataset.pair;
    threeBanks();
  });
  threeBanks();

  // Report either the pointer m = x-y or the recovered input m+y.
  function offsetExperiment() {
    const d=+get("offsetD").value, bias=+get("offsetB").value/100;
    const read=get("offsetRead").checked;
    const X=get("offsetX"), Y=get("offsetY");
    if (X.length!==d) {
      choices(X,d,X.length ? +X.value : 4);
      choices(Y,d,Y.length ? +Y.value : 1);
    }
    const x=+X.value, z=(x+1)%d, star=+Y.value;
    const distribution=input=>{
      const rows=Array(d).fill(0);
      for (const y of ints(d)) {
        const prior=(1-bias)/d+(y===star ? bias : 0);
        const m=(input-y+d)%d;
        rows[read ? (m+y)%d : m]+=prior/5;
      }
      return rows;
    };
    const p=distribution(x), q=distribution(z);
    const gap=p.reduce((s,v,i)=>s+Math.abs(v-q[i]),0)/2;
    const a=read ? x : (x-star+d)%d, b=(a+1)%d;
    set("offsetTicks",d);
    set("offsetBias",Math.round(100*bias)+"%");
    set("offsetPrior",pct(bias+(1-bias)/d));
    set("offsetTV",pct(gap));
    set("offsetGiven",pct(5*gap));
    set("offsetFirst","■ Force "+x);
    set("offsetOther","▧ Force "+z);
    set("offsetA","Force "+x);
    set("offsetZ","Force "+z);
    set("offsetAnswer",read ? "A is recovered on completion" :
      bias===0 ? "The change is invisible" : bias===1 ? "The difference shifts by one" : "The distributions overlap");
    set("offsetReason",read ? "Adding B’s actual setting to the written difference gives the forced value of A." :
      bias===0 ? "Both settings give each written label the same "+pct(p[0])+" chance per trial." :
      "The most likely written label moves from "+a+" to "+b+". Its chance in each experiment is "+pct(p[a])+".");
    set("offsetStory","Compare forcing "+x+" with forcing "+z+". "+
      (read ? "Even with B uniform, the completed reports are completely distinct." :
       "If B’s setting is hidden, the separation among completed reports equals the bias.")+
      " The other 80% of trials give the same unfinished signal.");
    const nodes=[[35,55,"000","Start"],[123,22,"100","A"],[123,89,"010","B"],
      [215,55,"110","Both"],[305,55,"111","Stored"]];
    const width=288/d, bar=Math.min(28,width*.36);
    const bars=ints(d).map(i=>{
      const u=44+width*(i+.5), h=600*p[i], k=600*q[i];
      return `<g><rect x="${u-bar-1}" y="${274-h}" width="${bar}" height="${h}" fill="var(--sea)"/>
        <rect x="${u+1}" y="${274-k}" width="${bar}" height="${k}" fill="url(#offsetTexture)"/>
        <text x="${u}" y="293">${i}</text></g>`;
    }).join("");
    get("offsetChart").innerHTML=`<title id="offsetTitle">Two dial orders, five allowed words. Force ${x} or ${z}. Separation ${pct(gap)}. See the report table for exact labels.</title>
      <defs><pattern id="offsetTexture" width="5" height="5" patternUnits="userSpaceOnUse">
        <rect width="5" height="5" fill="var(--rust)"/><path d="M-1 4L4 -1M1 6L6 1" stroke="#fff9" stroke-width=".9"/></pattern></defs>
      <path d="M35 55 L123 22 L215 55 L123 89 Z M215 55H305" fill="none" stroke="var(--sea)" stroke-width="1.8"/>
      ${nodes.map(([u,v,w,title])=>`<g><rect class="lab-node" x="${u-32}" y="${v-20}" width="64" height="40" rx="8"/>
        <text x="${u}" y="${v-3}">${title}</text><text class="bits" x="${u}" y="${v+13}">${w}</text></g>`).join("")}
      <text x="185" y="135">Probability per trial</text>
      ${[0,10,20].map(t=>`<path class="lab-track" d="M44 ${274-6*t}h288"/><text x="21" y="${279-6*t}">${t}%</text>`).join("")}
      ${bars}<text x="188" y="317">${read ? "Recovered A" : "Written difference"}</text>`;
    get("offsetTable").innerHTML=`<tr><th scope="row">Unfinished</th><td>80%</td><td>80%</td></tr>`+
      p.map((v,i)=>`<tr><th scope="row">${i}</th><td>${pct(v)}</td><td>${pct(q[i])}</td></tr>`).join("");
  }
  each("#offsetD, #offsetB, #offsetX, #offsetY, #offsetRead",el=>el.oninput=offsetExperiment);
  each("[data-bias]",el=>el.onclick=()=>{
    get("offsetB").value=el.dataset.bias;
    offsetExperiment();
  });
  offsetExperiment();

  // Compare actual levels of F + aK. The two cubic roots have rational
  // enclosures in ClockOffsetPrecision and ClockOffsetTop. The ring
  // frequency comes from the same shape calculation as the two-ring lab.
  function couplingBudget() {
    const t=.133801737490977495, L=5.917285993093533;
    const N=get("couplingN"), D=get("couplingD"), A=get("couplingA");
    const option=n=>new Option(String(n),String(n));
    N.replaceChildren(...[3,4,5,6,7,8,9,10,12,16,24].map(option));
    N.value=6;
    let d=6, a=1;
    function render() {
      const n=+N.value, delta=twinProfile(n).delta;
      const clock=(d-1)*delta, resting=a*t, threshold=clock/t;
      const raw=resting/delta;
      const count=Math.abs(raw-Math.round(raw))<1e-10 ? Math.round(raw) : raw;
      const limit=Math.ceil(count);
      const surplus=count===d-1 ? 0 : resting-clock;
      const values=new Set([...ints(23).map(i=>i+2),d,limit,limit+1]);
      D.replaceChildren(...Array.from(values).filter(i=>i>=2).sort((a,b)=>a-b).map(option));
      D.value=d;
      A.max=Math.max(2,Math.ceil(a));
      A.value=a;
      set("couplingValue",a.toFixed(5));
      set("couplingLimit",limit<2 ? "None" : limit);
      set("couplingStep",(2*Math.PI/(d*delta)).toFixed(4));
      set("couplingNorm",(a*L).toFixed(5));
      set("couplingHalf",(a*L/2).toFixed(5));
      const result=surplus>0 ? "The clock wins" : surplus<0 ? "The resting banks win" : "Two states tie";
      set("couplingWinner",result);
      set("couplingReason",surplus===0 ?
        "Both states minimize energy. A unique clock requires a strictly larger coupling." :
        (surplus>0 ? "The gap is about " : "The clock lies above the minimum by about ")+
        Math.abs(surplus).toFixed(7)+". The crossing is at a = "+threshold.toFixed(6)+".");
      set("couplingStory","With "+n+" sites and "+(n%4 ? 4 : n+1)+" colors, the chosen levels are "+
        delta.toFixed(8)+" apart. Each bank uses "+(d-1)+(d===2 ? " ring." : " rings.")+
        (limit<2 ? " No clock with two or more ticks wins at this strength." :
         " The fastest uniquely selected clock here has "+limit+" ticks, spaced "+
         (2*Math.PI/(limit*delta)).toFixed(4)+" apart.")+
        (surplus<=0 ? " The displayed interval still describes the intended orbit." : ""));
      get("couplingFit").disabled=limit<2;
      get("couplingFit").onclick=()=>{ d=limit; render(); };
      const width=300/Math.max(clock,resting);
      function bar(y,name,value,color) {
        return `<text class="left" x="18" y="${y}">${name}</text>
          <text class="right" x="318" y="${y}">${value.toFixed(7)}</text>
          <rect x="18" y="${y+9}" width="300" height="20" rx="4" fill="#dbe4df"/>
          <rect x="18" y="${y+9}" width="${value*width}" height="20" rx="4" fill="${color}"/>`;
      }
      const end=Math.max(a,threshold)*1.16, mark=18+300*threshold/end, where=18+300*a/end;
      get("couplingChart").innerHTML=`<title id="couplingTitle">${result}. The clock needs ${clock.toFixed(7)} and the alternative ${resting.toFixed(7)} above the common floor.</title>
        <text x="170" y="24">Energy above the free minimum</text>
        ${bar(61,"Prepared clock",clock,"var(--sea)")}
        ${bar(120,"Both banks at rest",resting,"var(--rust)")}
        <path d="M18 172H318" class="lab-track"/>
        <text x="170" y="199">Which state wins as a increases?</text>
        <text class="left" x="18" y="231">Rest</text>
        <text class="right" x="318" y="231">Clock</text>
        <path d="M18 249H${mark}" stroke="var(--rust)" stroke-width="7"/>
        <path d="M${mark} 249H318" stroke="var(--sea)" stroke-width="7"/>
        <path d="M${mark} 236v31" stroke="var(--deep)" stroke-width="2" stroke-dasharray="3 2"/>
        <circle cx="${where}" cy="249" r="6.2" fill="white" stroke="var(--deep)" stroke-width="3"/>
        <text x="170" y="291">Tie at a = ${threshold.toFixed(6)}</text>`;
    }
    N.addEventListener("change",render);
    D.addEventListener("change",()=>{ d=+D.value; render(); });
    A.addEventListener("input",()=>{ a=+A.value; render(); });
    get("couplingNext").onclick=()=>{ d++; render(); };
    each("[data-strength]",button=>button.onclick=()=>{
      a={unit:1,raw:1/L,center:2/L,tie:(d-1)*twinProfile(+N.value).delta/t}[button.dataset.strength];
      render();
    });
    render();
  }
  couplingBudget();

  function flagObserver() {
    let goal="guess";
    function render() {
      const d=+get("flagD").value, b=+get("flagBias").value/100;
      const eta=+get("flagVisibility").value/100, strict=get("flagFull").checked;
      const binary=goal==="change";
      const chance=binary ? 0 : 1/d;
      function score(e) {
        if (binary) return b*Math.sqrt(1+2*e*e)/5;
        const mean=(d-1+Math.sqrt(1+d*e*e))/d;
        return (1-b)/d+b*((4-e*e)/d+mean*mean)/5;
      }
      const joint=score(eta), first=score(0), best=strict ? chance : joint;
      each("[data-goal]",btn=>btn.setAttribute("aria-pressed",String(goal===btn.dataset.goal)));
      set("flagCount",d);
      set("flagB",Math.round(100*b)+"%");
      set("flagV",Math.round(100*eta)+"%");
      set("flagResult",binary ? "Best separation" : "Best success");
      set("flagBest",pct(best));
      set("flagJoint",pct(joint));
      set("flagFirst",pct(first));
      set("flagNull",pct(chance));
      set("flagWinner",strict ? "No local signal survives" : b===0 ? "The hidden setting masks every input" :
        eta===0 ? "Measuring the flag first costs nothing" :
        "Joint measurement adds "+(100*(joint-first)).toFixed(2)+" percentage points");
      set("flagWhy",strict ?
        "Only the no-signal line is available. The two other curves show what is possible under free energy conservation alone." :
        b===0 ? "Uniform averaging gives the same local state for every forced input, even with perfect coherence." :
        eta===0 ? "The two flag values have already lost their relative phase." :
        "The two final branches have the same hidden bank state. A joint measurement uses the phase that a flag reading removes.");
      set("flagStory",binary ? "Only two named inputs are possible. Separation is the largest change in the probability of a yes answer. With equal priors this gives "+pct((1+best)/2)+" correct decisions. The number of other labels is irrelevant." :
        "All "+d+" inputs are equally likely. The detector must name the input on every trial. Reading the flag first gives an unfinished report 80% of the time.");
      const title=binary ? "Binary separation" : "Probability of a correct guess";
      const peak=binary ? .4 : .75;
      const X=e=>52+269*e, Y=p=>235-183*p/peak;
      const points=ints(101).map(i=>X(i/100)+","+Y(score(i/100))).join(" ");
      const grid=(binary ? [0,.1,.2,.3,.4] : [0,.25,.5,.75]).map(p=>
        `<path d="M52 ${Y(p)}H321" class="lab-track"/><text x="23" y="${Y(p)+4}">${Math.round(100*p)}%</text>`).join("");
      get("flagChart").innerHTML=`<title id="flagTitle">${title}. Joint ${pct(joint)}, flag first ${pct(first)}. Best allowed ${pct(best)}.</title>
        <text x="170" y="23">${title}</text>${grid}
        <g opacity="${strict ? .32 : 1}">
          <polyline points="${points}" stroke="var(--sea)" stroke-width="3" fill="none"/>
          <path d="M52 ${Y(first)}H321" class="lab-doubt"/>
        </g>
        <path d="M52 ${Y(chance)}H321" stroke="#394b48" stroke-width="${strict ? 3 : 1.8}" stroke-dasharray="2 4"/>
        <path d="M${X(eta)} 235V${Y(best)}" stroke="#4b6058" stroke-dasharray="2 3"/>
        <circle cx="${X(eta)}" cy="${Y(best)}" r="5.5" fill="${strict ? '#394b48' : 'var(--sea)'}" stroke="white" stroke-width="2"/>
        <text x="52" y="255">0%</text><text x="186" y="255">50%</text><text x="317" y="255">100%</text>
        <text x="185" y="284">Coherence left</text>`;
    }
    each("[data-goal]",button=>button.onclick=()=>{ goal=button.dataset.goal; render(); });
    for (const name of ["flagD","flagBias","flagVisibility","flagFull"]) get(name).addEventListener("input",render);
    render();
  }
  flagObserver();

  function referenceReadout() {
    let goal="guess";
    const halfSq=(5.917285993093534/2)**2;
    const spread=x=>x<=100 ? x/1000 : 10**(x/100-2);
    const display=p=>(100*p).toFixed(4)+"%";
    function render() {
      const control=get("apparatusSpread"), position=+control.value, sigma=spread(position);
      const eta=+get("apparatusVisibility").value/100, error=+get("apparatusTolerance").value;
      const binary=goal==="change", common=binary ? 0 : 1/6;
      const R=Math.sqrt(1+6*eta*eta), D=(5+R)/6, F=Math.sqrt(1+2*eta*eta);
      const ideal=binary ? F/5 : ((4-eta*eta)/6+D*D)/5;
      const slope=(binary ? 2 : 1)*Math.sqrt(1+2*(1+eta)**2)/5;
      const charge=binary ? 2*ideal*(eta/F)**4 : D/3*(eta/R)**4;
      const limit=s=>Math.min(common+s*slope,ideal-charge/(halfSq+s*s));
      const target=ideal-error, bound=limit(sigma);
      const need=Math.max((target-common)/slope, Math.sqrt(Math.max(0,charge/error-halfSq)));
      const below=sigma+1e-12<need;
      const sigmaText=+sigma.toFixed(5);
      each("[data-reference]",btn=>btn.setAttribute("aria-pressed",String(goal===btn.dataset.reference)));
      each("[data-spread]",btn=>btn.setAttribute("aria-pressed",String(position===+btn.dataset.spread)));
      control.setAttribute("aria-valuetext",String(sigmaText)+" energy units");
      set("apparatusSigma",sigmaText);
      set("apparatusV",Math.round(eta*100)+"%");
      set("apparatusMax",display(bound));
      set("apparatusIdeal",display(ideal));
      set("apparatusTarget",display(target));
      set("apparatusFloor",(Math.floor(need*1e5)/1e5).toFixed(5));
      set("apparatusStatus",below ? "Target ruled out at this spread" : "These bounds leave the target open");
      set("apparatusWhy",sigma===0 ? "A sharp energy or a classical mixture of sharp energies carries no timing signal. The effective local measurement gives the same answer distribution for every input." :
        (common+sigma*slope<=ideal-charge/(halfSq+sigma*sigma) ?
          "The stronger bound here comes from the change in a single event probability near zero spread." :
          eta>0 ? "A finite reference must leave a gap, even if rounding makes the upper bound look ideal." :
          "At zero coherence the second bound adds no penalty. Whether this spread suffices is a separate question."));
      set("apparatusStory",(binary ? "Separation is the change in one yes probability for a specified pair of inputs. The upper bound gives at most "+display((1+bound)/2)+" correct binary decisions with equal priors. " :
        "Success means naming one of six equally likely settings. Random guessing gets "+display(1/6)+". ")+
        "The required spread is a lower bound rounded down to five decimal places.");
      const zoom=get("apparatusZoom").checked;
      const X=x=>72+245*x/400;
      const Y=p=>zoom ? 51-191*Math.log10(Math.max(p,1e-6))/6 : 242-191*p/.5;
      const plotted=p=>zoom ? ideal-p : p;
      const points=ints(401).map(x=>X(x)+","+Y(plotted(limit(spread(x))))).join(" ");
      const levels=zoom ? [1,.1,.01,.001,.0001,.00001,.000001] : [0,.1,.2,.3,.4,.5];
      const grid=levels.map(p=>
        `<path d="M72 ${Y(p)}H317" class="lab-track"/><text x="32" y="${Y(p)+4}">${zoom ? (p===1e-6 ? "≤.0001" : +(100*p).toFixed(4)) : Math.round(100*p)+"%"}</text>`).join("");
      const ticks=[0,100,200,300,400].map(x=>
        `<text x="${X(x)}" y="263">${spread(x)}</text>`).join("");
      const title=zoom ? "Gap bound in percentage points" : binary ? "Event separation" : "Probability of a correct guess";
      set("apparatusLegend",zoom ? "● Gap bound" : "● Upper bound");
      set("apparatusLine",zoom ? "– – Allowed gap" : "– – Ideal");
      const cutoff=need<=.1 ? 1000*need : (2+Math.log10(need))*100;
      const marker=Y(plotted(bound));
      get("apparatusChart").innerHTML=`<title id="apparatusTitle">${title}. Upper bound ${display(bound)} with energy spread ${sigmaText}. Ideal ${display(ideal)}. Required spread at least ${Math.floor(need*1e5)/1e5}.</title>
        <text x="170" y="22">${title}</text>${grid}
        <polyline points="${points}" stroke="var(--sea)" stroke-width="3" fill="none"/>
        <path d="M72 ${Y(zoom ? error : ideal)}H317" class="lab-doubt"/>
        <path d="M${X(cutoff)} 51V242" stroke="#394b48" stroke-width="1.8" stroke-dasharray="2 4"/>
        <path d="M${X(position)} 242V${marker}" stroke="#4b6058" stroke-dasharray="2 3"/>
        <circle cx="${X(position)}" cy="${marker}" r="5.5" fill="var(--sea)" stroke="white" stroke-width="2"/>
        ${ticks}<text x="174" y="290">Energy spread σ · log scale above 0.1</text>`;
    }
    each("[data-reference]",btn=>btn.onclick=()=>{goal=btn.dataset.reference; render();});
    each("[data-spread]",btn=>btn.onclick=()=>{get("apparatusSpread").value=btn.dataset.spread; render();});
    for (const id of ["apparatusVisibility","apparatusSpread","apparatusTolerance","apparatusZoom"]) get(id).addEventListener("input",render);
    render();
  }
  referenceReadout();

  function commonDetector() {
    const examples={base:[[0],[0]], subset:[ints(5),ints(4)], dense:[sites,sites]};
    const support=[new Set(examples.subset[0]),new Set(examples.subset[1])];
    let linked=false;
    choices(get("universalX"),6,3);
    choices(get("universalY"),6,2);
    function render() {
      const A=+get("universalX").value, B=+get("universalY").value;
      const blind=get("universalBlind").checked;
      const preset=linked ? "chain" : Object.keys(examples).find(k=>examples[k].every(
        (xs,i)=>support[i].size===xs.length && xs.every(x=>support[i].has(x))));
      each("[data-series]",btn=>btn.setAttribute("aria-pressed",String(preset===btn.dataset.series)));
      get("universalEdit").hidden=linked;
      get("universalChain").hidden=!linked;
      support.forEach((xs,i)=>{
        const controls=get(i ? "universalB" : "universalA");
        sites.forEach(x=>{
          const b=controls.children[x], on=xs.has(x);
          b.setAttribute("aria-pressed",String(on));
          b.disabled=xs.size===1 && on;
        });
      });
      // Identify precisely the joint settings already in the sharp list.
      const duplicate=support.every(xs=>xs.size===1) && support.some(xs=>xs.has(0));
      const laws=linked ? 16 : duplicate ? 11 : 12;
      const rounds=linked ? ints(5).map(i=>[[i,i+1],[i,i+1]]) : [support.map(xs=>[...xs])];
      const groups=[0,1].map(i=>{
        let group=sites.slice();
        for (const pair of rounds) {
          const joined=new Set(pair[i].map(x=>group[x]));
          group=group.map(x=>joined.has(x) ? Math.min(...joined) : x);
        }
        return blind ? sites.map(()=>0) : group;
      });
      const [row,col]=groups, classes=new Set(row).size*new Set(col).size;
      const pair=(x,y)=>row[x]+"·"+col[y], response=pair(A,B);
      let count=0, cells="";
      for (const x of sites) for (const y of sites) {
        const current=x===A && y===B, answer=pair(x,y), match=answer===response;
        if (match) count++;
        const bg=match ? "var(--sea)" : (row[x]+col[y])%2 ? "#f0f0e6" : "#dceae2";
        cells+=`<g transform="translate(${54+46*y} ${54+45*x})">
          <rect width="43" height="42" rx="5" fill="${bg}"/>
          <text x="21.5" y="26" style="fill:${match ? '#fff' : 'var(--deep)'}">${answer}</text>
          ${current ? '<rect x="1.5" y="1.5" width="40" height="39" rx="4" stroke="#fff" stroke-width="5" fill="none"/><rect x="1.5" y="1.5" width="40" height="39" rx="4" stroke="var(--rust)" stroke-width="3.5" fill="none"/>' : ''}
        </g>`;
      }
      const labels=sites.map(x=>`<text x="${75.5+46*x}" y="43">${x}</text><text x="37" y="${80+45*x}">${x}</text>`).join("");
      get("universalChart").innerHTML=`<title id="universalTitle">Guesses by input pair. A ${A} and B ${B} belong to a class of ${count} pairs. Each gets guess ${response}.</title>
        <text x="190" y="18">Input B</text><text transform="translate(15 188) rotate(-90)">Input A</text>${labels}${cells}`;
      set("universalLaws",laws);
      set("universalClasses",classes);
      set("universalSize",count);
      set("universalScore",pct(classes/36));
      set("universalStatus","Input "+A+"·"+B+" → guess "+response+
        (count===1 ? " · identified exactly" : " · one of "+count+" indistinguishable pairs"));
      set("universalWhy",blind ? "A pointer observer has the same idle response for every input. The sharp tests carry that equality to all five stages." :
        classes===1 ? "All labels connect. The detector can still measure the reference, but the input pair is hidden." :
        classes===36 ? "Each value has its own class. Reading the input dials directly wins every time, without using the pointer." :
        "A has "+new Set(row).size+" "+(new Set(row).size===1 ? "group" : "groups")+" and B has "+new Set(col).size+". Together they give "+classes+" distinguishable classes.");
    }
    support.forEach((xs,i)=>{
      const target=get(i ? "universalB" : "universalA");
      sites.forEach(x=>{
        const btn=document.createElement("button");
        btn.textContent=String(x);
        btn.onclick=()=>{if (xs.has(x)) xs.delete(x); else xs.add(x); render();};
        target.appendChild(btn);
      });
    });
    each("[data-series]",btn=>btn.onclick=()=>{
      const key=btn.dataset.series;
      linked=key==="chain";
      if (!linked) support.forEach((xs,i)=>{xs.clear(); examples[key][i].forEach(x=>xs.add(x));});
      render();
    });
    for (const id of ["universalX","universalY","universalBlind"]) get(id).addEventListener("input",render);
    render();
  }
  commonDetector();

  function errorAllowance() {
    const ticks=get("toleranceTicks"), input=get("toleranceError");
    let selected="";
    function render() {
      const d=+ticks.value, m=d-1, c=2*m+1, length=Math.hypot(m+2,m);
      const g=Math.sqrt(2*m)/d, turn=g*length/(m+2+c*m);
      const examples={zero:0,small:.0001,turn,perfect:g};
      // Keep exact transition values even when they fall between slider steps.
      const eps=selected ? examples[selected] : +input.value;
      if (selected) input.value=eps;
      each("[data-allowance]",b=>b.setAttribute("aria-pressed",String(eps===examples[b.dataset.allowance])));
      set("toleranceD",d);
      set("toleranceE",eps.toFixed(selected==="turn" || selected==="perfect" ? 6 : 4));
      set("toleranceCosts",`Double errors vanish at ε ≈ ${turn.toFixed(6)}. Perfect reading starts at ε ≈ ${g.toFixed(6)}.`);
      function probabilities(e) {
        if (e>=g) return [1,0,0];
        const r=e/g;
        if (e<turn) {
          const x=(m+2)*r/length, y=m*r/length;
          const u=Math.max(0,(1-x-c*y)/(d*d));
          return [(1+m*r*length)/(d*d),2*m*(u+y),m*m*u];
        }
        const y=(c-Math.sqrt(Math.max(0,(1+c*c)*r*r-1)))/(1+c*c);
        return [1-2*m*y,2*m*y,0];
      }
      const [t,one,both]=probabilities(eps);
      const X=e=>47+269*Math.min(1,e/g), Y=p=>235-204*p;
      const samples=[...ints(161).map(i=>g*i/160),turn].sort((a,b)=>a-b);
      const edge=f=>samples.map(e=>X(e).toFixed(2)+","+Y(f(probabilities(e))).toFixed(2)).join(" ");
      const x=X(eps), y=Y(t);
      const grid=[0,.25,.5,.75,1].map(p=>`<line x1="47" x2="316" y1="${Y(p)}" y2="${Y(p)}" stroke="#fff" opacity=".7"/>
        <text x="21" y="${Y(p)+5}">${100*p}%</text>`).join("");
      get("toleranceChart").innerHTML=`<title id="toleranceTitle">${d} ticks per dial. ${pct(t)} correct, ${pct(one)} one wrong, ${pct(both)} both wrong at the selected error.</title>
        <defs><pattern id="toleranceHatch" width="6" height="6" patternUnits="userSpaceOnUse"><rect width="6" height="6" fill="#dbe5de"/><path d="M-1 5L5 -1M1 7L7 1" stroke="#647c73" stroke-width="1.4"/></pattern></defs>
        <rect x="47" y="31" width="269" height="204" fill="url(#toleranceHatch)"/>
        <polygon points="47,235 ${edge(v=>1-v[2])} 316,235" fill="#d58451"/>
        <polygon points="47,235 ${edge(v=>v[0])} 316,235" fill="var(--sea)"/>
        ${grid}
        <path d="M${X(turn)} 27 V235" stroke="var(--deep)" stroke-width="1.5" stroke-dasharray="3 4"/>
        <text x="${X(turn)}" y="18">Transition</text>
        <path d="M${x} 28 V238" stroke="var(--deep)" stroke-width="2"/>
        <circle cx="${x}" cy="${y}" r="6" fill="var(--deep)" stroke="#fff" stroke-width="2.5"/>
        <text x="47" y="255">0</text>
        <text x="181.5" y="255">${(g/2).toFixed(3)}</text>
        <text x="316" y="255">${g.toFixed(3)}</text>
        <text x="181.5" y="282">Error per answer, up to perfect reading</text>`;
      set("toleranceBase",pct(1/(d*d)));
      set("toleranceHit",pct(t));
      set("toleranceNear",pct(one));
      set("toleranceFar",pct(both));
      set("toleranceStatus",eps===0 ? "The detector guesses blindly" : eps<turn ? "Both labels can be wrong" :
        eps<g ? "At least one label is always right" : "Every pair can be identified");
      set("toleranceWhy",eps===0 ? `Every pair has the same chance of being reported. The ${d*d} answers reveal nothing about the input.` :
        eps<turn ? "The best score grows linearly as the allowance rises. Some guesses still change both inputs." :
        eps<g ? "The best rule spends all its errors on pairs that differ in just one place." :
        "Simply report the input pair. The chart ends where this first becomes possible.");
      set("toleranceRule",`For any given input, the optimal symmetric rule reports it with probability ${pct(t)}. Each of the ${2*m} guesses with one wrong label gets ${pct(one/(2*m))}. ${m===1 ? "The remaining guess gets" : "Each of the "+m*m+" guesses with both labels wrong gets"} ${pct(both/(m*m))}.`);
    }
    each("[data-allowance]",b=>b.onclick=()=>{selected=b.dataset.allowance; render();});
    ticks.oninput=render;
    input.oninput=()=>{selected=""; render();};
    render();
  }
  errorAllowance();

  function questionGroups() {
    const length=get("eventTicks"), count=get("eventCount"), error=get("eventError");
    let mode="all";
    function render() {
      const d=+length.value, eps=+error.value, half=Math.floor(d/2);
      count.max=d-1;
      if (mode) count.value=mode==="all" ? half : 1;
      const k=+count.value;
      const cost=j=>2*Math.sqrt(j*(d-j))/d;
      const share=j=>Math.min(1,eps/cost(j));
      const score=j=>(1+(d-1)*share(j))/d;
      const hardest=k===half || d-k===half;
      each("[data-group-test]",btn=>btn.setAttribute("aria-pressed",String(mode===btn.dataset.groupTest)));
      each("[data-group-error]",btn=>btn.setAttribute("aria-pressed",String(eps===+btn.dataset.groupError)));
      set("eventD",d);
      set("eventK",k);
      set("eventE",eps.toFixed(3));
      set("eventBase",pct(1/d));
      set("eventScore",pct(score(k)));
      set("eventMix",pct(share(k)));
      set("eventCost",cost(k).toFixed(6));
      const name=k===1 ? "offset 0" : "offsets 0 through "+(k-1);
      set("eventExample","The grid highlights "+name+". Each row and column contains "+k+" highlighted "+(k===1 ? "cell." : "cells.")+" The numbers are the actual differences.");
      set("eventStatus",mode==="all" ? "Every grouping must pass" : "Every group of "+k+" "+(k===1 ? "offset must pass" : "offsets must pass"));
      set("eventWhy",eps===0 ? "Only the uniform guess survives exact conservation. No reported offset has an advantage." :
        share(k)===1 ? "Always report the difference directly. The selected error budget covers that measurement." :
        "Report the true difference on "+pct(share(k))+" of trials. Guess uniformly on the rest. Even a guess is correct once in "+d+" trials on average.");
      set("eventCompare",`With single answers the best score is ${pct(score(1))}. Requiring every group gives ${pct(score(half))}. ${hardest ?
        "The displayed group size already imposes the full restriction." :
        "Testing groups of "+(d-k)+" gives the same result as "+k+" because complements have the same error."}`);
      const cell=266/d, center=t=>(t+.5)*cell;
      let labels="", squares="";
      for (const x of ints(d)) {
        labels+=`<text x="${53+center(x)}" y="44">${x}</text><text x="35" y="${54+center(x)+5}">${x}</text>`;
        for (const y of ints(d)) {
          const diff=(x-y+d)%d, yes=diff<k;
          squares+=`<g transform="translate(${53+cell*y} ${54+cell*x})">
            <rect x="1" y="1" rx="${d>8 ? 3 : 5}" width="${cell-2}" height="${cell-2}" fill="${yes ? "var(--sea)" : "#dae7de"}"/>
            <text x="${cell/2}" y="${cell/2+5}" style="fill:${yes ? "#fff" : "var(--deep)"};font-size:${d>9 ? 12 : d<5 ? 18 : 14}px">${diff}</text>
          </g>`;
        }
      }
      get("eventChart").innerHTML=`<title id="eventTitle">Difference A minus B modulo ${d}. Highlighted ${name}, ${k} per row and column. Best success ${pct(score(k))}.</title>
        <text x="186" y="18">Input B</text><text transform="translate(13 187) rotate(-90)">Input A</text>${labels}${squares}`;
    }
    each("[data-group-test]",btn=>btn.onclick=()=>{mode=btn.dataset.groupTest; render();});
    each("[data-group-error]",btn=>btn.onclick=()=>{error.value=btn.dataset.groupError; render();});
    count.oninput=()=>{mode="";render();};
    length.oninput=error.oninput=render;
    render();
  }
  questionGroups();

  function readPointer() {
    const ticks=get("monitorTicks"), slider=get("monitorError");
    let mode="offset", preset="0.1";
    function render() {
      const d=+ticks.value, binary=mode==="binary", u=binary ? 0 : 1/d;
      const gain=(1-u)/5, peak=binary ? .5 : 1-u;
      const b=preset==="peak" ? peak : preset ? +preset : +slider.value;
      if (preset) slider.value=b;
      each("[data-monitor-mode]",btn=>btn.setAttribute("aria-pressed",String(mode===btn.dataset.monitorMode)));
      each("[data-monitor-budget]",btn=>btn.setAttribute("aria-pressed",String(preset===btn.dataset.monitorBudget)));
      const pointer=u+b*gain, lamp=u+gain*Math.min(1,b/peak);
      set("monitorD",d);
      set("monitorE",b.toFixed(preset==="peak" ? 6 : 4));
      set("monitorPointer",pct(pointer));
      set("monitorLamp",pct(lamp));
      set("monitorGain",(100*(lamp-pointer)).toFixed(3));
      set("monitorCap",pct(u+gain));
      set("monitorTask",binary ?
        "Compare two different offsets. The chart shows the largest change in the probability of a yes answer. This depends only on the write stage, so changing the dial size has no effect." :
        "Guess the exact difference A − B. Every pair is equally likely. Even a uniform guess gets "+pct(u)+" correct.");
      set("monitorStatus",b===0 ? "Neither observer learns the offset" :
        b===1 ? "The pointer alone reaches the ceiling" :
        b===peak ? "The light makes its biggest difference here" :
        b<peak ? "The light buys a larger signal" : "The pointer is catching up");
      set("monitorWhy",binary ?
        `For equally likely alternatives the best guessing probabilities are ${pct((1+pointer)/2)} without the light and ${pct((1+lamp)/2)} with it.` :
        `The observer with the light guesses uniformly when it is off. When it is on, report the pointer on ${pct(Math.min(1,b/peak))} of trials and guess uniformly on the rest.`);
      set("monitorRule",binary ?
        "Before completion, the light lets the observer use a neutral yes probability of 50%. Two different completed readings can then move in opposite directions. Only one stage in five shows this difference." :
        "Without the light, zero could mean either unfinished or a genuine match. Use the pointer on "+pct(b)+" of all trials. The light reaches the ceiling first at an allowance of "+peak.toFixed(6)+".");
      const X=t=>74+t*246, Y=t=>223-185*t;
      const grid=[0,.5,1].map(t=>`<path d="M74 ${Y(t)}H320" stroke="#adbbb7" stroke-dasharray="3 4"/>
        <text x="34" y="${Y(t)+5}">${pct(u+gain*t)}</text>`).join("");
      const x=X(b), y=Y(b), z=Y(Math.min(1,b/peak));
      const label=binary ? "Change in yes probability" : "Correct offsets";
      get("monitorChart").innerHTML=`<title id="monitorTitle">${label} for ${d} ticks. Pointer alone ${pct(pointer)}, with completion light ${pct(lamp)}.</title>
        <text x="192" y="17">${label}</text>
        <path d="M74 223 L${X(peak)} 38 H320 Z" fill="#d6e9dd"/>
        ${grid}
        <path d="M74 223 L${X(peak)} 38 H320" stroke="var(--sea)" stroke-width="3" fill="none"/>
        <path d="M74 223 L320 38" stroke="var(--rust)" stroke-width="3" stroke-dasharray="7 4"/>
        <path d="M${x} 29 V229" stroke="var(--deep)" stroke-width="1.5"/>
        <circle cx="${x}" cy="${z}" r="7.5" fill="var(--sea)" stroke="white" stroke-width="2"/>
        <path d="M${x} ${y-5.5}l5.5 5.5-5.5 5.5-5.5-5.5z" fill="var(--rust)" stroke="white" stroke-width="1.2"/>
        <text x="74" y="245">0</text><text x="197" y="245">0.5</text><text x="320" y="245">1</text>
        <text x="197" y="271">Error ÷ coupling magnitude</text>`;
    }
    each("[data-monitor-mode]",btn=>btn.onclick=()=>{mode=btn.dataset.monitorMode;render();});
    each("[data-monitor-budget]",btn=>btn.onclick=()=>{preset=btn.dataset.monitorBudget;render();});
    ticks.oninput=render;
    slider.oninput=()=>{preset="";render();};
    render();
  }
  readPointer();

  function finiteReference() {
    const steps=get("reservoirSteps");
    let game="guess", preset="pass", kind="reduced";
    function render() {
      const guess=game==="guess", m=guess ? 6 : 2;
      const ideal=guess ? (.5+((5+Math.sqrt(7))/6)**2)/5 : Math.sqrt(3)/5;
      const base=guess ? 1/6 : 0;
      function trial(n) {
        const square=(n+1)**2;
        const h=1-5/(square+1), t=h*h;
        const p=m*(1-t)/(t+m*(1-t));
        return {p, loss:p*(ideal-base), variance:h*(square+5)/28};
      }
      const goal=.0001;
      let first=1;
      while (first<800 && trial(first).loss>goal) first++;
      if (preset) steps.value=preset==="pass" ? first : preset==="miss" ? first-1 : +preset;
      const n=+steps.value, {p,loss,variance}=trial(n);
      each("[data-reference-game]",btn=>btn.setAttribute("aria-pressed",String(game===btn.dataset.referenceGame)));
      each("[data-levels]",btn=>btn.setAttribute("aria-pressed",String(preset===btn.dataset.levels)));
      set("reservoirN",n);
      set("reservoirMix",(p*100).toFixed(5)+"%");
      set("reservoirGap",loss.toFixed(8));
      set("reservoirScore",((ideal-loss)*100).toFixed(4)+"%");
      set("reservoirV",variance.toFixed(2));
      set("reservoirTask",guess ?
        "Ideal accuracy is "+(ideal*100).toFixed(4)+"%. A uniform guess is right once in six trials." :
        "The ideal change in the probability of yes is "+(ideal*100).toFixed(4)+"%. A uniform guess has zero contrast.");
      set("reservoirStatus",loss<=goal ? "Within 0.0001 of the ideal" : "Outside the target");
      set("reservoirWhy",`The first passing ladder here has ${first} levels. At ${first-1} levels the shortfall is ${trial(first-1).loss.toFixed(8)}. At ${first} it is ${trial(first).loss.toFixed(8)}.`);
      const grouped=kind==="grouped";
      each("[data-reservoir-kind]",btn=>btn.setAttribute("aria-pressed",String(btn.dataset.reservoirKind===kind)));
      const power=k=>String(k).split("").map(x=>"⁰¹²³⁴⁵⁶⁷⁸⁹"[x]).join("");
      function scientific(d) {
        if (d<1e6) return d.toLocaleString("en-US");
        const [mantissa,e]=d.toExponential(3).split("e+");
        return mantissa+" × 10"+power(e);
      }
      const bound=guess ? "8.82796" : "27.58707";
      const spread=Math.sqrt(89*variance);
      const price=`Reference dimension ${scientific(n**28)} · energy spread ${spread.toFixed(5)}`;
      const law=`The same 28 ladders work at any bank size. The variance factor multiplies 89. At the first pass, the least possible spread lies between ${bound} and ${guess ? "702.44482" : "470.67369"}.`;
      // Count exact integer labels. Round dimensions only for display.
      const reduced=kind==="reduced";
      const t=BigInt(n-1), N=BigInt(n);
      const ways=k=>N**k-t**k;
      const A=ways(3n), B=ways(4n), C=ways(5n);
      const total=(13n*t+1n)*A**3n*B*C**2n+3n*t**3n*A**2n*B*C**2n+
        2n*t**4n*A**3n*C**2n+2n*t**5n*A**3n*B*C;
      const bits=n===1 ? 0 : (total-1n).toString(2).length;
      get("capacityDetails").hidden=!reduced;
      set("capacityExact",total.toLocaleString("en-US"));
      set("capacityBits",bits);
      set("capacityRatio",(Number(total)/n**18).toLocaleString("en-US",{minimumFractionDigits:2,maximumFractionDigits:2}));
      const small=`Dimension ≈ ${scientific(Number(total))} · energy spread ${spread.toFixed(5)}`;
      const note=n===1 ? "Only one state remains. Every trial is a uniform guess." :
        `${total<100000000n ? total.toLocaleString("en-US")+" labels. " : ""}Exact storage of this state needs ${bits} qubits. A single occupied direction per energy preserves the spread and every answer probability. This counts input storage only.`;
      set("reservoirPrice",reduced ? small : grouped ? price : `One ladder per basis vector · dimension ${n}ᴰ`);
      set("reservoirRule",reduced ? note : grouped ? law : "D counts all system states, including repeated energies. Multiply the variance factor by the sum of squared deviations of those energies from their average.");
      const X=i=>66+254*(i-1)/799, Y=e=>30-40*Math.log10(e);
      const grid=ints(6).map(j=>`<path d="M66 ${30+40*j}H320" stroke="${j===4 ? "var(--rust)" : "#bdcec7"}" stroke-dasharray="${j===4 ? "6 4" : "2 4"}" stroke-width="${j===4 ? 2.4 : 1}"/>
        <text x="31" y="${35+40*j}">${(10**-j).toFixed(j)}</text>`).join("");
      const curve=ints(800).map(i=>X(i+1).toFixed(2)+","+Y(trial(i+1).loss).toFixed(2)).join(" ");
      get("reservoirChart").innerHTML=`<title id="reservoirTitle">${guess ? "Guess" : "Contrast"} falls short of the ideal by ${loss.toFixed(8)} at ${n} levels per ladder. First pass at ${first}.</title>
        <text x="186" y="16">Absolute shortfall</text>
        <rect x="66" y="190" width="254" height="40" fill="#deeee4"/>
        ${grid}
        <polyline points="${curve}" stroke="var(--sea)" fill="none" stroke-width="3"/>
        <path d="M${X(n)} 30V230" stroke="var(--deep)" stroke-width="1.25"/>
        <circle cx="${X(n)}" cy="${Y(loss)}" r="6.5" fill="var(--sea)" stroke="white" stroke-width="2"/>
        <text x="66" y="252">1</text><text x="193" y="252">400</text><text x="320" y="252">800</text>
        <text x="193" y="279">Levels per ladder</text>`;
    }
    each("[data-reservoir-kind]",btn=>btn.onclick=()=>{kind=btn.dataset.reservoirKind;render();});
    each("[data-reference-game]",btn=>btn.onclick=()=>{game=btn.dataset.referenceGame;render();});
    each("[data-levels]",btn=>btn.onclick=()=>{preset=btn.dataset.levels;render();});
    steps.oninput=()=>{preset="";render();};
    render();
  }
  finiteReference();

  function preparationSpectrum() {
    // Rounded from disjoint rational intervals in ClockSpectrumRootA through RootF.
    const energy=[0, 0.1338017375, 0.2499636075, 0.2944363122, 0.3895001531, 0.4022648119, 0.8299135134,
      1, 1.1002348297, 1.2397938864, 1.5601448592, 1.680449195, 2, 2.5403538163,
      2.574348886, 2.6888921825, 3, 3.210755881, 3.2204479519, 3.6646012327, 3.670842973,
      4, 4.4811943041, 4.6554423815, 4.8889997946, 5.2268196828, 5.3795120147, 5.9172859931];
    // A block is specified by the sum of the source costs and the device cost.
    const roots=[[0,6,12,15,22], [1,7,12,17,23], [2,8,13,18,24],
                 [3,9,14,19,25], [4,10,16,20,26], [5,11,16,21,27]];
    const rank=get("spectrumRank"), ticks=get("spectrumTicks");
    const fmt=n=>n.toLocaleString("en-US");
    let extra=0;
    function render() {
      const i=+rank.value-1, d=+ticks.value, n=d+extra, m=d*n*n;
      const X=k=>48+10.35*k, Y=k=>46+27*k;
      let allowed=0, forbidden=0;
      const matches=[];
      const rows=ints(8).map(k=>{
        const p=(k>>2)&1, q=(k>>1)&1, r=k&1;
        const word=k.toString(2).padStart(3,"0");
        const copies=(d-1)**(p+q)*(m-1)**r;
        const good=roots[2*(p+q)+r];
        const bad=[1+p+q,1+q,1+p].map(x=>energy.indexOf(x));
        const hits=Number(good.includes(i)), cost=bad.filter(x=>x===i).length;
        allowed+=hits*copies;
        forbidden+=cost*copies;
        if (hits+cost) matches.push(word);
        const dots=good.map(j=>`<circle cx="${X(j)}" cy="${Y(k)-4.8}" r="4" fill="var(--sea)"/>`).join("");
        const penalties=Array.from(new Set(bad),j=>`<path d="M${X(j)} ${Y(k)+.5}l4.5 4.5-4.5 4.5-4.5-4.5z" fill="var(--rust)"/>`).join("");
        return `<g data-spectrum-row="${word}">
          <rect x="0" y="${Y(k)-13}" width="336" height="26" rx="3" fill="${hits+cost ? "#d5e9df" : k%2 ? "#e9f0ec" : "#f7faf8"}"/>
          <text x="20" y="${Y(k)+5}">${word}</text>${dots}${penalties}</g>`;
      }).join("");
      const marks=[0,3,7,11,15,19,23,27].map(j=>`<text x="${X(j)}" y="267">${j+1}</text>`).join("");
      set("spectrumIndex",i+1);
      set("spectrumD",d);
      set("spectrumEnergy",energy[i].toFixed(6));
      set("spectrumCount",fmt(allowed+forbidden));
      set("spectrumDim",fmt(8*d*d*m));
      set("spectrumSize",energy.length);
      set("spectrumTask",`Each bank has ${n} states. The two banks and the pointer give ${fmt(m)} device states.${extra ? " The spare states participate in the energy test." : ""}`);
      set("spectrumStatus",(matches.length===1?"Row ":"Rows ")+matches.join(", "));
      set("spectrumWhy",`At this energy the legal words contribute ${fmt(allowed)} ${allowed===1?"state":"states"} and the forbidden words contribute ${fmt(forbidden)}.${i===0?" The ground state is unique.":""}`);
      set("spectrumRule",`Each 1 in the first two places multiplies the number of copies by ${d-1}. A 1 in the last place multiplies it by ${fmt(m-1)}. The list of energies stays fixed. Its mean is 2.5 when each energy counts once.`);
      each("[data-energy-rank]",btn=>btn.setAttribute("aria-pressed",String(+btn.dataset.energyRank===i+1)));
      each("[data-bank-extra]",btn=>btn.setAttribute("aria-pressed",String(+btn.dataset.bankExtra===extra)));
      get("spectrumChart").innerHTML=`<title id="spectrumTitle">Energy ${energy[i].toFixed(6)} in ${matches.join(", ")}. Multiplicity ${allowed+forbidden}.</title>
        <text x="170" y="19">Three penalties per row</text>
        ${rows}<rect x="${X(i)-5.15}" y="31" width="10.3" height="219" stroke="var(--deep)" stroke-width="1.4" rx="3" fill="none"/>
        ${marks}<text x="183" y="285">Energy number</text>`;
    }
    each("[data-energy-rank]",btn=>btn.onclick=()=>{rank.value=btn.dataset.energyRank;render();});
    each("[data-bank-extra]",btn=>btn.onclick=()=>{extra=+btn.dataset.bankExtra;render();});
    ticks.oninput=rank.oninput=render;
    render();
  }
  preparationSpectrum();

  function storageShift() {
    const slider=get("storageN");
    let flat=false;
    function render() {
      const n=+slider.value;
      const heights=ints(n).map(i=>flat?1:(n-i)*(i+1));
      const total=heights.reduce((s,h)=>s+h*h,0);
      const p=heights.map(h=>h*h/total);
      const r=[...p,0], s=[0,...p];
      const moved=r.reduce((sum,v,i)=>sum+Math.max(v-s[i],0),0);
      const overlap=heights.slice(1).reduce((sum,h,i)=>sum+h*heights[i],0)/total;
      const error=(1-overlap)/2;
      const top=Math.max(...p), step=302/(n+1);
      const x=i=>19+(i+.5)*step, y=v=>194-142*v/top;
      const width=Math.min(step*.64,32);
      const marks=r.map((v,i)=>`<rect x="${x(i)-width/2}" y="${y(v)}" width="${width}" height="${194-y(v)}" fill="var(--sea)" rx="1.5"/>`).join("");
      const labels=ints(n+1).filter(i=>i===0||i===n||(i%Math.ceil(n/8)===0&&n-i>=Math.ceil(n/8)));
      get("storageChart").innerHTML=`<title id="storageTitle">${n} levels, ${pct(moved)} of probability displaced by a one-unit shift.</title>
        <text x="170" y="21">Peak probability ${pct(top)}</text>
        <path d="M19 52 H321" class="lab-track"/><path d="M19 194 H321" stroke="#829a92"/>
        ${marks}
        <polyline fill="none" stroke="var(--rust)" stroke-width="1.7" points="${s.map((v,i)=>x(i)+","+y(v)).join(" ")}"/>
        ${s.map((v,i)=>`<circle cx="${x(i)}" cy="${y(v)}" r="3" stroke="var(--rust)" stroke-width="1.8" fill="white"/>`).join("")}
        ${labels.map(i=>`<text x="${x(i)}" y="216">${i}</text>`).join("")}
        <text x="170" y="241">Energy in gap units</text>`;
      set("storageCount",n);
      set("storageShape",flat ? "Every level has equal weight. The two ends reveal the shift." :
        "The amplitudes follow a parabola. Less weight sits at the ends as the ladder grows.");
      set("storageCommon",pct(1-moved));
      set("storageMoved",pct(moved));
      set("storageAmplitude",pct(overlap));
      set("storageError",pct(error));
      set("storageStatus",n===1 ? "The shifted energy is perfectly distinguishable." :
        `The largest probability change is ${pct(moved)}.`);
      set("storageWhy",n===1 ? "There is no common energy between the two distributions. This detector returns a fair coin." :
        `This shift has to fit within four times the square root of the error. That bound is ${(4*Math.sqrt(error)).toFixed(3)}${16*error>=1?" and gives no restriction yet":""}. The distributions still differ at the edges.`);
      each("[data-gap-length]",b=>b.setAttribute("aria-pressed",String(+b.dataset.gapLength===n)));
      each("[data-gap-profile]",b=>b.setAttribute("aria-pressed",String((b.dataset.gapProfile==="flat")===flat)));
    }
    each("[data-gap-length]",b=>b.onclick=()=>{slider.value=b.dataset.gapLength;render();});
    each("[data-gap-profile]",b=>b.onclick=()=>{flat=b.dataset.gapProfile==="flat";render();});
    slider.oninput=render;
    render();
  }
  storageShift();

  function gapCertificate() {
    // Descending powers of X. All arithmetic is integral, degree at most five.
    const factors=[[1,-8,18,-10],[1,-8,16,-2],[1,-12,51,-92,64,-11],
      [1,-13,60,-118,91,-18],[1,-11,38,-44,12],[1,-8,13,-4]];
    const schedule=[[0,7,4],[3,11,6],[5,11,2],[1,19,10],[2,19,2],[4,7,1]];
    const label=i=>"f"+"₀₁₂₃₄₅"[i];
    const mod=(a,p)=>(a%p+p)%p;
    function orbit(i,p) {
      const f=factors[i].slice().reverse(), d=f.length-1;
      function multiply(a,b) {
        const c=Array(2*d-1).fill(0);
        for(let j=0;j<d;j++) for(let l=0;l<d;l++) c[j+l]+=a[j]*b[l];
        for(let j=d-2;j>=0;j--) for(let l=0;l<d;l++) c[j+l]-=c[j+d]*f[l];
        return c.slice(0,d).map(z=>mod(z,p));
      }
      const X=ints(d).map(j=>Number(j===1)), a=[X];
      for(let j=0;j<60;j++) {
        let t=X.map((_,l)=>Number(l===0));
        for(let h=0;h<p;h++) t=multiply(t,a[j]);
        if(t.every((z,l)=>z===X[l])) return a;
        a.push(t);
      }
      throw Error("The polynomial orbit failed to return.");
    }
    function det(A) {
      if(A.length===1) return A[0][0];
      return A[0].reduce((s,v,i)=>s+(i%2?-v:v)*det(A.slice(1).map(row=>row.filter((_,l)=>l!==i))),0);
    }
    const chart=get("arithmeticChart"), slider=get("arithmeticK");
    let index=0;
    function render() {
      const [i,p,proof]=schedule[index], k=+slider.value;
      const a=orbit(i,p), r=a.length, d=a[0].length;
      const A=[ints(d).map(j=>Number(j===0)),...ints(d-1).map(j=>
        a[(j+k)%r].map((v,l)=>mod(v-a[j%r][l],p)))];
      const value=mod(det(A),p);
      const later=schedule.slice(index+1).map(([l])=>[l,orbit(l,p).length]);
      const moving=later.filter(([,period])=>k%period);
      const fixed=later.length-moving.length;
      const pass=value!==0&&!moving.length;
      const x=j=>188+48*(j-(d-1)/2), y=j=>155+43*(j-(d-1)/2);
      const cols=["1","X","X²","X³","X⁴"];
      const head=ints(d).map(j=>`<text x="${x(j)}" y="${y(0)-30}">${cols[j]}</text>`).join("");
      const rows=A.map((row,j)=>`<text x="${x(0)-45}" y="${y(j)+5}">${j===0?"1":"Δ"+(j-1)}</text>`+
        row.map((v,l)=>`<rect x="${x(l)-22}" y="${y(j)-19}" width="44" height="38" rx="4" fill="${v?"#d7ede3":"#f4f4ef"}"/>
          <text x="${x(l)}" y="${y(j)+5}">${v}</text>`).join("")).join("");
      chart.innerHTML=`<title id="arithmeticTitle">${label(i)} after ${k} applications. Determinant ${value} modulo ${p}.</title>
        <text x="170" y="18">${label(i)} · coefficients modulo ${p}</text>${head}${rows}`;
      set("arithmeticRest",later.length ? "The later families return at these intervals. "+later.map(([l,t])=>label(l)+" every "+t).join(", ")+"." : "Last family. Only the rank test remains.");
      set("arithmeticPrime",p);
      set("arithmeticPower",k);
      set("arithmeticDet",value);
      set("arithmeticPeriod",r);
      set("arithmeticFixed",later.length?fixed+" / "+later.length:"None left");
      set("arithmeticStatus",pass?label(i)+" passes both tests.":label(i)+" cannot be isolated here.");
      set("arithmeticWhy",pass ? `The determinant is nonzero modulo ${p}. ${later.length?"All later roots return. ":""}${k===proof?"This is the power used by Lean.":"This power works too."}` :
        (value?"The target passes the rank test. ":k%r ? "The target moves, but its difference rows are dependent. " : "The determinant vanishes because the target also returns. ")+
        (moving.length?"Still moving at this step are the roots of "+moving.map(([l])=>label(l)).join(", ")+".":k%r ? "A nonzero coefficient vector can escape this rank test." : "No difference row remains."));
      each("[data-gap-family]",b=>b.setAttribute("aria-pressed",String(+b.dataset.gapFamily===i)));
      each("[data-gap-step]",b=>{
        const mode=b.dataset.gapStep;
        b.disabled=mode==="short"&&proof===1;
        const target=mode==="chosen"?proof:mode==="short"?proof-1:proof*r;
        b.setAttribute("aria-pressed",String(target===k));
        b.onclick=()=>{slider.value=target;render();};
      });
    }
    each("[data-gap-family]",b=>b.onclick=()=>{
      index=schedule.findIndex(([i])=>i===+b.dataset.gapFamily);
      slider.value=schedule[index][2];
      render();
    });
    slider.oninput=render;
    render();
  }
  gapCertificate();

  function challengeGrid() {
    const width=get("challengeWidth"), height=get("challengeHeight"), power=get("challengePower");
    let same=false;
    function price() {
      const m=+power.value;
      const bound=Math.log2(4.904400287e-29)+9*m;
      const bits=Math.ceil(bound);
      set("challengeError","1 / "+(2**m).toLocaleString("en-US"));
      set("challengePrice",bits>0 ?
        `The dimension bound is about 2^${bound.toFixed(2)}. With a fixed number of qubits this example requires at least ${bits} qubits.` :
        "The dimension bound falls below one here. It gives no useful restriction at this error.");
    }
    function render() {
      const x=+width.value, y=same ? 1 : +height.value;
      const h=same ? x : y;
      height.disabled=same;
      set("challengeX",x);set("challengeY",h);
      set("challengeNote",same ? "The second test now repeats the first on a line. Its moved mass is already accounted for." :
        "Each point is a different energy with equal probability. Compare a horizontal step with a vertical step.");
      set("challengeSize",x*y);set("challengeBound",x*h);
      set("challengeFirst",pct(1/x));set("challengeSecond",pct(1/h));
      const panel=(center,horizontal)=>{
        const scale=Math.min(24,152/x,156/y);
        const dots=[];
        for (let i=0;i<x;i++) for(let j=0;j<y;j++){
          const moved=horizontal?i===0:j===0;
          const cx=center+(i-(x-1)/2)*scale, cy=128-(j-(y-1)/2)*scale;
          dots.push(`<circle cx="${cx}" cy="${cy}" r="${scale*.29}" fill="${moved?"white":"var(--sea)"}" stroke="${moved?"var(--rust)":"var(--sea)"}" stroke-width="1.8"/>`);
        }
        const arrow=horizontal?"Shift right →":"Shift up ↑";
        return `<text x="${center}" y="25">${arrow}</text>${dots.join("")}<text x="${center}" y="231">${horizontal?y:x} of ${x*y} lost</text>`;
      };
      get("challengeChart").innerHTML=`<title id="challengeTitle">${x*y} uniformly occupied energies. First step displaces 1 in ${x} and second step 1 in ${h}.</title>
        <path d="M170 13 V236" class="lab-track"/>${panel(84,true)}${panel(256,same)}`;
      set("challengeStatus",same?"One direction counted twice.":"The product bound is exact.");
      set("challengeWhy",same?(x===1?"One point hides the mistake. Increase the first length.":
        `Multiplying the two reciprocals would demand ${x*x} energies from a line with only ${x}. Independence fails.`):
        `Multiply the two reciprocal fractions. The result, ${x} × ${y} = ${x*y}, counts every occupied energy once.`);
      each("[data-shifts]",b=>b.setAttribute("aria-pressed",String((b.dataset.shifts==="one")===same)));
    }
    each("[data-shifts]",b=>b.onclick=()=>{same=b.dataset.shifts==="one";render();});
    width.oninput=height.oninput=render;
    power.oninput=price;
    render();price();
  }
  challengeGrid();

  // Energies and squared stored-word coordinates of the six legal blocks.
  // Generated by eigh on flag_block in check_clock_stationary.py.
  const readingBlocks = {
    "000": [[0,0.82991351337397,2,2.68889218253402,4.48119430409202],[0.2,0.65847091923336,0,0.1008162755916,0.04071280517504]],
    "001": [[0.13380173749098,1,2,3.21075588095919,4.65544238154983],[0.32081136505715,0.57142857142857,0,0.08031116519432,0.02744889831996]],
    "010": [[0.24996360746793,1.10023482972751,2.54035381630428,3.22044795193418,4.88899979456609],[0.43396528776759,0.45420392519575,0.00412241247171,0.08706059398936,0.0206477805756]],
    "011": [[0.29443631219389,1.23979388639275,2.57434888599465,3.66460123265492,5.22681968276379],[0.5019295953898,0.40107736946247,0.01442569872011,0.072807314683,0.00976002174462]],
    "110": [[0.38950015305819,1.56014485919036,3,3.67084297304949,5.37951201470196],[0.6345193213209,0.28622451947662,0,0.07026319500778,0.00899296419469]],
    "111": [[0.40226481188112,1.68044919502534,3,4,5.91728599309353],[0.65594773723288,0.27848369199764,0,0.0625,0.00306857076948]]
  };
  function stationaryReadings() {
    const block=get("stationaryBlock"), time=get("stationaryTime");
    const x=t=>44+276*t/13, y=p=>186-162*p;
    function render() {
      const [E,w]=readingBlocks[block.value], t=+time.value;
      const lost=w.reduce((z,u)=>z+u*u,0);
      const lamp=s=>{
        const re=w.reduce((z,u,i)=>z+u*Math.cos(.75*E[i]*s),0);
        const im=w.reduce((z,u,i)=>z+u*Math.sin(.75*E[i]*s),0);
        return Math.min(1,re*re+im*im);
      };
      const p=lamp(t);
      const line=ints(391).map(i=>x(i/30).toFixed(2)+","+y(lamp(i/30)).toFixed(2)).join(" ");
      const grid=[0,.5,1].map(q=>`<path d="M44 ${y(q)} H320" class="lab-track"/><text x="19" y="${y(q)+4}">${q*100}%</text>`).join("");
      get("stationaryChart").innerHTML=`<title id="stationaryTitle">At reading ${t}, the joint probability is ${pct(p)}. Losing the marker gives ${pct(lost)}.</title>
        ${grid}${[0,2,4,6,8,10,13].map(i=>`<text x="${x(i)}" y="206">${i}</text>`).join("")}
        <text x="182" y="234">Relative reading τ</text>
        <path d="M44 ${y(lost)} H320" stroke="var(--rust)" stroke-width="2" stroke-dasharray="5 4"/>
        <polyline points="${line}" fill="none" stroke="var(--sea)" stroke-width="3" stroke-linejoin="round"/>
        <path d="M${x(t)} 24 V186" stroke="var(--deep)" stroke-opacity=".55" stroke-dasharray="2 3"/>
        <circle cx="${x(t)}" cy="${y(p)}" r="5.5" fill="var(--sea)" stroke="white" stroke-width="1.6"/>`;
      set("stationaryJoint",pct(p));set("stationaryLost",pct(lost));
      set("stationaryTau",t.toFixed(2));
      set("stationaryStatus",`Reading ${t.toFixed(2)} gives ${pct(p)}.`);
      set("stationaryNote",`The five amplitudes interfere. Dropping their relative phases leaves ${pct(lost)} at every reading. Changing τ to −τ gives the same curve for this initial word.`);
      each("[data-at-time]",b=>b.setAttribute("aria-pressed",String(+b.dataset.atTime===t)));
    }
    each("[data-at-time]",b=>b.onclick=()=>{time.value=b.dataset.atTime;render();});
    block.onchange=time.oninput=render;
    render();
  }
  stationaryReadings();

  function darkPhases([x,y]) {
    const z=1-x-y, l=(y*y-x*x-z*z)/(2*z), h=Math.sqrt(x*x-l*l);
    return [Math.atan2(h,l), Math.atan2(-h,-z-l), 0, 0, 0];
  }
  function concealedBit() {
    const w=readingBlocks["010"][1], [x,y]=w, z=1-x-y;
    const [alpha,beta]=darkPhases(w);
    const turn=get("concealTurn"), lost=w.reduce((s,t)=>s+t*t,0);
    function render() {
      const f=+turn.value/100, a=f*alpha, b=f*beta;
      const u=x*Math.cos(a), v=x*Math.sin(a);
      const r=u+y*Math.cos(b), s=v+y*Math.sin(b), p=f===1?0:(r+z)**2+s*s;
      const point=(u,v)=>`${(45+254*u).toFixed(2)} ${(164-254*v).toFixed(2)}`;
      const origin=point(0,0), end=point(r+z,s);
      const degrees=q=>(180*q/Math.PI).toFixed(2)+"°";
      get("concealChart").innerHTML=`<title id="concealTitle">Three arrows give joint light probability ${pct(p)}. The two individual states stay fixed.</title>
        <defs><marker id="turnHead" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="4" markerHeight="4" orient="auto"><path d="M0 0 L10 5 L0 10 Z" fill="var(--sea)"/></marker></defs>
        <path d="M10 164 H322 M45 18 V196" class="lab-track"/>
        <path d="M${origin} L${point(u,v)} L${point(r,s)} L${end}" stroke="var(--sea)" stroke-width="3.6" fill="none" marker-mid="url(#turnHead)" marker-end="url(#turnHead)"/>
        <path d="M${origin} L${end}" stroke="var(--rust)" stroke-width="2.4" stroke-dasharray="4 4"/>
        <circle cx="45" cy="164" r="5" fill="var(--deep)"/>
        <circle cx="${45+254*(r+z)}" cy="${164-254*s}" r="7" stroke="var(--rust)" stroke-width="2.5" fill="none"/>
        <text x="45" y="207">0</text><text x="299" y="207">1</text>
        <text x="170" y="233">Joint probability ${pct(p)}</text>`;
      set("concealPct",turn.value+"%");set("concealFirst",degrees(a));set("concealSecond",degrees(b));
      set("concealJoint",pct(p));set("concealLost",pct(lost));
      set("concealStatus",f===1?"The triangle closes.":f===0?"All three arrows align.":"The two long arrows are separating.");
      set("concealNote",`The joint light is on with probability ${pct(p)}. Discard the marker and the probability stays at ${pct(lost)}.`);
      each("[data-turn-bit]",b=>b.setAttribute("aria-pressed",String(+b.dataset.turnBit===+turn.value)));
    }
    each("[data-turn-bit]",b=>b.onclick=()=>{turn.value=b.dataset.turnBit;render();});
    turn.oninput=render;
    render();
  }
  concealedBit();

  function sampleClock() {
    // Rows from check_clock_sampling.records(), rounded for display.
    // The columns are time, weight and the two conditional lamp probabilities.
    const rows=[
      [0,0.1071631728895,1,0],
      [1.3716407979171,0.0585060977181,0.4553053328165,0.4224845705742],
      [1.7348108822279,0.0162036649437,0.4104064263014,0.49865858121],
      [1.8828259172543,0.0589737548351,0.3871908554085,0.5211434115941],
      [3.9016160000967,0.0667372317017,0.0290152649748,0.9337779279241],
      [3.9109779987849,0.0149177801287,0.0298461275553,0.9304751336458],
      [4.4924021512969,0.0211683595734,0.0605185342958,0.5755689014275],
      [4.5239988696866,0.0102136870359,0.0626573625413,0.556902930194],
      [5.8537548180342,0.0286029461294,0.5625531362595,0.232373929462],
      [5.8616175157777,0.1086489695858,0.5665009519569,0.2308204079684],
      [7.0840328376837,0.0709205645448,0.6749830477382,0.0143016822021],
      [7.1314225621303,0.00248999958,0.659255685283,0.0164184558753],
      [10.2984568261673,0.0305399784273,0.0548193480365,0.8893851971982],
      [11.4206137959867,0.0172693971153,0.0120257380431,0.5942958886167],
      [11.4416812643771,0.103147855415,0.0143291088737,0.5978465205086],
      [13.2378208430253,0.082218638716,0.4452118220921,0.1830334682296],
      [15.768900223992,0.0264803049054,0.527141793909,0.2948047579991],
      [15.875030409449,0.065228456013,0.4921456514379,0.3414108128721],
      [17.3986496284011,0.0993084514664,0.2191109013821,0.5828618205989],
      [18.0758576791438,0.0017737583497,0.0285692942829,0.8127073845917],
      [18.3042740388512,0.0094869309258,0.0078028567702,0.9198533385627]
    ];
    const input=get("samplingRow"), x=i=>48+13.3*i, y=p=>186-157*p;
    const best=.5+rows.reduce((s,[,p,u,v])=>s+p*Math.abs(u-v),0)/2;
    const compare=.5+rows[0][1];
    function render() {
      const k=+input.value-1, [t,p,u,v]=rows[k];
      const grid=[0,.5,1].map(a=>`<path d="M39 ${y(a)} H326" class="lab-track"/><text x="18" y="${y(a)+4}">${100*a}%</text>`).join("");
      const dots=rows.map(([,,a,b],i)=>`<g opacity="${k===i?1:.72}">
        <path d="M${x(i)-2} ${y(a)} L${x(i)+2} ${y(b)}" stroke="var(--deep)" stroke-width="1.2"/>
        <circle cx="${x(i)-2}" cy="${y(a)}" r="${k===i?5:3.6}" fill="var(--sea)"/>
        <circle cx="${x(i)+2}" cy="${y(b)}" r="${k===i?5:3.6}" fill="var(--rust)"/>
        </g>`).join("");
      get("samplingChart").innerHTML=`<title id="samplingTitle">Conditional lamp probabilities at label ${k+1} are ${pct(u)} for bright and ${pct(v)} for dark.</title>
        <rect x="${x(k)-7}" y="18" width="14" height="181" rx="4" fill="var(--sea)" opacity=".17"/>
        ${grid}${dots}
        ${[0,5,10,15,20].map(i=>`<text x="${x(i)}" y="215">${i+1}</text>`).join("")}
        <text x="178" y="238">Label in time order</text>`;
      set("samplingIndex",`${k+1} of 21`);set("samplingTime",t.toFixed(4));
      set("samplingMass",pct(p));set("samplingBright",pct(u));set("samplingDark",pct(v));
      set("samplingStatus",`For label ${k+1}, light favors the ${u>v?"bright":"dark"} word.`);
      set("samplingNote",`Across all trials, either answer alone scores 50%. Reversing the guess except at zero scores ${pct(compare)}. Choosing the more likely word for each pair scores ${pct(best)}.`);
      each("[data-sample-row]",b=>b.setAttribute("aria-pressed",String(+b.dataset.sampleRow===k+1)));
    }
    each("[data-sample-row]",b=>b.onclick=()=>{input.value=b.dataset.sampleRow;render();});
    input.oninput=render;
    render();
  }
  sampleClock();

  function windowRule() {
    // The 373 distances verified by check_clock_window, folded by sign.
    // Each entry gives the number of distances and their total probability.
    const bins=[
      [4,0.0016026974309],
      [5,0.0036153771164],
      [5,0.006047918867],
      [13,0.0206599175409],
      [16,0.025949996868],
      [36,0.12388046812],
      [44,0.172430998189],
      [33,0.0936970135358],
      [12,0.019333881492],
      [23,0.0621528104724],
      [26,0.0824320554492],
      [30,0.047135894118],
      [9,0.0159046437362],
      [1,0.000686383574213],
      [6,0.00593962340289],
      [0,0],
      [8,0.0112945415597],
      [0,0],
      [6,0.00597436289818],
      [1,0.00113061285515],
      [6,0.00779531787975],
      [27,0.0704834275401],
      [36,0.135988255007],
      [26,0.085863802347]
    ];
    const strength=get("windowStrength"), band=get("windowBand");
    const x=i=>42+11.7*i, y=p=>187-790*p;
    const bound=n=>(n/1e7).toFixed(7).replace(/0+$/,"");
    function render() {
      const a=+strength.value, k=+band.value-1, [n,p]=bins[k], width=539.333445/(a*bins.length);
      const labels=2*n-(k===0?1:0);
      const grid=[0,.1,.2].map(u=>`<path class="lab-track" d="M38 ${y(u)} H327"/><text x="17" y="${y(u)+4}">${u*100}%</text>`).join("");
      const bars=bins.map(([,q],i)=>`<rect x="${x(i)+1}" y="${y(q)}" width="9.7" height="${790*q}" fill="${i===k?"var(--rust)":"var(--sea)"}" rx=".8"/>`).join("");
      get("windowChart").innerHTML=`<title id="windowTitle">Band ${k+1} contains ${labels} time labels with ${pct(p)} probability.</title>
        ${grid}<rect x="${x(k)}" y="16" width="11.7" height="180" fill="var(--rust)" opacity=".16"/>
        ${bars}${[0,6,12,18,24].map(i=>`<text x="${x(i)}" y="212">${(i*width).toFixed(0)}</text>`).join("")}
        <text x="177" y="238">Distance from midpoint</text>`;
      set("windowA",a.toFixed(2));set("windowIndex",`${k+1} of 24`);
      set("windowLow",bound(Math.floor(10786668800/a)));
      set("windowHigh",bound(Math.ceil(10786668900/a)));
      set("windowCount",String(labels));set("windowMass",pct(p));
      set("windowStatus",`Distance ${(k*width).toFixed(3)} to ${((k+1)*width).toFixed(3)}.`);
      set("windowNote",n?`This band contains ${labels} of 745 time labels. Together they account for ${pct(p)} of the outcomes.`:"This part of the clock has no labels. Exact evolution is sampled only at the supported times.");
      each("[data-window-bin]",b=>b.setAttribute("aria-pressed",String(+b.dataset.windowBin===k+1)));
    }
    each("[data-window-bin]",b=>b.onclick=()=>{band.value=b.dataset.windowBin;render();});
    strength.oninput=band.oninput=render;
    render();
  }
  windowRule();

  function recurrence() {
    // Each row from check_clock_recurrence.example() gives time, mass and
    // conditional light. Rounding affects only the display.
    const rows=[
      [24.815323537,0.007144212,0.1],
      [26.186964335,0.003900407,0.008817918],
      [26.550134419,0.001080244,0.088760982],
      [26.698149454,0.003931584,0.145196907],
      [28.716939537,0.004449149,0.593124384],
      [28.726301536,0.000994519,0.5963363],
      [29.307725688,0.001411224,0.874074067],
      [29.339322407,0.000680912,0.889543832],
      [30.669078355,0.001906863,0.489241591],
      [30.676941053,0.007243265,0.486447949],
      [31.899356375,0.004728038,0.291894021],
      [31.946746099,0.000166,0.277894386],
      [35.113780363,0.002035999,0.420154407],
      [36.235937333,0.001151293,0.798237558],
      [36.257004802,0.006876524,0.797870582],
      [38.05314438,0.005481243,0.791079939],
      [40.584223761,0.001765354,0.010155089],
      [40.690353947,0.004348564,0.005034972],
      [42.213973166,0.006620563,0.373024704],
      [42.891181216,0.000118251,0.443230501],
      [43.119597576,0.000632462,0.498065083],
      [59.069942852,0.007144212,0.9],
      [60.44158365,0.003900407,0.420172238],
      [60.804753734,0.001080244,0.387103434],
      [60.952768769,0.003931584,0.388908768],
      [62.971558852,0.004449149,0.022397262],
      [62.980920851,0.000994519,0.023495356],
      [63.562345003,0.001411224,0.09167187],
      [63.593941722,0.000680912,0.093096523],
      [64.92369767,0.001906863,0.560057057],
      [64.931560368,0.007243265,0.564826471],
      [66.15397569,0.004728038,0.758313433],
      [66.201365414,0.000166,0.749956431],
      [69.368399678,0.002035999,0.069370518],
      [70.490556648,0.001151293,0.00175844],
      [70.511624116,0.006876524,0.00256349],
      [72.307763695,0.005481243,0.422301682],
      [74.838843076,0.001765354,0.636618392],
      [74.944973262,0.004348564,0.563579383],
      [76.46859248,0.006620563,0.239053095],
      [77.145800531,0.000118251,0.035228498],
      [77.374216891,0.000632462,0.008985417],
      [79.624641264,0.007144212,0.5],
      [80.996282062,0.003900407,0.731629871],
      [81.359452146,0.001080244,0.673368111],
      [81.507467181,0.003931584,0.651366254],
      [83.526257264,0.004449149,0.209222759],
      [83.535619263,0.000994519,0.20477335],
      [84.117043415,0.001411224,0.066105928],
      [84.148640134,0.000680912,0.06309067],
      [85.478396082,0.001906863,0.016624507],
      [85.48625878,0.007243265,0.017629751],
      [86.708674102,0.004728038,0.449974374],
      [86.756063826,0.000166,0.45387977],
      [89.92309809,0.002035999,0.465082049],
      [91.04525506,0.001151293,0.316970098],
      [91.066322529,0.006876524,0.31160931],
      [92.862462107,0.005481243,0.065896633],
      [95.393541488,0.001765354,0.790874889],
      [95.499671674,0.004348564,0.776534891],
      [97.023290893,0.006620563,0.686434465],
      [97.700498943,0.000118251,0.603726137],
      [97.928915303,0.000632462,0.460882826],
      [101.035230868,0.007144212,0.3],
      [102.406871666,0.003900407,0.494083569],
      [102.77004175,0.001080244,0.656828104],
      [102.918056785,0.003931584,0.731244046],
      [104.936846868,0.004449149,0.382889577],
      [104.946208867,0.000994519,0.37963476],
      [105.527633019,0.001411224,0.328152862],
      [105.559229738,0.000680912,0.328233892],
      [106.888985686,0.001906863,0.010194597],
      [106.896848384,0.007243265,0.00959447],
      [108.119263706,0.004728038,0.12399642],
      [108.16665343,0.000166,0.128244737],
      [111.333687694,0.002035999,0.649809081],
      [112.455844664,0.001151293,0.625940468],
      [112.476912132,0.006876524,0.617092744],
      [114.273051711,0.005481243,0.019796246],
      [116.804131092,0.001765354,0.469766015],
      [116.910261278,0.004348564,0.462282499],
      [118.433880496,0.006620563,0.911646535],
      [119.111088547,0.000118251,0.710114016],
      [119.339504907,0.000632462,0.584266981],
      [124.342302961,0.007144212,0.7],
      [125.713943759,0.003900407,0.670920808],
      [126.077113844,0.001080244,0.668604893],
      [126.225128879,0.003931584,0.669695208],
      [128.243918961,0.004449149,0.082485994],
      [128.25328096,0.000994519,0.080186324],
      [128.834705113,0.001411224,0.033875391],
      [128.866301831,0.000680912,0.032714443],
      [130.196057779,0.001906863,0.103657585],
      [130.203920477,0.007243265,0.106170551],
      [131.426335799,0.004728038,0.51983898],
      [131.473725523,0.000166,0.516126251],
      [134.640759788,0.002035999,0.35760805],
      [135.762916757,0.001151293,0.205675108],
      [135.783984226,0.006876524,0.198704843],
      [137.580123804,0.005481243,0.111895386],
      [140.111203185,0.001765354,0.746554424],
      [140.217333371,0.004348564,0.711717935],
      [141.74095259,0.006620563,0.64446318],
      [142.41816064,0.000118251,0.409455168],
      [142.646577,0.000632462,0.269871187],
      [147.660975969,0.007144212,0.9],
      [149.032616767,0.003900407,0.532434833],
      [149.395786852,0.001080244,0.370318532],
      [149.543801887,0.003931584,0.322991219],
      [151.56259197,0.004449149,0.014448041],
      [151.571953968,0.000994519,0.01510946],
      [152.153378121,0.001411224,0.081275042],
      [152.184974839,0.000680912,0.085439211],
      [153.514730787,0.001906863,0.399064913],
      [153.522593485,0.007243265,0.403479705],
      [154.745008807,0.004728038,0.81622268],
      [154.792398532,0.000166,0.797286065],
      [157.959432796,0.002035999,0.053423052],
      [159.081589765,0.001151293,0.000167446],
      [159.102657234,0.006876524,0.000126428],
      [160.898796812,0.005481243,0.531397937],
      [163.429876193,0.001765354,0.700028218],
      [163.536006379,0.004348564,0.648866378],
      [165.059625598,0.006620563,0.246350393],
      [165.736833649,0.000118251,0.082678984],
      [165.965250008,0.000632462,0.030117932],
      [168.493291668,0.007144212,0.5],
      [169.864932466,0.003900407,0.712003224],
      [170.228102551,0.001080244,0.626839841],
      [170.376117586,0.003931584,0.63049128],
      [172.394907669,0.004449149,0.187916967],
      [172.404269667,0.000994519,0.183378419],
      [172.98569382,0.001411224,0.024637185],
      [173.017290538,0.000680912,0.022949399],
      [174.347046487,0.001906863,0.055711857],
      [174.354909184,0.007243265,0.057762637],
      [175.577324506,0.004728038,0.507149137],
      [175.624714231,0.000166,0.51912807],
      [178.791748495,0.002035999,0.44925457],
      [179.913905464,0.001151293,0.216201646],
      [179.934972933,0.006876524,0.213581268],
      [181.731112512,0.005481243,0.092815253],
      [184.262191892,0.001765354,0.894431605],
      [184.368322078,0.004348564,0.860777137],
      [185.891941297,0.006620563,0.678954915],
      [186.569149348,0.000118251,0.488482178],
      [186.797565707,0.000632462,0.386902268],
      [190.401554605,0.007144212,0.5],
      [191.773195403,0.003900407,0.70417795],
      [192.136365488,0.001080244,0.909992441],
      [192.284380523,0.003931584,0.960868771],
      [194.303170605,0.004449149,0.258729607],
      [194.312532604,0.000994519,0.257313958],
      [194.893956757,0.001411224,0.179735579],
      [194.925553475,0.000680912,0.174039591],
      [196.255309423,0.001906863,0.069661123],
      [196.263172121,0.007243265,0.07092423],
      [197.485587443,0.004728038,0.262083917],
      [197.532977167,0.000166,0.277920041],
      [200.700011431,0.002035999,0.689121589],
      [201.822168401,0.001151293,0.257727598],
      [201.84323587,0.006876524,0.248013135],
      [203.639375448,0.005481243,0.003145106],
      [206.170454829,0.001765354,0.572813852],
      [206.276585015,0.004348564,0.585672543],
      [207.800204234,0.006620563,0.726688421],
      [208.477412284,0.000118251,0.392299483],
      [208.705828644,0.000632462,0.339733572],
      [211.186385504,0.007144212,0.1],
      [212.558026302,0.003900407,0.369142704],
      [212.921196386,0.001080244,0.548206494],
      [213.069211421,0.003931584,0.627302878],
      [215.088001504,0.004449149,0.611132823],
      [215.097363503,0.000994519,0.613113575],
      [215.678787655,0.001411224,0.655119276],
      [215.710384374,0.000680912,0.648083915],
      [217.040140322,0.001906863,0.09174963],
      [217.04800302,0.007243265,0.08943247],
      [218.270418342,0.004728038,0.0010841],
      [218.317808066,0.000166,0.000895844],
      [221.48484233,0.002035999,0.733765069],
      [222.6069993,0.001151293,0.745664215],
      [222.628066768,0.006876524,0.730426819],
      [224.424206347,0.005481243,0.163958197],
      [226.955285728,0.001765354,0.218185052],
      [227.061415913,0.004348564,0.252925739],
      [228.585035132,0.006620563,0.890330955],
      [229.262243183,0.000118251,0.677453731],
      [229.490659543,0.000632462,0.592073217],
      [236.200432295,0.007144212,0.7],
      [237.572073093,0.003900407,0.625335624],
      [237.935243178,0.001080244,0.403899287],
      [238.083258213,0.003931584,0.351942153],
      [240.102048295,0.004449149,0.014223564],
      [240.111410294,0.000994519,0.013992737],
      [240.692834447,0.001411224,0.095433363],
      [240.724431165,0.000680912,0.102676817],
      [242.054187113,0.001906863,0.324223701],
      [242.062049811,0.007243265,0.328028674],
      [243.284465133,0.004728038,0.868918124],
      [243.331854857,0.000166,0.87654348],
      [246.498889122,0.002035999,0.117426874],
      [247.621046091,0.001151293,0.004781463],
      [247.64211356,0.006876524,0.004770427],
      [249.438253138,0.005481243,0.519720345],
      [251.969332519,0.001765354,0.897103982],
      [252.075462705,0.004348564,0.850442701],
      [253.599081924,0.006620563,0.241834588],
      [254.276289974,0.000118251,0.096932815],
      [254.504706334,0.000632462,0.05208061],
      [256.806880984,0.007144212,0.3],
      [258.178521782,0.003900407,0.876086515],
      [258.541691866,0.001080244,0.835976594],
      [258.689706901,0.003931584,0.78611573],
      [260.708496984,0.004449149,0.39493049],
      [260.717858983,0.000994519,0.389274888],
      [261.299283135,0.001411224,0.11203949],
      [261.330879853,0.000680912,0.102778279],
      [262.660635802,0.001906863,0.00658472],
      [262.6684985,0.007243265,0.006685095],
      [263.890913821,0.004728038,0.409181669],
      [263.938303546,0.000166,0.432471392],
      [267.10533781,0.002035999,0.705809836],
      [268.22749478,0.001151293,0.248848038],
      [268.248562248,0.006876524,0.247807903],
      [270.044701827,0.005481243,0.037905368],
      [272.575781208,0.001765354,0.807255664],
      [272.681911393,0.004348564,0.830789174],
      [274.205530612,0.006620563,0.562524613],
      [274.882738663,0.000118251,0.630310998],
      [275.111155023,0.000632462,0.596955728],
      [280.493156547,0.007144212,0.7],
      [281.864797345,0.003900407,0.734951281],
      [282.227967429,0.001080244,0.479744928],
      [282.375982464,0.003931584,0.386405222],
      [284.394772547,0.004449149,0.010482153],
      [284.404134546,0.000994519,0.010035028],
      [284.985558698,0.001411224,0.067869298],
      [285.017155416,0.000680912,0.075406267],
      [286.346911365,0.001906863,0.267332974],
      [286.354774063,0.007243265,0.269831822],
      [287.577189384,0.004728038,0.871824527],
      [287.624579109,0.000166,0.87462982],
      [290.791613373,0.002035999,0.134073776],
      [291.913770343,0.001151293,0.001890243],
      [291.934837811,0.006876524,0.00198982],
      [293.73097739,0.005481243,0.540705751],
      [296.262056771,0.001765354,0.873776359],
      [296.368186956,0.004348564,0.857981463],
      [297.891806175,0.006620563,0.214858537],
      [298.569014226,0.000118251,0.119885757],
      [298.797430586,0.000632462,0.063913444],
      [317.139453942,0.007144212,0.9],
      [318.51109474,0.003900407,0.603052171],
      [318.874264824,0.001080244,0.550442673],
      [319.022279859,0.003931584,0.546931628],
      [321.041069942,0.004449149,0.007527964],
      [321.050431941,0.000994519,0.007327077],
      [321.631856093,0.001411224,0.003193755],
      [321.663452812,0.000680912,0.003561395],
      [322.99320876,0.001906863,0.34689986],
      [323.001071458,0.007243265,0.351763955],
      [324.22348678,0.004728038,0.572661086],
      [324.270876504,0.000166,0.566668862],
      [327.437910768,0.002035999,0.188558773],
      [328.560067738,0.001151293,0.032706492],
      [328.581135207,0.006876524,0.02942689],
      [330.377274785,0.005481243,0.264360845],
      [332.908354166,0.001765354,0.676432796],
      [333.014484352,0.004348564,0.65092547],
      [334.538103571,0.006620563,0.470260069],
      [335.215311621,0.000118251,0.130791134],
      [335.443727981,0.000632462,0.049317094],
      [337.222760138,0.007144212,0.1],
      [338.594400936,0.003900407,0.658096968],
      [338.95757102,0.001080244,0.597870883],
      [339.105586055,0.003931584,0.571865305],
      [341.124376138,0.004449149,0.661051615],
      [341.133738137,0.000994519,0.656424916],
      [341.715162289,0.001411224,0.328851026],
      [341.746759007,0.000680912,0.312811306],
      [343.076514956,0.001906863,0.095710213],
      [343.084377654,0.007243265,0.093932541],
      [344.306792975,0.004728038,0.105708924],
      [344.3541827,0.000166,0.116300211],
      [347.521216964,0.002035999,0.721706888],
      [348.643373934,0.001151293,0.547576259],
      [348.664441402,0.006876524,0.545832767],
      [350.460580981,0.005481243,0.009758092],
      [352.991660362,0.001765354,0.564229107],
      [353.097790547,0.004348564,0.613205283],
      [354.621409766,0.006620563,0.73012488],
      [355.298617817,0.000118251,0.866088504],
      [355.527034177,0.000632462,0.805198531],
      [360.123943406,0.007144212,0.3],
      [361.495584204,0.003900407,0.928337467],
      [361.858754289,0.001080244,0.942664795],
      [362.006769324,0.003931584,0.887882641],
      [364.025559406,0.004449149,0.453032955],
      [364.034921405,0.000994519,0.450894149],
      [364.616345558,0.001411224,0.22810655],
      [364.647942276,0.000680912,0.212647325],
      [365.977698224,0.001906863,0.006941563],
      [365.985560922,0.007243265,0.006926173],
      [367.207976244,0.004728038,0.267038942],
      [367.255365968,0.000166,0.288798616],
      [370.422400233,0.002035999,0.78446214],
      [371.544557202,0.001151293,0.239584126],
      [371.565624671,0.006876524,0.232149366],
      [373.361764249,0.005481243,0.020641176],
      [375.89284363,0.001765354,0.672145262],
      [375.998973816,0.004348564,0.745288984],
      [377.522593035,0.006620563,0.582342775],
      [378.199801086,0.000118251,0.554491286],
      [378.428217445,0.000632462,0.528719193]
    ];
    const input=get("recurrencePick"), x=t=>47+.718*t, y=p=>188-161*p;
    const dots=rows.map(([t,,p])=>`<circle cx="${x(t)}" cy="${y(p)}" r="1.9"/>`).join("");
    const overall=rows.reduce((s,[,q,p])=>s+q*p,0);
    const grid=[0,.5,1].map(p=>`<path class="lab-track" d="M45 ${y(p)} H324"/><text x="20" y="${y(p)+4}">${100*p}%</text>`).join("");
    const ticks=[0,90,180,270,360].map(t=>`<text x="${x(t)}" y="211">${t}</text>`).join("");
    let group=0;
    function render() {
      const chosen=ints(5).map(i=>rows[21*(group+3*i)]);
      const label=chosen.map(([,,p])=>Math.round(100*p)+"%").join(" → ");
      const k=+input.value-1, [t,q,p]=chosen[k];
      const path=chosen.map(([t,,p])=>[x(t),y(p)].join(",")).join(" ");
      const show=chosen.map(([t,,p])=>`<circle cx="${x(t)}" cy="${y(p)}" r="4.5"/>`).join("");
      const mass=chosen.reduce((s,[,q])=>s+q,0);
      get("recurrenceChart").innerHTML=`<title id="recurrenceTitle">Light probability at all 315 times. Highlighted readings give ${label}.</title>
        ${grid}${ticks}<text x="184" y="237">Time label</text>
        <g fill="var(--sea)" opacity=".46">${dots}</g>
        <polyline points="${path}" stroke="var(--rust)" stroke-width="2.5" fill="none"/>
        <g fill="var(--rust)">${show}</g>
        <circle cx="${x(t)}" cy="${y(p)}" r="8" fill="none" stroke="var(--rust)" stroke-width="2"/>`;
      set("recurrenceIndex",`${k+1} of 5`);
      set("recurrenceTime",t.toFixed(3));set("recurrenceLit",pct(p));
      set("recurrenceWeight",(q*100).toFixed(3)+"%");set("recurrenceAll",pct(overall));
      set("recurrenceStatus",label);
      set("recurrenceNote",`These five readings account for ${pct(mass)} of trials. All three groups use the same state and the same 630 joint outcomes.`);
      each("[data-trend]",b=>b.setAttribute("aria-pressed",String(+b.dataset.trend===group)));
    }
    each("[data-trend]",b=>b.onclick=()=>{group=+b.dataset.trend;render();});
    input.oninput=render;
    render();
  }
  recurrence();

  function onset() {
    const rarity = get("onsetRarity"), time = get("onsetTime");
    const x = i => 48 + 270*i/400, y = p => 196 - 163*p;
    const phase = i => Math.PI*(i/400 - 1);
    const grid = [0,.25,.5,.75,1].map(p =>
      `<path class="lab-track" d="M46 ${y(p)} H321"/><text x="21" y="${y(p)+4}">${100*p}%</text>`).join("");
    function render() {
      const n = 2 ** +rarity.value, yes = 1/n, k = +time.value;
      const kept = i => yes + (1 - Math.cos(phase(i)))/4;
      const conditional = i => yes/kept(i);
      const line = f => ints(401).map(i => x(i).toFixed(2)+","+y(f(i)).toFixed(3)).join(" ");
      const label = k === 400 ? "0" : k === 0 ? "−π" : k === 200 ? "−π/2" : "−"+(1-k/400).toFixed(4)+"π";
      get("onsetChart").innerHTML = `<title id="onsetTitle">At ${label}, ${pct(kept(k))} of trials are kept. Of those, ${pct(conditional(k))} report yes.</title>
        <rect x="48" y="33" width="135" height="163" fill="var(--sea)" opacity=".09"/>
        <text x="115" y="18">Earlier interval</text>
        ${grid}
        <text x="48" y="217">−π</text><text x="183" y="217">−π/2</text>
        <text x="318" y="217">0</text><text x="183" y="240">Time label</text>
        <polyline id="onsetKeptCurve" points="${line(kept)}" stroke="var(--sea)" stroke-width="2.4" stroke-dasharray="5 3" fill="none"/>
        <polyline id="onsetYesCurve" points="${line(conditional)}" stroke="var(--rust)" stroke-width="2.6" fill="none"/>
        <path d="M${x(k)} 25 V200" stroke="var(--deep)" opacity=".55"/>
        <rect x="${x(k)-4}" y="${y(kept(k))-4}" width="8" height="8" fill="var(--sea)"/>
        <circle cx="${x(k)}" cy="${y(conditional(k))}" r="5" stroke="var(--rust)" stroke-width="2.6" fill="white"/>`;
      set("onsetPhase",label);
      set("onsetFraction","1 in "+n);
      rarity.setAttribute("aria-valuetext","1 in "+n);
      time.setAttribute("aria-valuetext",label);
      set("onsetKeep",pct(kept(k)));
      set("onsetConditional",pct(conditional(k)));
      set("onsetJoint",pct(yes));
      set("onsetEarlier",pct(conditional(200)));
      set("onsetStatus","At zero, every kept trial says yes.");
      set("onsetNote",`On average it takes ${n} trials at zero to keep one. Across all trials the yes probability stays at ${pct(yes)} for every time.`);
      each("[data-onset]", b => b.setAttribute("aria-pressed", String(+b.dataset.onset === k)));
    }
    each("[data-onset]", b => b.onclick = () => {time.value = b.dataset.onset; render();});
    time.oninput = rarity.oninput = render;
    render();
  }
  onset();

  function resolution() {
    const input = get("resolutionBits"), {short, long} = clocks.decoding;
    const groups = k => Math.min(745, 2**k);
    const delta = k => 100 * (short[k] - long[k]);
    const x = k => 45 + 26.8*k, y = d => 169 - 34*d;
    const grid = [-1, 0, 1, 2, 3, 4].map(d =>
      `<path class="lab-track" d="M32 ${y(d)} H329"/><text x="15" y="${y(d)+4}">${d<0?"−1":d}</text>`).join("");
    function render() {
      const k = +input.value, lead = Math.abs(delta(k)).toFixed(3);
      const winner = delta(k) > 0 ? "Shorter" : "Longer";
      const message = `${winner} wins by ${lead} percentage points.`;
      const bars = ints(11).map(i => {
        const d = delta(i), top = Math.min(y(d),y(0)), color = d > 0 ? "var(--sea)" : "var(--rust)";
        const tip = d > 0 ? -1 : 1;
        const line = `M${x(i)} ${y(d)+tip*6} l-4 ${-tip*6} h8 Z`;
        return `<rect data-bin="${i}" x="${x(i)-8}" y="${top}" width="16" height="${Math.abs(d)*34}"
          fill="${color}" opacity="${i===k?1:.66}" />
          <path d="${line}" fill="${color}" stroke="${i===k?"var(--deep)":color}" stroke-width="1"/>
          ${i%2 === 0?`<text x="${x(i)}" y="221">${groups(i)}</text>`:""}`;
      }).join("");
      get("resolutionChart").innerHTML = `<title id="resolutionTitle">${groups(k)} earlier groups. ${message}</title>
        <text x="174" y="16">Shorter minus longer, in points</text>
        <rect x="${x(k)-12}" y="25" width="24" height="182" rx="4" fill="var(--sea)" opacity=".11"/>
        ${grid}${bars}
        <path d="M32 169 H329" stroke="var(--deep)" stroke-width="1.3"/>
        <text x="178" y="242">Earlier time groups</text>`;
      input.setAttribute("aria-valuetext", k===0?"One earlier group":groups(k)+" earlier groups");
      set("resolutionGroups",String(groups(k)));
      set("resolutionShort",pct(short[k]));
      set("resolutionLong",pct(long[k]));
      set("resolutionLead",lead);
      set("resolutionCost",String(k));
      set("resolutionStatus",message);
      set("resolutionNote",k===0?"With only earlier versus zero, the more probable target gives the longer schedule an advantage.":
        k===1?"Two groups narrow the lead. Try four to see the ranking change.":
        k===10?"The shorter schedule gives the better full record, even though its target is less frequent.":
        "The shorter schedule pulls ahead when the decoder can distinguish different earlier answers.");
      each("[data-resolution]", b => b.setAttribute("aria-pressed", String(+b.dataset.resolution===k)));
    }
    each("[data-resolution]", b => b.onclick = () => {input.value = b.dataset.resolution; render();});
    input.oninput = render;
    render();
  }
  resolution();

  function cutLab() {
    const input = get("cutIndex"), schedule = get("cutSchedule"), chart = get("cutChart");
    let direct = true, rows, peak, designed, balanced, early, late, fixedIndex, full, y;
    const X = k => 41 + 284*k/rows.length;
    const before = millions => rows.filter(row => BigInt(row[0]) < millions*100000000000000n).length;
    const bias = k => k ? rows[k-1][2]/1e9 : 0;
    const percentage = p => (100*p).toFixed(3) + "%";
    const status = (p, isEarly) => (isEarly ? "Earlier direct" : "Later direct") + " gives " + percentage(p) + ".";
    function select() {
      rows = clocks.cuts[schedule.value];
      designed = ["direct","reverse"].includes(schedule.value);
      balanced = schedule.value === "balanced";
      input.max = rows.length;
      set("cutBest",balanced ? "−830M · Earlier direct" : "Best cut and rule");
      set("cutFixed",balanced ? "−225M · Later direct" : "Cut at −550 million");
      // Recover the full-label score from successive differences of cumulative bias.
      peak = 0;
      full = .5;
      for (let k = 1; k <= rows.length; k++) {
        if (Math.abs(bias(k)) > Math.abs(bias(peak))) peak = k;
        full += Math.abs(bias(k)-bias(k-1))/2;
      }
      fixedIndex = before(-550n);
      early = before(-830n);
      late = before(-225n);
      input.value = balanced ? (direct ? early : late) : peak;
      const tick = designed ? .2 : balanced ? .1 : .02;
      y = p => 123-40*(p-.5)/tick;
      const path = sign => ints(rows.length+1).map(k =>
        (k?"L":"M")+X(k).toFixed(2)+" "+y(.5+sign*bias(k)).toFixed(2)).join("");
      const grid = [-2,-1,0,1,2].map(n => {
        const p = .5+n*tick;
        return `<path d="M38 ${y(p)}H325" class="lab-track"/>
          <text x="19" font-size="14" y="${y(p)+4}">${Math.round(100*p)}%</text>`;
      }).join("");
      chart.innerHTML = `<title id="cutTitle"></title>
        <text x="176" y="17">Correct guesses by cutoff</text>
        ${grid}<path d="M38 123H325" stroke="var(--deep)" opacity=".5"/>
        <path d="${path(1)}" stroke="var(--sea)" fill="none" stroke-width="2.3"/>
        <path d="${path(-1)}" stroke="var(--rust)" fill="none" stroke-width="2.1" stroke-dasharray="5 3"/>
        <g id="cutMarker"></g>
        <text x="41" y="233">0</text><text x="319" y="233">${rows.length}</text>
        <text x="181" y="233">Earlier readings</text>`;
      render();
    }
    function render() {
      const k = +input.value, v = bias(k), m = k ? rows[k-1][1]/1e9 : 0;
      const chosen = .5+(direct?v:-v), best = .5+Math.abs(bias(peak));
      const message = status(chosen,direct);
      const x = X(k), lit = y(.5+v), dark = y(.5-v);
      const solid = `<circle cx="${x}" cy="${lit}" r="5.3" fill="var(--sea)"/>`;
      const diamond = `<path d="M${x} ${dark-6.5}l6.5 6.5-6.5 6.5-6.5-6.5Z" fill="var(--rust)"/>`;
      get("cutMarker").innerHTML = `<path d="M${x} 28V213" stroke="var(--deep)" opacity=".6"/>
        <g stroke="white" stroke-width="1.2">${direct?diamond+solid:solid+diamond}</g>
        <circle cx="${x}" cy="${direct?lit:dark}" r="8.2" fill="none" stroke="var(--deep)" stroke-width="1.4"/>`;
      set("cutTitle",`After ${k} readings. ${message} Flipping the rule gives ${percentage(1-chosen)}.`);
      input.setAttribute("aria-valuetext",k+" out of "+rows.length+" readings earlier");
      set("cutCount",k+" / "+rows.length);
      set("cutSelected",percentage(chosen));
      set("cutOpposite",percentage(1-chosen));
      set("cutMass",percentage(m));
      set("cutFull",percentage(full));
      const cutoff = balanced ? (k===early ? "−830" : k===late ? "−225" : "") : (k===fixedIndex ? "−550" : "");
      const time = row => (Number(BigInt(row[0]))/1e8).toLocaleString("en-US",{maximumFractionDigits:2}).replace("-","−");
      const boundary = cutoff ? "A cutoff at "+cutoff+" million puts "+k+" readings in the earlier group."
        : !k || k===rows.length ? "Every trial lands on the same side of the cutoff."
        : `Split between about ${time(rows[k-1])} and ${time(rows[k])}.`;
      set("cutBoundary",boundary);
      set("cutStatus",message);
      const advice = !k || k===rows.length ? "An empty group leaves only the lamp. It carries no information alone." :
        chosen<.5 ? "The lamp points the other way. Flip the rule to improve your score." :
        balanced && cutoff ? "Both peaks give the same success. Switch cutoff and rule together to see the other one." :
        balanced ? "Choose −830 million for earlier direct or −225 million for later direct. Both give "+percentage(best)+"." :
        k===peak && designed ? "All the signs line up. Knowing the exact time adds no advantage." :
        k===peak ? "The signs are interleaved. Even the best cut loses much of the information in the full label." :
        `The best cut and rule give ${percentage(best)} after ${peak} readings.`;
      set("cutNote",advice);
      each("[data-cut-policy]", b => b.setAttribute("aria-pressed",String((b.dataset.cutPolicy==="direct")===direct)));
    }
    each("[data-cut-policy]", b => b.onclick = () => { direct = b.dataset.cutPolicy==="direct"; render(); });
    get("cutBest").onclick = () => {
      input.value = balanced ? early : peak;
      direct = balanced || bias(peak)>0;
      render();
    };
    get("cutFixed").onclick = () => {
      input.value = balanced ? late : fixedIndex;
      if (balanced) direct = false;
      render();
    };
    schedule.onchange = select;
    input.oninput = render;
    select();
  }
  cutLab();

  function directionLab() {
    const [energies,weights]=readingBlocks["010"], phases=darkPhases(weights);
    const origin=get("dirOrigin"), error=get("dirError"), mirror=get("dirMirror");
    const label=sign=>sign===1?"Forward":sign===-1?"Reversed":"Tie";
    const signed=(v,n)=>(v<0?"−":v>0?"+":"")+Math.abs(v).toFixed(n);
    let direction=1;
    function intensity(t,source) {
      let re=0, im=0;
      weights.forEach((w,i)=>{
        const angle=source*phases[i]-energies[i]*t;
        re+=w*Math.cos(angle);
        im+=w*Math.sin(angle);
      });
      return re*re+im*im;
    }
    // Only the supplied contrasts and the three fixed filters enter this decision.
    function decode(values) {
      const lines=clocks.direction.map(row=>row.reduce(([re,im],[a,b],k)=>
        [re+a*values[k],im+b*values[k]],[0,0]));
      const product=lines.reduce(([x,y],[u,v])=>[x*u-y*v,x*v+y*u],[1,0]);
      return 1000*product[1];
    }
    function render() {
      const delta=+error.value/1000;
      const ideal=ints(14).map(k=>{
        const t=+origin.value+direction*6.912*k;
        return intensity(t,0)-intensity(t,mirror.checked?-1:1);
      });
      const observed=ideal.map((c,k)=>c+(k%4<2?delta:-delta));
      const score=decode(observed), guess=Math.sign(score), safe=!mirror.checked && delta<=.045;
      const yes=direction===guess;
      const y=c=>97-80*c;
      const points=ideal.map((c,k)=>{
        const x=38+22*k, z=observed[k];
        return `<g><title>Setting ${k}, true ${signed(c,4)}, supplied ${signed(z,4)}</title>
          <rect x="${x-6}" width="12" y="${y(Math.max(0,c))}" height="${80*Math.abs(c)}" rx="2" fill="var(--sea)"/>
          <circle cx="${x}" cy="${y(z)}" r="4.2" fill="var(--rust)" stroke="#fff" stroke-width="1"/>
          <text x="${x}" y="200" font-size="13">${k}</text></g>`;
      }).join("");
      const dx=133*score/Math.max(2,Math.abs(score));
      get("dirChart").innerHTML=`<title id="dirTitle">Fourteen contrasts. Decoded order is ${label(guess).toLowerCase()}.</title>
        <path d="M26 17 H334 M26 177 H334" class="lab-track"/>
        <path d="M26 97 H334" stroke="#829b90"/>
        <g font-size="13"><text x="12" y="21">1</text><text x="12" y="101">0</text><text x="12" y="181">−1</text></g>
        ${points}
        <text x="180" y="219" class="lab-index">Setting</text>
        <path d="M37 251 H303" stroke="#d6e5dc" stroke-width="9" stroke-linecap="round"/>
        <path d="M170 251 h${dx}" stroke="var(--sea)" stroke-width="9"/>
        <path d="M170 239 V263" stroke="var(--deep)" stroke-width="1.5"/>
        <circle cx="${170+dx}" cy="251" r="7" fill="var(--deep)" stroke="#fff" stroke-width="1.5"/>
        <g class="lab-index"><text x="70" y="281">Reversed</text><text x="170" y="281">0</text><text x="270" y="281">Forward</text></g>`;
      each("[data-direction]",b=>b.setAttribute("aria-pressed",String(+b.dataset.direction===direction)));
      each("[data-direction-error]",b=>b.setAttribute("aria-pressed",String(b.dataset.directionError===error.value)));
      set("dirTime",signed(+origin.value,1));
      set("dirErrorLabel",delta.toFixed(3));
      set("dirScore",score && Math.abs(score)<.0005?signed(score*1e6,2)+" × 10⁻⁶":signed(score,3));
      set("dirActual",label(direction));
      set("dirGuess",label(guess));
      set("dirSafe",safe?"Yes":"No");
      set("dirStatus",mirror.checked?"The calibration changed.":safe?"The sign is protected.":!guess?"The decoder is tied.":yes?"Still correct, outside the bound.":"The decoder picked the wrong direction.");
      set("dirNote",mirror.checked?"The decoder still assumes the original phase. Mirror all three settings together to keep the same observations while changing the correct answer.":
        safe?"Slide the starting date. It changes the individual readings, but their filtered product keeps the same sign.":
        "The error exceeds 0.045. This particular pattern can flip the sign at some starting dates. Return to the bound to restore the guarantee.");
    }
    function preset(amount) {
      direction=1;
      mirror.checked=false;
      origin.value=3;
      error.value=amount;
      render();
    }
    each("[data-direction]",b=>b.onclick=()=>{direction=+b.dataset.direction;render();});
    each("[data-direction-error]",b=>b.onclick=()=>{error.value=b.dataset.directionError;render();});
    get("dirFail").onclick=()=>preset(75);
    get("dirReflect").onclick=()=>{
      direction*=-1;
      origin.value=-origin.value;
      mirror.checked=!mirror.checked;
      render();
    };
    get("dirReset").onclick=()=>{preset(0);shots.value=3920;confidence();};
    const shots=get("dirShots");
    function confidence() {
      const n=+shots.value;
      const lower=Math.max(0,1-28*Math.exp(-n*.045**2));
      set("dirCount",n.toLocaleString("en-US"));
      set("dirTotal",(28*n).toLocaleString("en-US"));
      set("dirBound",(Math.floor(100000*lower)/1000).toFixed(3)+"%");
      set("dirExplanation",n>=3920?"This count certifies at least 99% success.":lower?
        "This bound falls short of 99%.":"The estimate is too loose to give a positive guarantee here.");
      each("[data-shots]",b=>b.setAttribute("aria-pressed",String(b.dataset.shots===shots.value)));
    }
    each("[data-shots]",b=>b.onclick=()=>{shots.value=b.dataset.shots;confidence();});
    shots.oninput=confidence;
    confidence();
    origin.oninput=error.oninput=mirror.onchange=render;
    render();
  }
  directionLab();

  function rank() {
    const input = get("rankLength");
    let r = 3;
    function render() {
      const n = +input.value;
      const cols = r ? 3*n-2 : 1, rows = r>=2 ? n : 1, groups = r>=3 ? n : 1;
      const D = cols*rows*groups;
      const R = (1-5/((n+1)**2+1))**2;
      const dx = Math.min(41,290/cols), gap = 8;
      const dy = Math.min(39,(172-gap*(groups-1))/(rows*groups));
      const y0 = 122-((rows*groups-1)*dy+(groups-1)*gap)/2;
      const dots = ints(groups).map(k=>ints(rows).map(j=>ints(cols).map(i=>{
        const x = 170+(i-(cols-1)/2)*dx;
        const y = y0 + (k*rows+j)*dy + k*gap;
        return `<circle cx="${x}" cy="${y}" r="${Math.min(6,dx*.32,dy*.35)}" fill="var(--${k%2?"rust":"sea"})"/>`;
      }).join("")).join("")).join("");
      const top = r ? `${cols} sums on the first axis` : "One reference state";
      const bottom = ["No visible change", "A single row", `${n} rows`, `${n} groups of ${n} rows`][r];
      get("rankChart").innerHTML = `<title id="rankTitle">Rank ${r} with ${D} distinct energies. ${bottom}.</title>
        <text x="170" y="20">${top}</text>${dots}<text x="170" y="237">${bottom}</text>`;
      input.disabled = !r;
      set("rankN",r?n:"unused");
      set("rankCaption",["The question commutes with energy.","Columns vary by 1.","Rows add multiples of √2.","Each group adds a multiple of √3. Rows vary by √2."][r]);
      set("rankExample",r?"The steps 1 and 2 are both visible. They share one axis. Each additional independent step adds a new axis.":"A question can mix states of equal energy freely. A one-dimensional reference gives the exact answer.");
      set("rankFull",r+1);
      set("rankRaw",r ? n**(r+2) : 1);
      set("rankD",D);
      set("rankError",r?pct((1-R)/(2-R)):"0%");
      set("rankStatus",["Exact at size one","Inverse square root","Inverse first power","Inverse three-halves power"][r]);
      set("rankNote",r ? `A fourfold tightening of the error multiplies the comparison power by ${2**r}. Optimal finite dimensions can have different ratios.` : "The extra energy gap stays invisible to this measurement.");
      each("[data-rank]", b=>b.setAttribute("aria-pressed",String(+b.dataset.rank===r)));
    }
    each("[data-rank]", b=>b.onclick=()=>{ r=+b.dataset.rank; render(); });
    input.oninput=render;
    render();
  }
  rank();

  function states() {
    // At zero coherence both designs give the independently checked no-reference rates.
    const coherence = get("statesCoherence");
    const slider = get("statesChance");
    let law = 0, device = 1;
    function render() {
      const {prior:p, rates} = clocks.discrimination[law];
      const t = device ? +slider.value/100 : 0;
      const c = device ? +coherence.value/25 : 0;
      slider.disabled = coherence.disabled = !device;
      const baseline = rates[2][0];
      const trial = device ? rates[device===1 ? 2 : 19][c] : baseline;
      const [fp,fn] = trial.map((x,i)=>t*x+(1-t)*baseline[i]);
      const risk = (1-p)*fp + p*fn;
      const bar = (y, name, err)=>{
        const w = 306*(1-err);
        return `<text x="170" y="${y-11}">${name}</text>
          <rect x="17" y="${y}" width="306" height="24" fill="var(--rust)"/>
          <rect x="17" y="${y}" width="${w}" height="24" fill="var(--sea)"/>
          <text x="170" y="${y+43}">${pct(err)} wrong</text>`;
      };
      get("statesChart").innerHTML=`<title id="statesTitle">Conditional errors, then their average over all inputs. Overall error ${pct(risk)}.</title>
        ${bar(30,"Dark · "+pct(1-p)+" of inputs",fp)}
        ${bar(109,"Lit · "+pct(p)+" of inputs",fn)}
        ${bar(188,"All inputs",risk)}`;
      set("statesCost",(1+t*[0,1,18][device]).toFixed(2));
      set("statesShare",Math.round(100*t)+"%");
      set("statesFraction",device ? 25*c+"%" : "—");
      set("statesYes",pct(fp));set("statesNo",pct(fn));set("statesRisk",pct(risk));
      set("statesStatus",t && c===0 ? "Dephasing erases the reference advantage" :
        law ? "The same two matrices, equally likely" : "The same score as 72 tickets");
      set("statesNote",`False positives cost ${pct((1-p)*fp)} of all trials and missed lights cost ${pct(p*fn)}. Their sum is the overall error before rounding.`);
      each("[data-prior-law]",b=>b.setAttribute("aria-pressed",String(+b.dataset.priorLaw===law)));
      each("[data-ref-size]",b=>b.setAttribute("aria-pressed",String(+b.dataset.refSize===device)));
    }
    each("[data-prior-law]",b=>b.onclick=()=>{ law=+b.dataset.priorLaw;render(); });
    each("[data-ref-size]",b=>b.onclick=()=>{ device=+b.dataset.refSize;render(); });
    slider.oninput=coherence.oninput=render;
    render();
  }
  states();

  // On a fixed sum sector the unknown time cancels. At separation k between
  // two filter coefficients the mode and window sums are geometric series.
  // Squared modulus of the average of exp(2 i j x) for 0 ≤ j < n.
  function meanWave(n, x) {
    const a = x - Math.PI*Math.round(x/Math.PI);
    return a === 0 ? 1 : (Math.sin(n*a)/(n*Math.sin(a)))**2;
  }
  function bandWeights(d, r) {
    let p = [1];
    for (let k=0; k<r; k++) {
      const c = Math.cos(2*Math.PI*k/d), q = Array(p.length+2).fill(0);
      p.forEach((x,j) => {
        const v = x/(2*(1+c));
        q[j] += v;
        q[j+1] += 2*c*v;
        q[j+2] += v;
      });
      p = q;
    }
    return p;
  }
  function bandLaw(d, r, beta) {
    const p = bandWeights(d,r);
    const n = d-2*r;
    let right = 0, wrong = 0;
    for (let k=0; k<=2*r; k++) {
      let band = 0;
      for (let j=k; j<=2*r; j++) {
        band += p[j]*p[j-k]*Math.cos(2*beta*k*(2*j-k-2*r));
      }
      const mass = (k ? 2 : 1)*band*meanWave(r,Math.PI*k/d)*meanWave(n,beta*k);
      right += mass;
      wrong += k%2 ? -mass : mass;
    }
    const edge = (n/d)**2;
    // The polynomial has exact roots at every rejected mode when beta is zero.
    return [edge*right, beta === 0 ? 0 : Math.max(0,edge*wrong)];
  }
  function bandExperiment() {
    const rank = get("bandRank"), levels = get("bandSize"), bend = get("bandBend");
    const input = get("bandCustom");
    const energy = get("bandEnergy"), horizon = get("bandHorizon");
    // Keep a small nonzero probability visibly distinct from an exact zero.
    const percent = x => x > 0 && x < 1e-7 ? "<0.00001%" : pct(x);
    function width() {
      const r = +rank.value;
      if (levels.value==="number") return Math.max(4*r,Math.min(100000,Math.round(+input.value)));
      return levels.value === "square" ? 10*r*r : r*Number(levels.value);
    }
    function dial(x, n, name, id) {
      const marks = ints(n).map(j => `<path transform="rotate(${360*j/n})" d="M0 -33v-7" stroke="var(--sea)" stroke-width="${n<30 ? 3 : 1.2}"/>`).join("");
      return `<g transform="translate(${x} 76)">
        <circle r="42" fill="var(--paper)" stroke="#aacbc1"/>
        ${marks}<text id="${id}" y="10" class="lab-number">${n}</text>
        <text y="65" class="lab-index">${name}</text>
      </g>`;
    }
    function bar(y, label, right, wrong) {
      return `<text class="lab-index" x="170" y="${y-10}">${label}</text>
        <rect x="12" y="${y}" width="316" height="22" fill="#fbfaf6" stroke="#a7bdb5"/>
        <rect x="12" y="${y}" width="${316*right}" height="22" fill="var(--sea)"/>
        <rect x="${328-316*wrong}" y="${y}" width="${316*wrong}" height="22" fill="url(#bandHatch)"/>`;
    }
    function precision() {
      const r = +rank.value, d = width(), eps = +energy.value/1000, t = +horizon.value;
      const [clean] = bandLaw(d,r,0);
      const delta = eps*(2*t+Math.PI/2), useful = delta <= Math.PI/2;
      const lower = useful ? Math.max(0, Math.sqrt(clean)*Math.cos(delta)
        - Math.sqrt(1-clean)*Math.sin(delta))**2 : 0;
      const upper = useful ? Math.sin(delta)**2 : 1;
      set("bandEpsilon",eps.toFixed(3));set("bandTime",t);
      energy.setAttribute("aria-valuetext",eps.toFixed(3)+" energy units");
      set("bandDelta",delta.toFixed(5));
      // Round guaranteed intervals outward. A rounded ceiling must stay an upper bound.
      set("bandFloor",(Math.floor(lower*1e5)/1000).toFixed(3)+"%");
      set("bandCeiling",(Math.ceil(upper*1e5)/1000).toFixed(3)+"%");
      set("bandReach",eps===0 ? 2 : r+1);
      set("bandGuarantee",!useful ? "The phase budget exceeds π/2. The bound gives no useful probability guarantee here." :
        eps===0 ? "The levels are exact. Every starting time gives the calibrated result." :
        r===1 ? "Two preparations suffice even for the perturbed ladders." :
        `This detector still uses two inputs. Some ladders within this tolerance require ${r+1} inputs for a perfectly reliable report.`);
    }
    function render() {
      const r = +rank.value, d = width(), beta = +bend.value/1000;
      const [clean] = bandLaw(d,r,0), [right,wrong] = bandLaw(d,r,beta);
      const silent = 1-right-wrong;
      get("bandChoose").hidden = levels.value!=="number";
      input.min = 4*r;
      input.value = d;
      set("bandCount",r);set("bandLevels",d.toLocaleString("en-US"));
      set("bandPhase",beta.toFixed(3));
      bend.setAttribute("aria-valuetext",beta.toFixed(3)+" radians times the squared level");
      set("bandRight",percent(right));set("bandSilent",percent(silent));set("bandWrong",percent(wrong));
      get("bandChart").innerHTML=`<title id="bandTitle">Minimum for error-free reports with unknown time, 2. With arbitrary shared phases, ${r+1}. Using two preparations gives ${percent(right)} right, ${percent(silent)} inconclusive, ${percent(wrong)} wrong.</title>
        <defs><pattern id="bandHatch" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(35)">
          <rect width="6" height="6" fill="var(--rust)"/><path d="M0 0V6" stroke="#f7d2ba" stroke-width="2"/>
        </pattern></defs>
        <text x="170" y="16" font-weight="640">Minimum for zero mistakes</text>
        ${dial(84,2,"Unknown time","bandTimeCount")}
        ${dial(256,r+1,"Unknown phases","bandFullCount")}
        <path d="M16 158H324" stroke="#c3d6ca"/>
        ${bar(198,"Calibrated · "+percent(clean)+" right",clean,0)}
        ${bar(251,"Selected phase · "+percent(right)+" right",right,wrong)}`;
      set("bandStatus",beta ? "The quadratic phase spoils the cancellation" :
        r===1 ? "Two preparations in both models" : `Two preparations versus ${r+1}`);
      set("bandNote",beta ?
        `With the same two inputs the detector makes a wrong report on ${percent(wrong)} of all trials. The calibrated rate was ${percent(clean)} right with no mistakes.` :
        "On the regular ladder, equal energy sums protect interference. The filter cancels the wrong sign for every hidden mode pair. Remaining trials have no report.");
      each("[data-band]",b=>b.setAttribute("aria-pressed",+b.dataset.band===r &&
        levels.value===(r===100 ? "square" : r===1 ? "4" : "16")));
      each("[data-bend]",b=>b.setAttribute("aria-pressed",b.dataset.bend===bend.value));
      precision();
    }
    each("[data-band]",b=>b.onclick=()=>{
      rank.value=b.dataset.band;
      levels.value=+rank.value===100 ? "square" : +rank.value===1 ? "4" : "16";
      render();
    });
    each("[data-bend]",b=>b.onclick=()=>{bend.value=b.dataset.bend;render();});
    get("bandReset").onclick=()=>{
      rank.value=3; levels.value="16"; bend.value=0; energy.value=1; horizon.value=10;
      render();
    };
    rank.oninput=levels.onchange=bend.oninput=input.onchange=render;
    energy.oninput=horizon.oninput=precision;
    render();
  }
  bandExperiment();
  function horizonExperiment() {
    const dates = get("hzDates"), signs = get("hzSigns");
    const label = get("hzLabel"), offset = get("hzOffset");
    const d = 48, r = 3, m = 16, n = d-2*r, weights = bandWeights(d,r);
    const ideal = bandLaw(d,r,0)[0], times = ints(m).map(k => (2*k+1-m)*Math.PI/m);
    const pairs = [];
    for (let i=1; i<d; i++) for (let j=0; j<i; j++) {
      pairs.push([i,j,meanWave(r, Math.PI*(i-j)/d)/(d*d)]);
    }
    let eps = .001, late = false, sign = 1, e;
    const ppm = x => x ? (x*1e6).toFixed(6) : "0";
    const upperPpm = x => x ? (Math.ceil(x*1e12)/1e6).toFixed(6) : "0";
    const pc = x => (100*x).toFixed(4)+"%";
    const prob = x => x>0 && x<1e-7 ? "<0.00001%" : pct(x);
    // In 1 − Tr(P_ideal ρ_actual), pair (i,j) with (j,i) before
    // subtracting so that tiny errors come from sin², not cancellation.
    function calendar() {
      const x = +label.value, variance = (d*d-1)*(d*d-4)/180*(eps/552)**2;
      const bounds = times.map(t => variance*t*t);
      const errors = times.map(t => 4*r*pairs.reduce((a,[i,j,w]) =>
        a + w*Math.sin((e[i]-e[j])*t/2)**2,0));
      const scale = eps ? eps**2 : 1e-6;
      const px = k => 54+18*k, py = y => 172-138*y/scale;
      set("hzDate",x+" / 15");
      set("hzErr",ppm(errors[x])+" ppm at t = "+(2*x+1-m)+"π/16");
      set("hzBound",eps ? "Variance bound · "+upperPpm(bounds[x])+" ppm" :
        "All sixteen inputs occupy disjoint subspaces.");
      set("hzMean",eps ? "Uniform average · "+ppm(errors.reduce((a,b)=>a+b)/m)+
        " ppm. The two end dates tie for the largest error." : "Every date can be read perfectly.");
      dates.dataset.errors = JSON.stringify(errors);
      dates.innerHTML = `<title id="hzDatesTitle">Errors in parts per million by date. Label ${x} has error ${ppm(errors[x])}, bounded by ${upperPpm(bounds[x])}.</title>
        <text x="186" y="17" class="lab-index">Wrong answers per million</text>
        <rect x="${px(x)-8}" y="30" width="16" height="145" rx="4" fill="#d0e5db"/>`+
        [0,.5,1].map(z => `<path d="M44 ${py(z*scale)}H334" class="lab-track"/>
        <text class="lab-index" x="20" y="${py(z*scale)+5}">${+(z*scale*1e6).toFixed(3)}</text>`).join("")+
        errors.map((a,k) => `<rect x="${px(k)-5.5}" y="${py(a)}" width="11" height="${172-py(a)}" fill="var(--sea)" rx="1.5"/>
        <text x="${px(k)}" y="196" font-weight="${k===x?750:450}" font-size="14">${k}</text>`).join("")+
        `<polyline class="lab-doubt" points="${bounds.map((a,k)=>px(k)+","+py(a)).join(" ")}"/>
        <circle cx="${px(x)}" cy="${py(bounds[x])}" r="3.8" fill="var(--rust)"/>
        <circle cx="${px(x)}" cy="${py(errors[x])}" r="3.5" fill="var(--deep)"/>`;
    }
    // Window starts h,g. For a given Fourier-mode difference k, the
    // unobserved common mode contributes only an overall phase.
    function filter(t) {
      if (!eps) return [ideal,0];
      const a = [], b = [];
      let yes = 0, no = 0;
      const modes = ints(2*r-1).map(k => {
        const theta = 2*Math.PI*(k+1-r)/d;
        return weights.map((u,j) => [u*Math.cos(j*theta),u*Math.sin(j*theta)]);
      });
      for (let h=0; h<n; h++) for (let g=0; g<n; g++) {
        for (let j=0; j<=2*r; j++) {
          const phase = t*(e[h+2*r-j]+e[g+j])+sign*Math.PI/2*e[g+j];
          a[j] = Math.cos(phase);
          b[j] = Math.sin(phase);
        }
        modes.forEach((mode,k) => {
          let re = 0, im = 0, nr = 0, ni = 0;
          for (let j=0; j<=2*r; j++) {
            const [c,s] = mode[j], x = c*a[j]-s*b[j], y = s*a[j]+c*b[j];
            re += x;
            im += y;
            nr += j%2 ? -x : x;
            ni += j%2 ? -y : y;
          }
          const count = r-Math.abs(k+1-r);
          yes += count*(re*re+im*im);
          no += count*(nr*nr+ni*ni);
        });
      }
      return [yes/(r*d)**2,no/(r*d)**2];
    }
    function direction() {
      const t = (late ? .173*552/eps : 0)+Number(offset.value);
      const [right,wrong] = filter(t), silent = 1-right-wrong, score = right+silent/2;
      const delta = eps*(10+Math.PI/4);
      const low = (Math.sqrt(ideal)*Math.cos(delta)-Math.sqrt(1-ideal)*Math.sin(delta))**2;
      const floor = (1+low-Math.sin(delta)**2)/2;
      const exchange = .5+pairs.reduce((z,[i,j,w]) =>
        z+w*Math.abs(Math.sin((i-j+e[i]-e[j])*Math.PI/m)),0);
      const ceiling = .5+1/(2*d*Math.tan(Math.PI/(2*m)));
      get("hzNear").setAttribute("aria-pressed",!late);
      get("hzLate").setAttribute("aria-pressed",late);
      get("hzLate").disabled = !eps;
      each("[data-hz-sign]",b=>b.setAttribute("aria-pressed",+b.dataset.hzSign===sign));
      set("hzTime",t.toLocaleString("en-US",{maximumFractionDigits:1}));
      set("hzRight",prob(right));
      set("hzWrong",prob(wrong));
      set("hzSilent",prob(silent));
      set("hzScore",pc(score));
      const detail = late ? "Late start" : "Near calibration";
      signs.dataset.probabilities = JSON.stringify([right,wrong,silent,score,exchange,floor]);
      signs.innerHTML = `<title id="hzSignsTitle">${detail}. Right ${prob(right)}, silence ${prob(silent)}, wrong ${prob(wrong)}. With a coin, ${pc(score)} correct.</title>
        <defs><pattern id="hzHatch" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(30)">
          <rect width="6" height="6" fill="#f7e4d5"/><path stroke="var(--rust)" stroke-width="5" d="M0 0V6"/>
        </pattern></defs>
        <text class="lab-index" x="170" y="21">Correct after guessing on silence</text>
        <text class="lab-number" x="170" y="58">${pc(score)}</text>
        <rect x="12" y="83" width="316" height="35" fill="#fffef9" stroke="#86a59e"/>
        <rect x="12" y="83" width="${316*right}" height="35" fill="var(--sea)"/>
        <rect x="${328-316*wrong}" y="83" width="${316*wrong}" height="35" fill="url(#hzHatch)"/>
        <path d="M170 71V129" stroke="#516560" stroke-dasharray="4 3"/>
        <path d="M${12+316*score} 75v51" stroke="var(--deep)" stroke-width="2.4"/>
        <text x="22" y="147" class="lab-index">0%</text><text x="170" y="147" class="lab-index">50% · chance</text>
        <text x="314" y="147" class="lab-index">100%</text>`;
      set("hzClaim",eps ? "For either sign throughout |t| ≤ 10, the coin strategy gets at least "+
        (Math.floor(floor*1e4)/100).toFixed(2)+"% right." : "With regular spacing, the filter works equally well at every start.");
      set("hzScope",late ? "This late trial falls outside that window. The reader has kept the same calibration." :
        eps ? "Choose a late start to see how the same reader can approach chance." :
        "With zero shift there is no growing phase error. Choose a shift to enable the late window.");
      set("hzSummary","With delay π/16 an exchange measurement succeeds "+
        (100*exchange).toFixed(8)+"% of the time at every start. "+
        (eps ? "With the start unknown over a full period, the best two-input guarantee for equally likely signs is below "+
          (Math.ceil(ceiling*1e7)/1e5).toFixed(5)+"%." :
          "On the regular ladder that score is optimal under arbitrary shared phase shifts. A common unknown time alone allows a higher score."));
    }
    function configure() {
      e = ints(d).map(i => eps*i*(d-1-i)/552);
      each("[data-shift]",b=>b.setAttribute("aria-pressed",+b.dataset.shift===eps));
      if (!eps) late = false;
      calendar();
      direction();
    }
    each("[data-shift]",b=>b.onclick=()=>{eps=+b.dataset.shift;configure();});
    each("[data-hz-sign]",b=>b.onclick=()=>{sign=+b.dataset.hzSign;direction();});
    get("hzNear").onclick=()=>{late=false;offset.value=10;direction();};
    get("hzLate").onclick=()=>{late=true;offset.value=0;direction();};
    label.oninput=calendar;
    offset.oninput=direction;
    configure();
  }
  horizonExperiment();

  function frameExperiment() {
    const step = get("axesStep"), zInput = get("axesZ"), noise = get("axesNoise");
    const levels = get("axesD"), rank = get("axesR"), bars = get("axesBars");
    const peak = 1/Math.sqrt(3), radians = Math.PI/180;
    const pc = x => (100*x).toFixed(4)+"%";
    const fmt = x => (100*x).toFixed(2)+"%";
    const num = (m,k) => ints(m).map(i=>new Option(String(i+k), String(i+k)));
    levels.replaceChildren(...num(11,2));
    function sphere(z, s) {
      // Orthographic projection. The vertical circle coordinate is foreshortened.
      const u=170, v=132, R=114, sz=.48, cz=Math.sqrt(1-sz*sz);
      const rho = Math.sqrt(1-z*z), y = v-R*cz*z;
      const points=ints(3).map(i=>{
        const theta=i*s+9*radians;
        return [u+R*rho*Math.cos(theta),y+R*rho*sz*Math.sin(theta)];
      });
      get("axesBall").innerHTML=`<title id="axesBallTitle">Unit Bloch directions at height ${z.toFixed(4)}, separated by ${step.value} degrees around the vertical axis.</title>
        <circle cx="170" cy="132" r="114" fill="#f4f8f3" stroke="#b7cdc2"/>
        <ellipse cx="170" cy="132" rx="114" ry="${R*sz}" class="lab-track"/>
        <path d="M170 ${v-R*cz}V${v+R*cz}" class="lab-track"/>
        <ellipse cx="170" cy="${y}" rx="${R*rho}" ry="${R*rho*sz}" fill="#d4ebe1" fill-opacity=".45" stroke="var(--sea)" stroke-opacity=".42"/>
        <path d="M170 132V${y}" stroke="var(--rust)" stroke-width="2" stroke-dasharray="4 3"/>
        <polygon points="${points.join(" ")}" fill="#8fc8b5" fill-opacity=".45" stroke="#63998c" stroke-width="1.5"/>`+
        points.map(([x,b])=>`<path d="M170 132L${x} ${b}" stroke="var(--deep)" stroke-width="2.2" stroke-linecap="round"/>`).join("")+
        points.map(([x,b])=>`<circle cx="${x}" cy="${b}" r="6" fill="var(--sea)" stroke="white" stroke-width="2"/>`).join("")+
        '<path d="M170 124l8 8 -8 8 -8 -8Z" stroke="white" stroke-width="2" fill="var(--rust)"/>';
    }
    function probabilities(q) {
      const rows=[q, [q[0], q[2], q[1]]], names=["Q(1)", "Q(ω)", "Q(ω̄)"];
      bars.dataset.rows = JSON.stringify(rows);
      bars.innerHTML=`<title id="axesBarsTitle">Cycle outcomes. Positive ${q.map(pc).join(", ")}. Negative ${rows[1].map(pc).join(", ")}.</title>
        <defs><pattern id="axesInk" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(35)"><rect width="6" height="6" fill="#f1d5bf"/><path d="M0 0V6" stroke="var(--rust)" stroke-width="4"/></pattern></defs>
        <text x="170" y="17" class="lab-index">Probability of each outcome</text>`+
        [0,.5,1].map(x=>`<path d="M${55+196*x} 32V202" class="lab-track"/><text x="${55+196*x}" y="221" class="lab-index">${x*100}%</text>`).join("")+
        names.map((name,i)=>{
          const y=39+58*i;
          return `<text x="25" y="${y+22}" font-size="15">${name}</text>`+
            rows.map((a,j)=>`<rect x="55" y="${y+20*j}" width="${196*a[i]}" height="14" rx="2" fill="${j?"url(#axesInk)":"var(--sea)"}"/>
              <text x="298" y="${y+12+20*j}" font-size="14">${fmt(a[i])}</text>`).join("");
        }).join("");
    }
    function render() {
      const d=+levels.value, r=+rank.value, z=+zInput.value, s=+step.value*radians;
      const alpha=+noise.value/100, g=(1-alpha)/r, lo=alpha/d, hi=lo+g;
      const k=Math.min(r,d-r), a=hi+lo, weight=k*g**3;
      const dot=t=>z*z+(1-z*z)*Math.cos(t);
      // Tr(ABC) for each unequal pair plus the unpaired scalar populations.
      const re=k*(a**3+a*g*g*(2*dot(s)+dot(2*s)))/4+(r-k)*hi**3+(d-r-k)*lo**3;
      const im=+step.value===180 ? 0 : weight*z*(1-z*z)*Math.sin(s)*(1-Math.cos(s))/2;
      const cue=im*peak, score=.5+Math.abs(cue), ceiling=.5+weight*peak/4;
      const q=[(1+2*re)/3,(1-re)/3-cue,(1-re)/3+cue].map(x=>Math.max(0,Math.min(1,x)));
      set("axesSize",step.value+"°");
      set("axesHeight",Math.abs(Math.abs(z)-peak)<1e-12 ? (z<0 ? "−" : "")+"1/√3" : (+z.toFixed(4)).toString());
      set("axesMix",noise.value+"%");
      sphere(z,s);
      probabilities(q);
      bars.dataset.score=score;
      bars.dataset.ceiling=ceiling;
      const gap=weight ? k+(k===1?" unequal pair":" unequal pairs")+" · gap "+g.toFixed(4) : "No unequal pairs";
      set("axesPairs",gap+" · sum of cubes "+weight.toFixed(6));
      const lift=100*Math.abs(cue);
      const above=x=>x>.5 && x<.5000005 ? "50% + "+((x-.5)*100).toExponential(2)+"%" : pc(x);
      set("axesScore","Best sign decision · "+above(score));
      set("axesBound","Two pairs · 50%   /   Best angles with this spectrum · "+above(ceiling));
      set("axesRead",!weight ? "All populations match, so both signs give the same state." :
        !im ? "These angles give identical outcome probabilities for both signs." :
        "A positive step favors "+(im>0?"Q(ω̄)":"Q(ω)")+". A negative step favors "+(im>0?"Q(ω)":"Q(ω̄)")+
          ". "+(lift<.01 ? "The difference can be smaller than the rounding in the chart." :
          "Guess either sign for Q(1)."));
    }
    function setLevels(d,r) {
      levels.value=d;
      rank.replaceChildren(...num(d,1));
      rank.value=Math.min(d,r);
    }
    function best() {step.value=120;zInput.value=peak;render();}
    get("axesPeak").onclick=best;
    get("axesEquator").onclick=()=>{zInput.value=0;render();};
    get("axesMirror").onclick=()=>{zInput.value=-zInput.value;render();};
    levels.onchange=()=>{setLevels(+levels.value,+rank.value);render();};
    rank.onchange=step.oninput=zInput.oninput=noise.oninput=render;
    each("[data-axes]",b=>b.onclick=()=>{
      const p=b.dataset.axes;
      if (p==="pure") setLevels(2,1);
      if (p==="half") setLevels(4,2);
      if (p==="full") setLevels(4,4);
      noise.value=0;
      best();
    });
    setLevels(2,1);
    best();
  }
  frameExperiment();
  function calibrationExperiment() {
    const letters=["A","B","C","D"], controls=letters.map(x=>get("lag"+x));
    const angle=get("lagAngle"), count=get("lagCount"), grid=get("lagGrid");
    const sea="var(--sea)", rust="var(--rust)";
    const ordered=x=>Math.min(x,100-x);
    const radius=x=>x*(100-x)/10000;
    function draw(rows,blocked) {
      const side=x=>x===50?275:x<50?241:309;
      const title=rows.map(({key,x})=>key+" "+x+"%, smaller population "+ordered(x)+"%, "+
        (blocked(x)?"no common sign":"level "+Number(x>50)+" stronger")).join(". ");
      grid.innerHTML=`<title id="lagTitle">${title}</title>
        <g font-size="14" font-weight="550"><text x="42" y="18">Input</text>
          <text x="146" y="18">Smaller</text><text x="275" y="18">Stronger</text>
          <text x="241" y="39">0</text><text x="309" y="39">1</text></g>
        <path d="M241 50v187 M309 50v187" stroke="#b2c5bf" stroke-dasharray="3 4"/>
        ${rows.map(({key,x},i)=>{
          const y=68+49*i, color=x<50?sea:rust, fail=blocked(x);
          const prev=i?rows[i-1].x:x, cx=side(x);
          return `<rect x="0" y="${y-20}" width="213" height="40" rx="6" fill="${fail?"#f4e4d7":"#e9efea"}"/>
            <text x="17" y="${y+5}" font-size="15" font-weight="650">${key}</text>
            <text x="56" y="${y+5}" font-size="15">${x}%</text>
            <rect x="88" y="${y-5}" width="72" height="10" rx="4" fill="#cbdad3"/>
            <rect x="88" y="${y-5}" width="${ordered(x)*1.44}" height="10" rx="4" fill="${color}"/>
            <text x="186" y="${y+5}" font-size="15">${ordered(x)}%</text>
            ${i && !fail && !blocked(prev)?`<path d="M${side(prev)} ${y-49}L${cx} ${y}" stroke="#68817b" stroke-width="2.5"/>`:""}`;
        }).join("")}
        ${rows.map(({x},i)=>{
          const y=68+49*i, cx=side(x);
          return blocked(x)?`<path d="M${cx-8} ${y-8}l16 16m0 -16l-16 16" stroke="${rust}" stroke-width="4"/>`:
            x<50?`<circle cx="${cx}" cy="${y}" r="9" fill="${sea}"/>`:
            `<path d="M${cx} ${y-11}l11 11 -11 11 -11 -11z" fill="${rust}"/>`;
        }).join("")}`;
    }
    function render() {
      const inputs=controls.map(c=>+c.value);
      inputs.forEach((x,i)=>set("lagValue"+letters[i],x+"%"));
      each("[data-lag]",b=>b.setAttribute("aria-pressed",b.dataset.lag===inputs.join(",")));
      const rows=inputs.map((x,i)=>({key:letters[i],x})).sort((a,b)=>ordered(a.x)-ordered(b.x));
      const xs=[...new Set(rows.map(r=>r.x))];
      const blocked=x=>x===0 || x===100 || xs.includes(100-x);
      draw(rows,blocked);
      const degrees=+angle.value, edge=degrees===0 || degrees===180;
      const x=xs.find(blocked), valid=x===undefined;
      set("lagDeg",degrees+"°");
      const cuts=[];
      for (let i=1;i<xs.length;i++)
        if ((xs[i-1]<50)!==(xs[i]<50)) cuts.push((radius(xs[i-1])+radius(xs[i]))/2);
      const k=cuts.length, cost=get("lagCost");
      set("lagVerdict", valid ? k+" change"+(k===1?"":"s")+" in the stronger level" :
        "No reader can beat chance throughout this list");
      set("lagDetail", !valid ? x===0 || x===100 ? "A single occupied level carries no phase difference." :
        x===50 ? "Equal populations make the two directions interchangeable under a common change of basis." :
        x+"% and "+(100-x)+"% are mirrors. Swapping the two levels can hide which direction was used." :
        "Start with three ports. Each change adds two with calibration or four without it.");
      if (!valid || edge) {
        set("lagKnown","No advantage");
        set("lagHidden","No advantage");
        set("lagOn","Best guarantee ½");
        set("lagOff","Best guarantee ½");
        delete cost.dataset.bias;
        set("lagNote",edge?"At "+degrees+"° the positive and negative steps give identical inputs.":
          "Try a list with unequal populations, both levels occupied and no mirror pair.");
        return;
      }
      // Compute the excess directly. Adding it to 1/2 could erase a positive signal.
      const t=degrees*Math.PI/180, u=2*Math.sin(t/2)**2;
      const bias=blind=>Math.min(...xs.map(x=>{
        const r=radius(x), sign=xs[xs.length-1]<50?1:-1;
        let v=sign*2*Math.sin(t)*u*r*(1-2*x/100)/Math.sqrt(3);
        for (const z of cuts) v*=blind ? r*u*u*(r-z)/(1+2.5*z) : u*(r-z);
        return v;
      }));
      const scores=[bias(false),bias(true)];
      cost.dataset.bias=JSON.stringify(scores);
      const format=v=>v>=.0001 ? v.toPrecision(4) : v.toExponential(3)
        .replace(/e-(\d+)/,(_,s)=>" × 10⁻"+[...s].map(n=>"⁰¹²³⁴⁵⁶⁷⁸⁹"[n]).join(""));
      set("lagKnown",(3+2*k)+" ports");
      set("lagHidden",(3+4*k)+" ports");
      set("lagOn","½ + "+format(scores[0]));
      set("lagOff","½ + "+format(scores[1]));
      set("lagNote","Minimum ports for a strict advantage. The probabilities show the worst preparation for each example reader at "+degrees+"°. "+
        (scores[1]<1e-6 ? "The hidden-step gain is below one extra correct answer per million trials in expectation." :
        "These gains can shrink as the angle approaches zero."));
    }
    const caps=[9,9,11,11,13,13,15], scale=get("lagScale"), budget=get("lagBudget");
    function curve() {
      const n=+count.value, available=+budget.value, seventh=+scale.value;
      const half=Math.sin(seventh*Math.PI/360);
      const list=ints(n).map(j=>+(Math.asin(half*2**((j-6)/2))*360/Math.PI).toFixed(2)+"°");
      set("lagScaleDeg",seventh+"°");
      set("lagAvailable",available);
      const affordable=available>=caps[n-1], best=Math.min(2*n+7,15);
      const power=n===6 && available<15 ? 21 : best;
      set("lagPower",affordable?"Optimal power "+power:"No strict advantage");
      set("lagExplain",!affordable?
        "Even a lottery over layouts can fail to beat chance at this budget. The minimum is "+caps[n-1]+" ports." :
        power>best?"This budget beats chance. With 15 ports the power falls to 15. The advantage then shrinks much more slowly as every step approaches zero." :
        n===6?"Two extra ports reduce the power from 21 to 15. Extra ports may still improve the constant." :
        "The minimum budget already gives the best power for this list. Extra ports may still improve the constant.");
      set("lagN",n);
      set("lagCap",caps[n-1]+" ports required");
      set("lagSteps",list.join(", "));
      get("lagCurve").innerHTML=`<title id="lagCurveTitle">Minimum ports ${caps.join(", ")}. Selected ${n} possible steps.</title>
        ${[9,11,13,15].map(a=>`<path d="M32 ${178-(a-8)*22}h302" stroke="#d6dfd7"/>
          <text x="14" y="${183-(a-8)*22}" font-size="14">${a}</text>`).join("")}
        <path d="M32 178h302" stroke="#68817b"/>
        <path d="M${53+43*(n-1)} 178V${178-(caps[n-1]-8)*22}" stroke="${rust}" stroke-dasharray="3 3" stroke-width="2"/>
        <polyline points="${caps.map((v,i)=>`${53+43*i},${178-(v-8)*22}`).join(" ")}" fill="none" stroke="#96afa7" stroke-width="3"/>
        ${caps.map((v,i)=>{
          const x=53+43*i, h=(v-8)*22;
          return `<circle cx="${x}" cy="${178-h}" r="${i===n-1?8:6}" fill="${i===n-1?rust:i<n?sea:"#6f8f8a"}"/>
            <text x="${x}" y="200" font-size="15" font-weight="${i===n-1?750:460}">${i+1}</text>
            ${i===n-1?`<text x="${x}" y="${166-h}" font-weight="700" font-size="15">${v}</text>`:""}`;
        }).join("")}
        <text x="183" y="224" font-size="14">Possible steps</text>`;
    }
    for (const c of controls) c.oninput=render;
    each("[data-flip-lag]",b=>b.onclick=()=>{
      const input=get("lag"+b.dataset.flipLag);
      input.value=100-input.value;
      render();
    });
    each("[data-lag]",b=>b.onclick=()=>{
      b.dataset.lag.split(",").forEach((v,i)=>controls[i].value=v);
      render();
    });
    angle.oninput=render;
    for (const c of [count,scale,budget]) c.oninput=curve;
    render();
    curve();
  }
  calibrationExperiment();
  function directionComparison() {
    const pop=get("relP"), step=get("relStep"), cap=get("relCap"), reverse=get("relReverse");
    const peak=(1-1/Math.sqrt(3))/2, sea="var(--sea)", rust="var(--rust)";
    const number=v=>!v ? "0" : Math.abs(v)<.00005 ? v.toExponential(2) : v.toFixed(4);
    const signed=v=>(v>0 ? "+" : v<0 ? "−" : "")+number(Math.abs(v));
    const score=g=>g && Math.abs(g)<.00005 ? (g>0?"50% + ":"50% − ")+(100*Math.abs(g)).toExponential(2)+" pp" : pct(.5+g);

    function circles(p, angle, m, flipped) {
      const side=flipped ? -1 : 1, radius=104*Math.sqrt(p*(1-p));
      const hand=(x, sign, label, ink)=>{
        const dots=[-1,0,1].map(i=>[x+radius*Math.sin(i*angle*sign),101-radius*Math.cos(i*angle)]);
        const positions=dots.map(p=>p.join(",")).join(" ");
        const crowded=dots.some(([cx,cy],i)=>{
          const [dx,dy]=dots[(i+1)%3];
          return Math.hypot(cx-dx,cy-dy)<23;
        });
        return `<text x="${x}" y="18" font-weight="650" font-size="15">Clock ${label} · ${sign===1?"positive":"negative"}</text>
          <circle cx="${x}" cy="101" r="52" fill="#f7f8f1" stroke="#a8bfb6" stroke-dasharray="3 3"/>
          <circle cx="${x}" cy="101" r="${radius}" fill="none" stroke="#8ca9a3"/>
          <polygon points="${positions}" fill="${ink}" fill-opacity=".10" stroke="${ink}" stroke-width="1.5"/>
          ${dots.map(([cx,cy],i)=>{
            const px=crowded ? x+(i-1)*sign*48 : cx;
            const py=crowded ? i===1 ? 35 : (cy>101 ? 153 : 56) : cy;
            return `${crowded ? `<path d="M${cx} ${cy}L${px} ${py}" stroke="${ink}" stroke-width="1.3"/>
              <circle cx="${cx}" cy="${cy}" r="3" fill="${ink}"/>` : ""}
              <circle cx="${px}" cy="${py}" r="10" fill="#fffef9" stroke="${ink}" stroke-width="2"/>
              <text x="${px}" y="${py+4.5}" font-size="13" font-weight="700">${i+1}</text>`;
          }).join("")}
          <text id="relMark${label}" x="${x}" y="190" font-size="19" font-weight="650">${signed(sign*m)}</text>`;
      };
      get("relDials").innerHTML=`<title id="relDialsTitle">A ${signed(m)}. B ${signed(side*m)}. ${flipped?"Opposite signs":"Equal signs"}.</title>
        ${hand(85,1,"A",sea)}${hand(255,side,"B",rust)}
        <path d="M85 201v9h170v-9 M170 210v11" fill="none" stroke="#78968c" stroke-width="1.5"/>
        <text x="170" y="242" font-size="16" font-weight="650">Product ${signed(side*m*m)}</text>`;
    }
    function plot(base, bound, value) {
      const x=r=>48+264*r, y=g=>176-2800*g;
      get("relPlot").innerHTML=`<title id="relPlotTitle">From ${score(base)} at matched parity to 50% at a 50% cap. Selected cap ${pct(bound)}.</title>
        ${[0,.01,.02,.03,.04,.05].map((v,j)=>`<path d="M48 ${y(v)}H312" stroke="#c7d8cf"/>
        <text x="24" y="${y(v)+5}" font-size="14">${50+j}%</text>`).join("")}
        <polygon points="48,176 48,${y(base)} 180,176" fill="#cde7de"/>
        <path d="M48 ${y(base)}L180 176H312" fill="none" stroke="${sea}" stroke-width="3.5"/>
        <path d="M${x(bound)} 27V181" stroke="${rust}" stroke-width="1.7" stroke-dasharray="4 4"/>
        <circle cx="${x(bound)}" cy="${y(value)}" r="6" fill="${rust}" stroke="#fffef9" stroke-width="1.5"/>
        ${[0,.25,.5,.75,1].map(r=>`<text x="${x(r)}" y="198" font-size="14">${100*r}%</text>`).join("")}
        <text x="180" y="218" font-size="13">Maximum parity mismatch</text>`;
    }
    function draw() {
      const p=+pop.value, angle=+step.value*Math.PI/180, bound=+cap.value/100;
      const m=+step.value===180 ? 0 : 2*p*(1-p)*(1-2*p)*Math.sin(angle)*(1-Math.cos(angle));
      const base=2*m*m/3, value=base*Math.max(0,1-2*bound);
      const flipped=reverse.checked;
      set("relPop",+(100*p).toFixed(3)+"%");
      set("relAngle",step.value+"°");
      set("relLimit",cap.value+"%");
      circles(p,angle,m,flipped);
      set("relTruth","True signs "+(flipped?"differ":"agree")+" · Before shuffling the bits match with probability "+score(flipped?-base:base));
      set("relProduct",!m ? (p===.5?"Equal populations erase the signal.":!p || p===1?"Only one level is occupied.":"The two orientations give identical inputs.") :
        "The shared mirror flips both marks and preserves the product. A single reversal flips its sign.");
      plot(base,bound,value);
      set("relScore","Guaranteed · "+score(value));
      set("relMatched","Matched wiring · "+score(base));
      set("relPolicy",!base?"Both meters give fair bits.":bound>=.5?"Guess fairly. A hidden fair swap can erase the signal.":!bound?
        "Compare the two bits. Matching parity preserves the full advantage.":
        "Compare the two bits. At least "+(100-2*cap.value)+"% of the advantage survives.");
    }
    [pop,step,cap,reverse].forEach(item=>item.oninput=draw);
    each("[data-rel-cap]",b=>b.onclick=()=>{cap.value=b.dataset.relCap;draw();});
    get("relPeak").onclick=()=>{pop.value=peak;step.value=120;cap.value=0;reverse.checked=false;draw();};
    get("relMirror").onclick=()=>{pop.value=1-pop.value;draw();};
    get("relBalance").onclick=()=>{pop.value=.5;draw();};
    draw();
  }
  directionComparison();
  return show;
}
