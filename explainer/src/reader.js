(() => {
  "use strict";

  const $ = (selector, el = document) => el.querySelector(selector);
  const $$ = (selector, el = document) => [...el.querySelectorAll(selector)];
  const esc = text => String(text).replace(/[&<>"']/g, c => ({
    "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"
  }[c]));
  const filename = path => path.split("/").pop();
  const stem = path => filename(path).replace(/\.\w+$/, "");
  const data = JSON.parse($("#archive").textContent);
  const {books, modules, checks, explorers, films, support, ring} = data;
  const directionProofs = Object.entries(books.direction.proofsByName);
  const derivations = {
    cost: {parts:ring, name:"Ring cost proof", start:"ring/", index:"#proofIndex", file:"RING_COST.md"},
    time: {parts:data.emergence, name:"Stationary clocks", start:"emergence/", index:"#clockIndex", file:"EMERGENCE.md"}
  };
  const clockTopics = [
    [1, "Choosing an order"], [7, "Signals across the ring"],
    [12, "Stability and reuse"], [17, "Measuring a duration"],
    [22, "Finding a direction"], [28, "Hidden ground states"],
    [34, "A bit and its copy"], [41, "Interference of orders"],
    [45, "Preparing the clock"], [51, "Two neighbors"],
    [57, "Internal observers"], [63, "Cost of a choice"],
    [65, "Two stationary rings"], [70, "Energy and static copies"],
    [72, "Current and calibration"], [74, "The direction test"],
    [76, "A clock for both signs"], [79, "Reading one neighborhood"],
    [81, "How well can clocks agree?"], [85, "Perfect clocks from many rings"],
    [91, "Selecting synchronized clocks"], [96, "What a third observer can know"],
    [99, "The cost of a readable record"], [102, "When two clocks disagree"],
    [105, "The best three clocks"],
    [108, "Writing an offset"], [113, "Cost and visibility"],
    [117, "The cost of a working clock"], [121, "Energy budgets and tick intervals"],
    [124, "Coherent access to a record"], [129, "Invariant observations"],
    [132, "Paying for a timing reference"], [137, "Small energy spread"], [140, "Mixtures and precision"],
    [143, "One detector across interventions"], [147, "The local observer"], [149, "Partial support"], [151, "Conservation errors"],
    [153, "Per-answer error"], [156, "Optimal decision"], [158, "Full detector cost"], [161, "Grouped answers"],
    [163, "A single change"], [164, "Hardest question"], [165, "Optimal offset"], [168, "Six-tick comparison"],
    [169, "A sealed pointer"], [170, "The write edge"], [172, "Local tables"], [173, "Offset score"], [174, "Yes or no"], [175, "The completion light"],
    [176, "Finite references"], [177, "Energy transfer"], [178, "Uniform noise"], [179, "Ladder profile"], [181, "Reference cost"], [182, "Variance scaling"], [183, "First pass"],
    [184, "Preparation spectrum"], [185, "Undo the gates"], [186, "Eight blocks"], [187, "Determinant"], [188, "Factors"], [189, "28 roots"], [190, "Endpoints and moments"],
    [191, "Group the bands"], [192, "Transfer the cost"], [193, "Correction"], [194, "Reuse the state"], [195, "Spread intervals"],
    [196, "Storage"], [197, "Occupied component"], [198, "18 integers"], [199, "Count shifts"], [200, "Joint guarantee"],
    [201, "Completion light"], [202, "Action error"], [203, "Energy shifts"], [204, "Dimension bound"], [205, "One gap"], [206, "18 transitions"], [207, "Arithmetic test"],
    [208, "Ninth power"], [209, "Trace rules"], [210, "Prime maps"], [211, "Rank test"], [212, "First cubic"], [213, "Six tests"], [214, "Independence"], [215, "Qubit cost"],
    [216, "Equal energies"], [217, "Reach every label"], [218, "Leading term"], [219, "Exact storage"],
    [220, "Finite exam"], [221, "72 tickets"], [222, "Wrong answers"], [223, "Product bound"], [224, "Equality"], [225, "Average loss"], [226, "Random readers"],
    [227, "Stationary inputs"], [228, "Marginals"], [229, "Energy marker"], [230, "Lost labels"], [231, "Why 28?"], [232, "Relative evolution"], [233, "Conditional curve"],
    [234, "Hidden bit"], [235, "Five words"], [236, "Full bands"], [237, "Phase triangle"], [238, "Half error"], [239, "Exchange"],
    [240, "Time outcomes"], [241, "Half-periods"], [242, "745 labels"], [243, "Label mass"], [244, "One measurement"], [245, "Two gaps"], [246, "Time window"], [247, "Decoding"],
    [248, "Minimum span"], [249, "Reflection"], [250, "Attainment"], [251, "Subdivision"], [252, "Phase precision"], [253, "Taylor bound"], [254, "Separation"], [255, "Positive weights"], [256, "Reproduction"],
    [257, "Opposite trends"], [258, "Coefficient"], [259, "Phase targets"], [260, "Four gaps"], [261, "Intermediate values"], [262, "Sequences"], [263, "Translated rules"], [264, "Interleaved trends"],
    [265, "Visible rank"], [266, "Independent shifts"], [267, "Energy split"], [268, "Count energies"], [269, "Build the reader"], [270, "Exact cost one"], [271, "Rank eighteen"], [272, "Finite readers"],
    [273, "Two states"], [274, "Pooled inputs"], [275, "Bayes error"], [276, "Mean dimension"], [277, "Equal priors"], [278, "Two-state clock"], [279, "Fixed references"],
    [280, "Strict mixedness"], [281, "Orthogonal pointers"], [282, "Mixed clock pair"],
    [283, "Program capacity"], [284, "Grid decoding"], [285, "Sharp bound"],
    [286, "Mixed references"], [287, "Purification"], [288, "Three minima"], [289, "Occupied levels"], [290, "Dephasing"],
    [291, "Phase cloning"], [292, "Amplitude rows"], [293, "Heralding cost"], [294, "Six levels"], [295, "Direct optimizer"],
    [296, "Physical operation"], [297, "Phase average"], [298, "Two filters"], [299, "Common frontier"],
    [300, "Middle shifts"], [301, "Interference"], [302, "Unique cloner"], [303, "Single operator"], [304, "Coherent penalty"],
    [305, "Event timing"], [306, "Earlier interval"], [307, "One grid"], [308, "Complete schedule"], [309, "Earlier evidence"],
    [310, "Sharp limits"], [311, "Conditioning"], [312, "Rare events"], [313, "Reconstruction"],
    [314, "Earlier records"], [315, "Kernel"], [316, "Last label"], [317, "Binary event"], [318, "Earlier bit"],
    [319, "Label ceiling"], [320, "Repeated phases"], [321, "Integer code"], [322, "Exact correction"],
    [323, "Label counts"], [324, "Label entropy"], [325, "Two schedules"], [326, "Best decoder"],
    [327, "Time grouping"], [328, "Ranking reversal"],
    [329, "Overlap bound"], [330, "Five lamp weights"], [331, "Probability ceiling"], [332, "Price of a perfect reading"],
    [333, "Free phase choices"], [334, "Four-row solution"], [335, "Three phase groups"], [336, "Sixteen ideal rows"],
    [337, "Restoring all 28 bands"], [338, "Exact correction"], [339, "745 labels"], [340, "Sharp time and lamp limit"],
    [341, "Row losses"], [342, "Near the target"], [343, "Two 90% schedules"],
    [344, "Arbitrary order"], [345, "Keeping the labels"], [346, "All system tests"], [347, "Inferring order"],
    [348, "Just two bits"], [349, "Cutoff signal"], [350, "Placing the cut"], [351, "Four schedules"],
    [352, "Profile theorem"], [353, "Rise and fall"], [354, "Placing visits"], [355, "Exact balance"], [356, "Keeping the signal"],
    [357, "Cutoff curves"], [358, "Actual cutoffs"], [359, "One clock, two rules"], [360, "Balanced example"],
    [361, "A unique origin"], [362, "No exact return"], [363, "Almost repeating"], [364, "Guessing the date"],
    [365, "Reading direction"], [366, "Fourteen lines"], [367, "A signed product"], [368, "Sampling step"], [369, "Exact recovery"], [370, "Noise tolerance"],
    [371, "One stable bit"], [372, "Two phases"], [373, "Exact labels"], [374, "Nearly swapped"], [375, "No other answer"], [376, "Decoding parity"],
    [377, "Sampling the bit"], [378, "Adaptive trees"], [379, "Stopping limits"], [380, "Fixed trials"], [381, "99% confidence"], [382, "Two tails"],
    [383, "Physical guarantee"], [384, "Integer phases"], [385, "Filter leakage"], [386, "Noise gain"], [387, "Signal size"],
    [388, "General direction test"], [389, "Balanced frequencies"], [390, "Near reflections"], [391, "Exact reflection"],
    [392, "Binary outcomes"], [393, "Strict majorities"], [394, "Fresh samples"], [395, "Stationary menu"],
    [396, "Two rhythms"], [397, "Closest approach"], [398, "Sharp tolerance"], [399, "Irrational ratios"], [400, "Four settings"], [401, "Feedback bound"], [402, "Trial cost"],
    [403, "Direct score"], [404, "Phase tolerance"], [405, "Energy partners"], [406, "Conserved readout"],
    [407, "Separable clocks"], [408, "Edge bounds"], [409, "Fixed energy"], [410, "Hidden phases"], [411, "Five sources"], [412, "Separable region"], [413, "Quantum region"], [414, "Quarter signal"],
    [415, "Energy leakage"], [416, "Matched labels"], [417, "Full record"], [418, "Sharp energy"], [419, "Attaining example"],
    [420, "Any changing state"], [421, "Phase probes"], [422, "Five readings"], [423, "Noisy area"], [424, "Entanglement test"], [425, "Silent Bell pair"],
    [426, "Shared phase"], [427, "Signed exchange"], [428, "Universal delay"], [429, "Hidden phases"], [430, "One or two copies"],
    [431, "Finite time average"], [432, "Unique pair sums"], [433, "Binary optimum"], [434, "Equal-sum blocks"], [435, "Worst direction"],
    [436, "Blind sectors"], [437, "Error floor"], [438, "Random baseline"],
    [439, "Certain reports"], [440, "One block"], [441, "Lucky phases"], [442, "Three outcomes"], [443, "Half the attempts"], [444, "Dephasing cost"],
    [445, "More copies"], [446, "Restricted range"], [447, "Copy lower bound"], [448, "Stopping paths"],
    [449, "Row circuits"], [450, "One shifted column"],
    [451, "Exact copy count"], [452, "Determinant test"], [453, "Canceling phases"],
    [454, "Sharp examples"], [455, "Two quiet halves"],
    [456, "Hidden modes"], [457, "Band cost"],
    [458, "Equal sums"], [459, "Canceling modes"], [460, "Overlapping intervals"],
    [461, "Two versus r + 1"], [462, "Report rate"], [463, "High reliability"], [464, "Phase distortion"],
    [465, "Small calibration errors"], [466, "One unknown drift"], [467, "Finite exclusion test"],
    [468, "Interior spacings"], [469, "Fixed endpoints"], [470, "Any time interval"],
    [471, "Almost no errors"], [472, "Phase error bounds"], [473, "A tight qubit test"], [474, "Two phase errors"], [475, "Quadratic phase"],
    [476, "Rational ladders"], [477, "Count digits"], [478, "Common grid"],
    [479, "Sector test"], [480, "Row spaces"], [481, "Both signs"],
    [482, "Copy budget"], [483, "Specified delays"], [484, "Live groups"], [485, "Unused slots"],
    [486, "Sum count"], [487, "Grid bits"], [488, "Narrow grids"],
    [489, "Least grid"], [490, "Forbidden values"], [491, "Shorter words"],
    [492, "Exact tolerance"], [493, "Offset pattern"], [494, "Strict rounding"],
    [495, "Subset sums"], [496, "Alternating rows"], [497, "276 triples"],
    [498, "Two copies"], [499, "Cancel rows"], [500, "Missing mode"], [501, "Weak Sidon"],
    [502, "Integer pairs"], [503, "Eight levels"],
    [504, "Positive gaps"],
    [505, "Fourths"], [506, "Exact grid"],
    [507, "One period"], [508, "Random waits"],
    [509, "Quadratic shifts"], [510, "Purity ceiling"],
    [511, "Centered phase"], [512, "Window length"], [513, "Order of limits"],
    [514, "48-level rate"], [515, "A fair tie"], [516, "48-level window"],
    [517, "Phase geometry"], [518, "Fejér comparison"], [519, "Equality cases"], [520, "Size correction"],
    [521, "Quantum weights"], [522, "Sign ceiling"], [523, "Orthogonal ticks"],
    [524, "Tick count"], [525, "Calibrated measurement"], [526, "An overloaded level"],
    [527, "Best Fourier delay"], [528, "Sixteen ticks"],
    [529, "Cyclic return"], [530, "Any purity"], [531, "Two exact costs"], [532, "Sharp supremum"],
    [533, "Quadratic conflict"], [534, "Best delay"], [535, "Delay stability"],
    [536, "Tick overlaps"], [537, "Lower comparison"], [538, "Sharp quarter"],
    [539, "Any schedule"], [540, "Frequency constraint"], [541, "Physical overlap"], [542, "Two rates"],
    [543, "Inverse reader"], [544, "Error limits"], [545, "Date error"],
    [546, "Phase variance"], [547, "Quadratic variance"], [548, "Sixteen dates"],
    [549, "Near-perfect dates"], [550, "Dimension loss"], [551, "Square-root reader"], [552, "Lower estimate"], [553, "Quarter law"],
    [554, "Fixed overlap"], [555, "One special level"], [556, "Optimal projector"], [557, "Opposite edges"],
    [558, "Same pairs"], [559, "Triangle trace"], [560, "Error ratio"],
    [561, "Cycle test"], [562, "Bias or order?"],
    [563, "Unknown basis"], [564, "Two ports"],
    [565, "Six permutations"], [566, "Two levels"],
    [567, "Cycle optimum"], [568, "Sector bounds"],
    [569, "Trace difference"], [570, "Delay sign"],
    [571, "Mixed ceiling"], [572, "Why cubes?"],
    [573, "One pair"], [574, "Sharp spectrum"], [575, "Flat states"],
    [576, "Fixed total"], [577, "Any frame"], [578, "Physical score"], [579, "Test the angles"],
    [580, "Pure inputs"], [581, "Adverse basis"], [582, "Zero overlaps"], [583, "One per port"],
    [584, "How many dates?"], [585, "Local matches"], [586, "Repeat phases"], [587, "Hidden start"],
    [588, "Sharp window"], [589, "Earlier dates"], [590, "Three dates"], [591, "Endpoint signal"],
    [592, "Overlapping dates"], [593, "A scalar per lag"], [594, "Enough triangles"],
    [595, "Every position"], [596, "Full turn"], [597, "Missing position"],
    [598, "Readings and span"], [599, "Choose labels"], [600, "One more label"],
    [601, "Continuous step"], [602, "Stationary encoding"],
    [603, "Conserving frames"], [604, "Physical calendars"], [605, "Sharp physical bounds"],
    [606, "Real delays"], [607, "Odd moments"], [608, "Symmetric energies"],
    [609, "Short delays"], [610, "Three dates"],
    [611, "Three-port optimum"], [612, "Short-delay advantage"],
    [613, "Uniform midpoint"], [614, "All short lists"],
    [615, "One fixed detector"],
    [616, "Reflected sources"], [617, "Calibration value"], [618, "Two-level cancellation"],
    [619, "Faintest exponent"],
    [620, "Moment ceiling"], [621, "Polygon optimum"],
    [622, "Unique optimal law"],
    [623, "First difference"], [624, "Unknown source"],
    [625, "Sampling noise"], [626, "Closure test"],
    [627, "Joint limits"],
    [628, "Conditional tests"], [629, "One joint effect"],
    [630, "Counting degrees"], [631, "Required sign"],
    [632, "Pair and triple"], [633, "Building a sign"], [634, "Budget test"],
    [635, "Counting changes"], [636, "Exact list cost"],
    [637, "Mirror limits"], [638, "Cuts at a limit"], [639, "Uniform cost"],
    [640, "Unknown spacing"], [641, "Four-port block"], [642, "One reader"],
    [643, "Finite step exam"], [644, "Positive weights"], [645, "Degree halving"],
    [646, "Centering dates"], [647, "Phase balance"],
    [648, "Odd factors"], [649, "Joint effects"], [650, "Exact hidden cost"],
    [651, "Seven steps"],
    [652, "Layout lotteries"], [653, "Shared frames"],
    [654, "Exact lottery test"], [655, "Finite calibration"], [656, "Minimum hard list"],
    [657, "Short certificates"], [658, "Calibration curve"], [659, "Measure the gain"],
    [660, "Physical envelope"], [661, "Uniform coefficients"], [662, "Low powers"], [663, "Attaining both rates"], [664, "Sharp signal powers"],
    [665, "Scaled spacing sets"], [666, "Attenuating the bias"], [667, "Degree classification"], [668, "Extra ports"], [669, "One-ninth window"],
    [670, "Two certificate types"], [671, "Six-step gain"], [672, "Exact search"],
    [673, "Comparing directions"], [674, "Collective upper bound"],
    [675, "A common shuffle"], [676, "Clock comparison"], [677, "Lost correspondence"], [678, "Noisy wiring"],
    [679, "Unknown convention"], [680, "A sharp ceiling"],
    [681, "The six-reading threshold"], [682, "One bad pair of frames"], [683, "Unequal short triples"],
    [684, "A universal grid"], [685, "Reading the centered law"], [686, "Recover the phases"], [687, "Remove the rotation"],
    [688, "One draw for two clocks"], [689, "A uniform margin"], [690, "Agreement alone"], [691, "Test two directions"],
    [692, "A shared memory"], [693, "Cancel retracings"], [694, "Four reflections"], [695, "A test of two routes"], [696, "Any event alphabet"], [697, "One qubit for all tests"], [698, "Local energy penalties"], [699, "The stationary record"],
    [700, "Remove the starting mark"], [701, "Path products"], [702, "A mixed preparation"], [703, "Local blindness"], [704, "Count zero modes"], [705, "Order without a start"],
    [706, "Count the returns"], [707, "Even and odd loops"], [708, "Which inputs survive?"], [709, "A finite test"],
    [710, "Which clocks wait longest?"], [711, "One residual direction"], [712, "All return amplitudes"], [713, "Permanent ambiguity"], [714, "Arbitrary early tests"],
    [715, "Three dates that can win"], [716, "The circle of signals"], [717, "Universal sharp score"], [718, "Stationary attainment"], [719, "Limit and near equality"],
    [720, "Unitary normal form"], [721, "Complete invariants"], [722, "Two optimal orientations"],
    [723, "Five dates beat three"], [724, "Use the neutral outcome"], [725, "The surviving five-cycle"], [726, "A stationary gap"],
    [727, "The real predecessor"], [728, "One input phase"],
    [729, "Joint effects"], [730, "Permutation sums"], [731, "A norm bound"],
    [732, "An isolated cycle"], [733, "Exact cycle scores"],
    [734, "Four distinct dates"], [735, "Two overlap patterns"], [736, "Cycle attenuation"],
    [737, "Stationary four-date law"], [738, "Five distinct dates"],
    [739, "One duplicated ray"], [740, "Four-input detector"], [741, "Four copies or five dates?"], [742, "Reproduce the table"],
    [743, "Writing and reversing a clock record"],
    [748, "Operating a clock from inside"],
    [753, "A prediction without a beginning"],
    [758, "Memory without a date"],
    [763, "Testing a recollection"],
    [766, "Did the observer acquire an answer?"],
    [780, "Matching records without observer labels"],
    [789, "What can two banks measure?"],
    [793, "Detecting a match by interference"],
    [796, "How much does a longer record tell us?"],
    [801, "Which flags answer the question?"],
    [804, "Which probabilities are fixed?"],
    [808, "The original six bits suffice"]
  ];
  function groups(parts, key) {
    if (key !== "time") return [[null,parts]];
    return clockTopics.map(([n,title], j) => [title,parts.slice(n-1,(clockTopics[j+1]?.[0] || parts.length+1)-1)]);
  }
  const rows = [];
  const byRoute = new Map();
  const keys = Object.keys(books);
  const kinds = {all: "All", guide: "Guides", note: "Notes", page: "Pages", lean: "Lean", check: "Checks",
                 media: "Media", source: "Source"};
  const sections = ["Which phase targets can be reached together?",
                    "What information survives a change of clock?",
                    "When do responses require an order?",
                    "What can observers change?"];
  const filmTitles = {dobby: "Quantum clocks with Dobby", scout: "Quantum clocks with Scout",
                      original: "The quantum clock puzzle"};
  const filmId = film => film.path.includes("/") ? film.path.split("/")[0] : "original";
  const detail = $("#detail");
  const query = $("#query");
  const library = $("#library");
  const filter = $("#bookFilter");
  let searchType = "all";
  let results = [];
  let shown = 0;
  let lastLibrary = "";
  let priorHit;
  let pending;
  let activeTerms = [];
  let indexed = false;

  function add(route, book, type, title, text, note, target) {
    if (byRoute.has(route)) throw Error("Duplicate entry " + route);
    const fresh = (type === "lean" || type === "source") &&
      (target?.m || target)?.path?.startsWith("studies/formal/");
    if (fresh) note += " · Formal extension";
    const row = {route, book, type, title, text, note, target, fresh};
    rows.push(row);
    byRoute.set(route, row);
    return row;
  }
  function link(route, label, className = "") {
    return `<a class="${className}" href="#${esc(route)}">${esc(label)}</a>`;
  }
  function browse(k, type, label) {
    return link(`library?book=${k}&type=${type}`, label);
  }
  function label(k) {
    return inquiryTitles.get(k) || (k ? books[k].short : "Collection");
  }
  function pdf(k, n = 1) {
    return `<a href="../${books[k].path}.pdf#page=${n}">PDF ↗</a>`;
  }
  function original(path, text) {
    return `<a href="../${esc(path)}">${esc(text)} ↗</a>`;
  }
  function directionIndex(entries) {
    return `<ul class="direction-index">${entries.map(([name, ref]) => `<li>
      <span>${esc(ref.item)}</span> ${link("proof/" + name, name.replace(/^ClockNetwork\./,""))}
      <p>${esc(ref.scope)}</p></li>`).join("")}</ul>`;
  }
  function inDirection(pages, note) {
    return `<aside class="module-scope direction-back"><strong>${link("direction", "Clock direction paper")}</strong>
      · ${esc(note)}<div>${pages.map(n => link("page/direction/" + n, "p. " + n)).join(" · ")}</div></aside>`;
  }

  /* INSERT FRONTIERS */

  function prepare() {
    const map = $("#map");
    const inventory = [];
    keys.forEach((k, i) => {
      const b = books[k];
      const item = $("#" + k);
      b.number = String(i + 1).padStart(2, "0");
      b.short = $(`#chapters a[href="#${k}"]`).textContent.slice(2).trim();
      b.title = $("h1", item).textContent;
      b.summary = $(".summary", item).textContent;
      b.moduleList = modules.filter(m => m.book === k);
      const paper = k === "direction";
      b.proofs = paper ? directionProofs.length : b.moduleList.reduce((n, m) => n + m.declarations.length, 0);
      const programs = checks.filter(c => paper ? c.directionPages : c.book === k);
      b.checks = programs.length;
      add(k, k, "guide", b.title, item.textContent, item.dataset.kind);
      filter.add(new Option(b.number + "  " + b.short, k));

      if (i % 3 === 0 && sections[i / 3]) {
        map.insertAdjacentHTML("beforeend", `<h3>${sections[i / 3]}</h3>`);
      }
      if (paper) map.insertAdjacentHTML("beforeend", "<h3>How long can direction stay hidden?</h3>");
      map.insertAdjacentHTML("beforeend", `<a href="#${k}" class="summary-link">
        <span>${b.number}</span><strong>${esc(b.short)}</strong>
        <p>${esc(b.summary)}</p><b aria-hidden="true">→</b></a>`);
      const resources = [
        browse(k, "page", b.pages.length + " pages"),
        browse(k, "lean", b.proofs + (paper ? " linked proofs" : " Lean results")),
        browse(k, "check", b.checks + (b.checks === 1 ? " check" : " checks")),
      ];
      const extension = derivations[k];
      const nav = `<div class="resource-links">${extension ? link(extension.start + 1,
        k === "cost" ? "Read the proof →" : "New derivation →") : ""}
        ${resources.join("")}${pdf(k)}</div>`;
      inventory.push(`<tr><td>${link(k, b.short)}</td>${resources.map(l => "<td>" + l + "</td>").join("")}</tr>`);
      item.insertAdjacentHTML("afterbegin", `<div class="kicker">${b.number} <i></i> ${esc(item.dataset.kind)}</div>`);
      $(".summary", item).insertAdjacentHTML("afterend", nav);
      item.insertAdjacentHTML("beforeend", `<div class="related">
          <h2>Explore the evidence</h2>
          <p>${link("page/" + k + "/1", k === "cost" ? "Original proof attempt →" : "Read the full manuscript →")} ${pdf(k)}</p>
          <details><summary>${b.pages.length} pages in this manuscript</summary>
          <ol class="directory">${b.pages.map((p, j) => `<li>${link(`page/${k}/${j+1}`, p.title)}</li>`).join("")}</ol></details>
          ${paper ? `<details><summary>${b.proofs} proof links by result</summary>
          ${directionIndex(directionProofs)}</details>` :
          `<details><summary>${b.proofs} named Lean results · ${b.moduleList.length} source file${b.moduleList.length === 1 ? "" : "s"}</summary>
          <ul class="directory">${b.moduleList.map(m => `<li>${link("source/" + m.path, filename(m.path))} (${m.declarations.length})</li>`).join("")}</ul></details>`}
          <details><summary>Programs and reference outputs</summary>
          <ul class="directory">${programs.map(c => `<li>${link(`check/${c.book}/${stem(c.path)}`, filename(c.path))}</li>`).join("")}</ul></details>
        </div>
        <nav class="prev-next" aria-label="Adjacent studies">
          ${i ? link(keys[i-1], "← " + label(keys[i-1])) : link("overview", "← Overview")}
          ${i+1 < keys.length ? link(keys[i+1], $("#chapters a[href='#" + keys[i+1] + "']").textContent.slice(2).trim() + " →") : link("evidence", "Evidence and limits →")}
        </nav>`);
    });
    for (const g of data.frontiers) {
      const count = modules.filter(m => m.book === g.id).reduce((a,m) => a + m.declarations.length, 0);
      const experiments = checks.filter(c => c.book === g.id).length;
      const notes = data.notes.filter(n => n.book === g.id).length;
      inventory.push(`<tr><td>${link(g.id,g.short)}</td><td>${browse(g.id,"note",notes + (notes===1 ? " note" : " notes"))}</td>
        <td>${browse(g.id,"lean",count+" Lean results")}</td><td>${experiments ? browse(g.id,"check",experiments+(experiments===1?" check":" checks")) : "—"}</td></tr>`);
    }
    $("#inventory").innerHTML = `<table><thead><tr><th>Study</th><th>Reading</th><th>Formal results</th><th>Programs</th></tr></thead><tbody>${inventory.join("")}</tbody></table>`;
    prepareInquiries();
    add("evidence", "", "guide", "Evidence and limits", $("#evidence").textContent, "Verification");
    for (const note of data.literature) {
      const paper = document.createElement("article");
      paper.innerHTML = note.html;
      const titles = $$("a[title]",paper).map(a=>a.title);
      const row = add(note.route, note.book, "guide", note.title,
        [paper.textContent, ...titles].join(" "), "Literature and novelty", note);
      if (note.n >= 39 && note.n <= 43) row.direction = true;
    }
    for (const pane of $$("#clockLab [data-pane]")) {
      add("time?lab=" + pane.dataset.pane, "time", "guide", $("h3", pane).textContent,
        pane.textContent, "Interactive clock experiment");
    }
    for (const panel of $$("#internal [data-switch]")) {
      add("internal?lab=" + panel.dataset.switch, "internal", "guide", $("h3",panel).textContent,
        panel.textContent, "Interactive switch experiment");
    }
    for (const [key, {parts, name, start, index}] of Object.entries(derivations)) {
      for (const part of parts) {
        const article = document.createElement("article");
        article.innerHTML = part.html;
        // The TeX annotation in MathML repeats the same formula as the visible layout.
        for (const node of $$("math", article)) node.replaceWith(" " + $("annotation",node).textContent + " ");
        add(start + part.n, key, "guide", part.title, article.textContent,
          name + " · " + part.n + " / " + parts.length, part);
      }
      $(index).innerHTML = groups(parts, key).map(([title, chapters]) => {
        const items = chapters.map(p => `<li>${link(start + p.n, p.title)}</li>`).join("");
        return title ? `<section><h3>${esc(title)}</h3><ol start="${chapters[0].n}">${items}</ol></section>` : items;
      }).join("");
    }
    for (const k of keys) {
      books[k].pages.forEach((p, j) => {
        const body = [p.tex, ...p.figures.flatMap(f => [f.alt, f.text])].join("\n");
        add(`page/${k}/${j+1}`, k, "page", p.title, body, "Page " + (j + 1), {page:p, n:j+1});
      });
    }
    for (const m of modules) {
      add("source/" + m.path, m.book, "source", filename(m.path), m.source, "Lean file", m);
      const lines = m.source.split("\n");
      for (const [name, first, last, deps, signature, uses] of m.declarations) {
        const code = lines.slice(first-1, last).join("\n");
        const entry = add("proof/" + name, m.book, "lean", name, code,
            filename(m.path) + " · " + first + "–" + last, {m, first, last, deps, signature, uses, usedBy:[]});
        entry.direction = books.direction.proofsByName[name];
        if (entry.direction) byRoute.get("source/" + m.path).direction = true;
      }
    }
    for (const row of rows) {
      if (row.type !== "lean") continue;
      for (const dep of row.target.uses) byRoute.get("proof/" + dep).target.usedBy.push(row.title);
    }
    for (const c of checks) {
      add(c.route || `check/${c.book}/${stem(c.path)}`, c.book, "check", filename(c.path),
          c.scope.purpose + "\n" + c.output + "\n" + c.source, c.parent ? c.path.split("/").slice(2).join("/") : "Program & output", c).direction = !!c.directionPages;
    }
    for (const m of support) {
      add("source/" + m.path, m.book, "source", filename(m.path), m.source, m.parent ? "Verification file" : "Supporting code", m);
    }
    for (const e of explorers) {
      const title = e.book === "arrow" ? "Arrow of time explorer" : "Causal order explorer";
      add("demo/" + e.book, e.book, "media", title, e.source, "Interactive", e);
    }
    for (const f of films) {
      const id = filmId(f);
      const cues = f.captions.trim().split(/\n\s*\n/).map(block => {
        const [, timing, ...words] = block.split("\n");
        const [time] = timing.split(" --> ");
        const [h,m,s] = time.replace(",", ".").split(":").map(Number);
        const seconds = 3600*h + 60*m + s;
        const at = Math.floor(seconds/60) + ":" + String(Math.floor(seconds%60)).padStart(2, "0");
        return {at, seconds, text:words.join(" ")};
      });
      add("film/" + id, "phase", "media", filmTitles[id], cues.map(c => c.text).join(" "),
          "Film & captions", {f, cues});
    }
  }

  // Only the family with the exact early zeros. See equations (9), (12), (16), (17).
  function directionExperiment() {
    const levels = $("#delayDimension"), cut = $("#delayCut");
    const chance = $("#delayChance"), angle = $("#delayAngle");
    const peak = d => Math.round(1000*d/(d+2));
    const set = (id, text) => { $("#delay"+id).textContent = text; };
    const score = x => x > 0 && x < 1e-8 ? "½ + " + x.toExponential(2) : (0.5+x).toFixed(10);
    const signed = x => !x ? "0" : (x < 0 ? "−" : "+") +
      (Math.abs(x) < 1e-6 ? Math.abs(x).toExponential(3) : Math.abs(x).toFixed(7));

    function paint(save = false) {
      const d = +levels.value, t = d-1, last = 2*t, end = +cut.value;
      const tuned = +chance.value === peak(d);
      const a2 = tuned ? d/(d+2) : +chance.value/1000;
      const degrees = +angle.value, theta = degrees*Math.PI/180;
      const radius = (1-a2)*a2**(d/2), max = 2/(d+2)*(d/(d+2))**(d/2);
      // Treat both real-axis positions exactly, including ±180 degrees.
      const parity = d%2 ? -1 : 1;
      const y = degrees%180 ? -parity*radius*Math.sin(theta) : 0;
      const x = parity*radius*Math.cos(theta);
      const signal = Math.abs(y), active = end === last ? signal : 0;
      const triple = `0, ${t}, ${last}`;
      set("D", d);
      set("End", end);
      set("A", (100*a2).toLocaleString("en-US", {maximumFractionDigits:3})+"%");
      set("Z", (degrees < 0 ? "−" : "")+Math.abs(degrees)+"°");
      set("Signal", signed(y));
      chance.setAttribute("aria-valuetext", $("#delayA").textContent+(tuned?" (optimal)":""));
      angle.setAttribute("aria-valuetext", degrees+" degrees");
      cut.setAttribute("aria-valuetext", `date ${end} of ${last}, starting at zero`);

      const track = $("#delayTrack");
      track.innerHTML = Array.from({length:last+1}, (_, j) => {
        const marked = j%t === 0;
        return `<i class="${marked ? "central" : ""} ${j <= end ? "ready" : ""} ${j===end ? "stop" : ""}"
          style="left:${100*j/last}%">${marked ? "<b>"+j+"</b>" : ""}</i>`;
      }).join("");
      track.style.setProperty("--through", (100*end/last)+"%");
      track.setAttribute("aria-label", `Dates zero to ${last}, available through ${end}. Central triple ${triple}.`);
      set("Status", !signal ? "Hidden forever. All closed products are real after removing the step phase." :
        !active ? `Still hidden. No selection through date ${end} beats chance, even with repeated inputs.` :
        `First win at date ${last}. Only the triple ${triple} works among ${last+1} consecutive dates.`);

      const cx = 92 + 58*x/max, cy = 82 - 58*y/max;
      $("#delayRing").setAttribute("r", 58*radius/max);
      $("#delayVector").setAttribute("d", `M92 82L${cx} ${cy}`);
      $("#delayPoint").setAttribute("cx",cx);
      $("#delayPoint").setAttribute("cy",cy);
      $("#delayCircle").setAttribute("aria-label", `Triangle relative to its center. Real displacement ${signed(x)}, imaginary part ${signed(y)}. Maximum radius ${max.toFixed(7)}.`);
      set("Three", score(active/Math.sqrt(3)));
      set("Four", end<3 ? "Needs 4 dates" : score(active/Math.sqrt(3)));
      set("Copies", score(active/Math.SQRT2));
      set("Five", d<3 ? "Doesn’t fit" : end<last ? "Needs date "+last : score((1+(1-a2)/9)*active/Math.sqrt(3)));
      set("Explain", !signal ? (radius ? "The triangle lies on the real axis. Try a quarter turn to reveal the sign." :
          "The orbit cycles through orthogonal rays. Move the return probability away from the endpoint.") :
        !active ? `The dot shows the complete triangle. Move the last date to ${last} to use it.` :
        (tuned && Math.abs(degrees)===90 ? "At the sharp maximum. " : "")+
        (y>0 ? "Positive orientation. " : "Negative orientation. ")+
        (d<3 ? "Only three dates fit. You can still repeat one." :
          `Double any central date to improve. The five-date test adds dates 1 and ${t+1}.`));
      if (save) {
        const state = new URLSearchParams({lab:"delay",d,last:end,p:chance.value,phase:degrees});
        history.replaceState(null, "", "#direction?" + state);
      }
    }
    levels.oninput = () => {
      const old = +cut.max/2+1;
      const complete = cut.value === cut.max;
      if (+chance.value === peak(old)) chance.value = peak(+levels.value);
      cut.max = 2*(+levels.value-1);
      if (complete) cut.value = cut.max;
      paint(true);
    };
    for (const s of [cut, chance, angle]) s.oninput = () => paint(true);
    for (const b of $$("#delayLab [data-delay]")) b.onclick = () => {
      const d = +levels.value, positive = d%2 ? 90 : -90;
      const mode = b.dataset.delay;
      if (mode === "flip") angle.value = -angle.value;
      else {
        cut.value = cut.max;
        chance.value = mode === "max" ? peak(d) : 500;
        angle.value = mode === "max" ? positive : mode === "real" ? (d%2 ? 0 : 180) : -positive;
      }
      paint(true);
    };
    paint();
    return params => {
      const number = (id, fallback) => /^-?\d{1,4}$/.test(params.get(id)) ? +params.get(id) : fallback;
      levels.value = number("d",6);
      const d = +levels.value;
      cut.max = 2*(d-1);
      cut.value = number("last",cut.max);
      chance.value = number("p",peak(d));
      angle.value = number("phase",d%2 ? 90 : -90);
      paint();
    };
  }

  function experiments() {
    for (const button of $$("[data-shape]")) {
      button.onclick = () => {
        const chain = button.dataset.shape === "chain";
        for (const option of $$("[data-shape]")) option.setAttribute("aria-pressed", option === button);
        $("#network").classList.toggle("chain", chain);
        $("#networkDesc").textContent = chain ? "A and C connect only through B." :
          "A and C are linked directly and through B. Each link carries one shared excitation.";
        $("#networkScore").textContent = chain ? "0.250000" : "0.603553";
        $("#routeLabel").textContent = chain ? "One route from A to C" : "Two routes from A to C";
        $("#networkNote").textContent = chain ?
          "A–C ceiling. Local readout can reach all three pair targets together." :
          "A–C ceiling. No two pairs can both reach their ceilings in the draft model.";
      };
    }
    function slider(id, update) {
      const input = $("#" + id);
      input.oninput = () => update(Number(input.value));
      input.oninput();
    }
    const range = (a, b) => a === b ? a : a + "–" + b;
    slider("stations", n => {
      const excess = (Math.SQRT2 - 1) * 2 ** (1-n);
      $("#stationCount").value = n;
      $("#ceiling").textContent = (0.5 + excess).toFixed(n > 18 ? 8 : 6);
      $("#oldRange").textContent = range(Math.ceil(n/2)-1, n-2);
      $("#newRange").textContent = n <= 6 ? String(n - 2) : range(Math.ceil(n/2), n-2);
      $("#tolerance").textContent = `Local parity scores 0.5, leaving ${excess.toFixed(n > 18 ? 8 : 6)} on the table. ${
        excess <= 0.001 ? "This is within 0.001 without any extra pairs." :
        "This strategy falls short of a 0.001 tolerance."}`;
    });
    const pct = x => (100*x).toFixed(2).replace(/\.?0+$/, "") + "%";
    slider("forceAngle", theta => {
      const contrast = theta === 90 ? 0 : Math.cos(theta * Math.PI / 180);
      $("#forceDegrees").value = theta + "°";
      for (const x of [0,1]) {
        const p = (1 + (2*x-1)*contrast)/2;
        const label = $("#force"+x);
        label.textContent = pct(p);
        $("b",label.parentNode).style.width = 100*p + "%";
      }
      $("#forceVerdict").textContent = theta === 90 ?
        "The observed bits agree perfectly. Forcing the input has no effect on the target." :
        (theta === 0 ? "Changing the source reproduces both observed branches." :
        "Changing the source "+(contrast > 0 ? "raises" : "lowers")+
        " the probability of one by "+(100*Math.abs(contrast)).toFixed(2)+" percentage points.")+
        " Counting every trial gives a signed difference of "+pct(contrast/2)+".";
    });
    function loopOdds() {
      const n = +$("#loopSites").value, prior = +$("#loopShare").value / 100;
      const excess = prior * 2**(-n);
      $("#loopSiteCount").value = n;
      $("#loopSharePct").value = pct(prior);
      $("#loopExcess").textContent = !excess ? "0" :
        excess < .0001 ? excess.toExponential(3) : String(+excess.toPrecision(5));
      $("#loopMillion").textContent = String(+(1e6*excess).toPrecision(5));
      $("#loopStory").textContent = !prior ? "Without the cyclic wiring the source odds survive intact." :
        "The extra weight is positive. "+(excess < 1e-6 ?
        "A measurement accurate only to one part per million could miss it." :
        "Adding one more site halves the excess.");
    }
    slider("loopSites",loopOdds);
    slider("loopShare",loopOdds);
    slider("controlEta", eta => {
      const d=.73, h=.83, t=Math.hypot(d+eta,h);
      const gap=4*d*eta/(t+Math.hypot(d-eta,h));
      $("#controlEtaValue").value = eta.toFixed(3);
      $("#controlField").textContent = (d*h/(d+eta)).toFixed(4);
      $("#controlRead").textContent = pct((1+h/t)/2);
      $("#controlClamp").textContent = pct((1+h/Math.hypot(d,h))/2);
      $("#controlStory").textContent = eta === 0 ?
        "The gap closes. The values show the limit of the symmetric ground state. At zero the ground state is no longer unique." :
        "The pair gap is "+gap.toFixed(5)+". As η decreases, the response approaches the clamped response and the gap narrows.";
    });
    slider("field", g => {
      const m = Math.sqrt(1-g*g);
      $("#fieldValue").value = g.toFixed(2);
      $("#nonzero").textContent = pct(m*m/4);
      $("#conditional").textContent = m ? pct((1+m)/2) : "No signs";
      $("#overall").textContent = pct(0.5 + m**3/8);
    });
    slider("routeSize", n => {
      $("#routeSizeValue").value = n;
      $("#routeCount").textContent = 2*n-1;
      $("#routeBad").textContent = n-3;
      $("#routeLoss").textContent = pct((n-3)/(2*n-1));
    });
    slider("attempts", n => {
      const left = (2/3) ** n;
      const optimum = 0.5 + (Math.SQRT2 - 1) / 8;
      $("#attemptValue").value = n;
      $("#cutScore").textContent = ((1-left)*optimum).toFixed(6);
      $("#cutDelta").textContent = (left*optimum).toFixed(6);
      $("#cutBound").textContent = left.toFixed(6);
      $("#progressBar span").style.width = (100*(1-left)) + "%";
      $(".progress-key span").textContent = "Completed · " + pct(1-left);
      $(".progress-key span:last-child").textContent = "Unfinished · " + pct(left);
      $("#progressBar").setAttribute("aria-label", `${pct(1-left)} completed, ${pct(left)} unfinished`);
    });
    slider("offsetBits", n => {
      const a = Math.PI / 4, bins = 2 ** n, m = 0.5 + (Math.SQRT2 - 1) / 8;
      const ratio = n ? Math.sin(a) / (bins * Math.sin(a / bins)) : 0.5;
      $("#offsetValue").value = n;
      $("#guessedScore").textContent = (m * ratio).toFixed(6);
      $("#fullScore").textContent = (m * Math.sin(a) / a).toFixed(6);
      const story = !n ? "Angles just above −180° and just below +180° average to 0°. Without a bit, the prediction points in the opposite direction."
        : n === 1 ? "The first bit separates the two sides of the angle cut. The two midpoint predictions are −157.5° and +157.5°."
        : `Each additional bit halves the uncertainty. There are ${bins} possible midpoints. Every prediction is within ${45 / bins}° of the final angle.`;
      $("#offsetStory").textContent = story;
      const x = t => 150 + 86 * Math.cos(t), y = t => 104 - 86 * Math.sin(t);
      const points = Array.from({length:bins}, (_,j) => {
        const t = n ? Math.PI - a + (2*j+1)*a/bins : 0;
        const ray = bins <= 8 ? `<line x1="150" y1="104" x2="${x(t)}" y2="${y(t)}" />` : "";
        const r = bins <= 8 ? 5 : bins <= 16 ? 3 : 1.7;
        return `${ray}<circle class="tip" cx="${x(t)}" cy="${y(t)}" r="${r}" />`;
      });
      $("#phaseArc").innerHTML = `<title id="phaseDesc">Predictions for an initial angle of 180°. ${story}</title>
        <circle cx="150" cy="104" r="86" fill="#fffef9" stroke="#a1bdb5" stroke-width="1.5"/>
        <path d="M54 104H246M150 18V190" stroke="#b8ccc4" stroke-dasharray="4 4"/>
        <path d="M${x(Math.PI-a)} ${y(Math.PI-a)} A86 86 0 0 0 ${x(Math.PI+a)} ${y(Math.PI+a)}"
          stroke="var(--sea)" stroke-width="11" stroke-linecap="round" fill="none"/>
        ${points.join("")}
        <circle cx="150" cy="104" r="3.5" fill="var(--deep)" />
        <text x="46" y="109" text-anchor="end">±180°</text><text x="254" y="109">0°</text>
        <text x="80" y="32" text-anchor="end">135°</text><text x="80" y="185" text-anchor="end">−135°</text>`;
    });
    sixStations();
    satelliteTest();
  }

  // The index is 4x + y. The two most significant bits encode x in both layouts.
  const sixCases = {
    miss: ["No connected cover", 15],
    single: ["One crossing link", 15],
    double: ["Two crossing links", 15],
    star: ["Three-link star", 18,
      "One hub sees all three Bell links. A dependence between three two-component vectors forces two incompatible scales."],
    chain: ["Bent path", 19,
      "Two cross terms must stay visible inside a two-dimensional span. Neither possible endpoint scale can sustain them."],
    crossed: ["Crossed path", 18,
      "The middle Bell link forces rank at most two. The two satellite tables then separate, and the determinant test rules out this path."],
    straight: ["Straight path", 18,
      "Four determinants would have to balance. Two shrink much faster than the other two, which makes that equality impossible."],
    alternating: ["Alternating triangle", 20,
      "The three assisted stations alternate with three isolated ones. One block must shrink. Four entries of the full measurement then force a contradiction."]
  };

  function sixKey(text) {
    const codes = text.split(" ").map(s => [...s].sort().join("")).sort().join(" ");
    return Object.hasOwn(data.layouts, codes) ? codes : null;
  }

  function sixStations() {
    const menus = $$(".six-selects select");
    const points = Array.from({length:6}, (_, i) =>
      [146 + 114*Math.sin(i*Math.PI/3), 146 - 114*Math.cos(i*Math.PI/3)]);
    for (const menu of menus) {
      for (let a = 0; a < 6; a++) for (let b = a+1; b < 6; b++) {
        menu.add(new Option(a + " – " + b, String(a) + b));
      }
      menu.onchange = () => paint(true);
    }
    function set(key, save = false) {
      const codes = key.split(" ");
      menus.forEach((m, i) => { m.value = codes[i]; });
      paint(save);
    }
    function paint(save) {
      const chosen = menus.map(m => m.value).sort();
      const key = chosen.join(" ");
      const {kind, detail, row, normal, term} = data.layouts[key];
      const [name, section, why] = sixCases[kind];
      let message = why;
      if (kind === "miss") {
        const i = Number(detail[0]);
        message = `Each group connected by Bell links misses a sensing edge. For instance, the group containing station 0 misses ${i}–${(i+1)%6}.`;
      } else if (!why) {
        const [labs, bits] = detail.split(" ");
        message = `Group stations 0 to 5 as ${labs}. Assign the sensing edges ${bits}, starting at 0–1. This gives the ${kind === "single" ? "four" : "five"}-laboratory experiment.`;
      }
      const ring = `<polygon points="${points.map(p => p.join(",")).join(" ")}"/>`;
      let paths = "";
      for (const edge of new Set(chosen)) {
        const [a,b] = [...edge].map(Number);
        const [x,y] = points[a], [u,v] = points[b];
        const n = chosen.filter(e => e === edge).length;
        const dx = u-x, dy = v-y, distance = Math.hypot(dx,dy);
        const adjacent = b-a === 1 || b-a === 5;
        for (let i = 0; i < n; i++) {
          const offset = adjacent ? (b-a === 1 ? 1 : -1) * (34+32*i) : (i-(n-1)/2)*39;
          const cx = (x+u)/2 - dy/distance*offset, cy = (y+v)/2 + dx/distance*offset;
          paths += `<path d="M${x} ${y} Q${cx} ${cy} ${u} ${v}"/>`;
        }
      }
      const nodes = points.map(([x,y],i) => `<g transform="translate(${x} ${y})" class="${key.includes(String(i)) ? "assisted" : "isolated"}">
        <circle r="18"/><text y="5">${i}</text></g>`).join("");
      $("#sixRing").innerHTML = `<title id="sixDesc">Six sensing edges. Bell pairs ${key}. ${name}.</title>${ring}${paths}${nodes}`;
      $("#sixShape").textContent = name;
      $("#sixReason").textContent = message;
      $("#sixArgument").href = "#ring/" + section;
      $("#sixArgument").textContent = "Read the argument · " + section + " →";
      $("#sixWitness").textContent = "After reordering and symmetry · " + normal;
      $("#sixProof").href = "#proof/RingSix." + row;
      $("#sixProof").textContent = `Lean row ${row.slice(4).replace("_", "·")} · term ${term} →`;
      for (const b of $$("[data-links]")) b.setAttribute("aria-pressed", b.dataset.links === key);
      if (save) history.replaceState(null, "", "#cost?layout=" + key.replaceAll(" ", "+"));
    }
    for (const b of $$("[data-links]")) b.onclick = () => set(b.dataset.links, true);
    set("02 04 24");
    showLayout = set;
  }
  let showLayout;

  function satelliteTest() {
    const layouts = {
      one: {ref:5, order:"PAQC", digits:"abdc", links:["AC"], axis:"cd",
        sites:{P:[32,143], A:[160,33], Q:[288,143], C:[160,253]}},
      two: {ref:2, order:"PACQB", digits:"atbdd", links:["AB","CB"], axis:"td",
        sites:{P:[30,158], A:[84,36], C:[236,36], Q:[290,158], B:[160,253]}}
    };
    const bits = i => i.toString(2).padStart(2,"0");
    const pair = i => `(${bits(i >> 2)}, ${bits(i & 3)})`;
    const outer = a => a === "P" || a === "Q";
    let mode = "one", cell = 15, frozen = false;
    const grid = $("#cellGrid");
    const labels = [0,1,2,3].map(i => `<span>${bits(i)}</span>`).join("");
    grid.innerHTML = `<span>x / y</span>${labels}`;
    for (let i=0; i<4; i++) {
      grid.insertAdjacentHTML("beforeend", `<span>${bits(i)}</span>`);
      for (let j=0; j<4; j++) {
        const button = document.createElement("button");
        const z = 4*i+j;
        button.dataset.cell = z;
        button.onclick = () => { cell = z; paint(); };
        grid.append(button);
      }
    }
    const buttons = $$("button",grid);
    grid.onkeydown = e => {
      const step = {ArrowLeft:-1,ArrowRight:1,ArrowUp:-4,ArrowDown:4}[e.key];
      if (!step) return;
      e.preventDefault();
      const next = cell+step;
      if (buttons[next] && (Math.abs(step) === 4 || (next >> 2) === (cell >> 2))) {
        buttons[next].click();
        buttons[next].focus();
      }
    };
    for (const b of $$("[data-mode]")) b.onclick = () => { mode = b.dataset.mode; paint(); };
    for (const b of $$("[data-freeze]")) b.onclick = () => { frozen = b.dataset.freeze === "yes"; paint(); };

    function paint() {
      const {ref,order,digits,links,axis,sites} = layouts[mode];
      for (const b of $$("[data-mode]")) b.setAttribute("aria-pressed", b.dataset.mode === mode);
      for (const b of $$("[data-freeze]")) b.setAttribute("aria-pressed", (b.dataset.freeze === "yes") === frozen);
      $("#wordAxes").textContent = `x = ab   ·   y = ${axis}`;
      buttons.forEach((button,z) => {
        const corner = z === 0 || z === 15;
        const name = z === ref ? "reference" : corner ? "constant" : "ordinary";
        button.setAttribute("aria-pressed", z === cell);
        button.setAttribute("aria-label", `Cell ${pair(z)}, ${name}`);
        button.tabIndex = z === cell ? 0 : -1;
        button.textContent = z === ref ? "✧" : corner ? "○" : "·";
        button.className = name;
      });
      const bit = (site,d) => ((outer(site) && frozen ? ref : cell) >> (3-("ab"+axis).indexOf(d))) & 1;
      const line = (a,b,cls) => `<path class="${cls}" d="M${sites[a]}L${sites[b]}"/>`;
      const badge = ([x,y],r,txt,cls) => `<g transform="translate(${x} ${y})" class="${cls}">
        <circle r="${r}"/><text dy=".35em">${txt}</text></g>`;
      const bad = [], description = [];
      let svg = links.map(([a,b]) => line(a,b,"aux")).join("");
      for (let i=0; i<order.length; i++) {
        const a = order[i], b = order[(i+1)%order.length], d = digits[i];
        const u = bit(a,d), v = bit(b,d);
        const mismatched = u !== v;
        const along = t => sites[a].map((x,j) => x*(1-t) + sites[b][j]*t);
        description.push(`${a} to ${b}, bit ${d}, ${u} and ${v}`);
        if (mismatched) bad.push(a + "–" + b);
        svg += line(a,b,mismatched ? "split" : "sense");
        svg += badge(along(.29),11,u,mismatched ? "wrong" : "digit");
        svg += badge(along(.71),11,v,mismatched ? "wrong" : "digit");
        svg += badge(along(.5),12,d,"letter");
      }
      svg += [...order].map(a => badge(sites[a],21,a,outer(a) ? "outer" : "lab")).join("");
      $("#swapRing").innerHTML = `<title id="swapDesc">${description.join(". ")}. Bell links ${links.join(", ")}.</title>` + svg;
      $("#swapResult").textContent = bad.length ? `${bad.length} mismatched edge${bad.length === 1 ? "" : "s"}` : "All endpoints agree";
      $("#swapTest").textContent = `T(${pair(cell)}, ${pair(frozen ? ref : cell)})`;
      $("#swapWhy").textContent = bad.length ?
        `${bad.join(", ")} ${bad.length === 1 ? "has" : "have"} conflicting bits. The input lies outside the signal code. The local effects still have to sum to the identity here.` :
        frozen ? (cell === ref ? "This is the reference word. Choose (11, 11) to see what changes at the satellites." :
          "Only the internal bit t differs from the reference. Neither P nor Q sees it. Choose (11, 11) to see a mismatch.") :
        `Both ends use the same word. Freeze P and Q at ${pair(ref)} to see which endpoint labels change.`;
    }
    paint();
  }

  function codeBlock(text, first = 0) {
    // Keep the source selectable without copying line numbers.
    const body = first ? text.split("\n").map((line, i) =>
      `<span data-line="${first+i}">${esc(line)}</span>`).join("\n") : esc(text);
    return `<pre tabindex="0"><code>${body}</code></pre>`;
  }
  function toolbar(text, links) {
    return `<div class="file-bar"><span>${esc(text)}</span><div>${links}</div></div>`;
  }
  function scope(m) {
    if (m.scope.case) {
      const note = m.scope.purpose ? "Reproduced calculation" : "Scope of this investigation";
      return `<aside class="module-scope"><p>${note} · ${link(m.scope.case,m.scope.title)}</p>
        ${m.scope.checked ? "<p>"+esc(m.scope.checked)+"</p><p>"+esc(m.scope.outside)+"</p>" : ""}</aside>`;
    }
    const links = m.scope.pages.map(n => link(`page/${m.book}/${n}`, "p. " + n));
    if (m.scope.review) links.unshift(link(m.scope.review, byRoute.get(m.scope.review).title));
    if (m.scope.part) {
      const {parts, start} = derivations[m.book];
      const p = parts[m.scope.part - 1];
      links.unshift(link(start + p.n, "Derivation " + p.n + " · " + p.title));
    }
    if (m.scope.purpose) return `<aside class="module-scope">
      <p>${esc(m.scope.purpose)}</p><div>Related text · ${links.join(" · ")}</div></aside>`;
    return `<aside class="module-scope">
      <p><strong>In ${esc(filename(m.path))}</strong> · ${esc(m.scope.checked)}</p>
      <p><strong>Outside the module</strong> · ${esc(m.scope.outside)}</p>
      <div>Related text · ${links.join(" · ")}</div>
    </aside>`;
  }
  function relatedWork(row) {
    const {n, title, html, tex} = row.target;
    const notes = data.literature;
    const menu = notes.map(item=>item.n === n ?
      `<span aria-current="page">${esc(item.label)}</span>` : link(item.route,item.label));
    const next = notes[n] || notes[0];
    const prev = notes[n-2];
    detail.innerHTML += `<nav class="paper-tabs" aria-label="Literature and novelty">${menu.join("")}</nav>
      <div class="kicker">Related work <i></i> ${n} / ${notes.length}</div>
      <h1>${esc(title)}</h1>
      <article class="manuscript derivation paper-note">${html}</article>
      <nav class="prev-next step-nav" aria-label="Literature navigation">
        ${prev ? link(prev.route,"← "+prev.label) : link("overview","← Research guide")}
        ${link(next.route, next.label+" →")}
      </nav>
      <div class="related">
        <details class="tex"><summary>Markdown and equations</summary>${codeBlock(tex)}</details>
        <p class="caption">${original("studies/formal/RELATED_WORK.md","Complete literature review")}</p>
      </div>`;
    const paper = $(".paper-note",detail);
    const sources = $$('a[href^="https://"][title]',paper);
    if (sources.length) {
      const list = sources.map(a=>`<li><a href="${esc(a.href)}">${esc(a.title)} ↗</a>
        <span>${esc(a.textContent)} · ${esc(a.hostname)}</span></li>`);
      paper.insertAdjacentHTML("beforeend", `<section class="papers-cited">
        <h2>Papers cited here</h2><ol>${list.join("")}</ol></section>`);
    }
    wrapMath();
  }
  function derivation(row) {
    const {n, title, html, tex} = row.target;
    const {parts, start, name, file} = derivations[row.book];
    const prev = n === 1 ? link(row.book,"← Overview") : link(start + (n-1), "← Previous");
    const next = n === parts.length ? link(row.book,"Overview →") : link(start + (n+1), "Next →");
    const related = books[row.book].moduleList.filter(m => m.scope.part === n);
    const examples = checks.filter(m => m.book === row.book && m.scope.part === n);
    const declarations = related.reduce((total,m) => total + m.declarations.length, 0);
    const options = groups(parts, row.book).map(([topic, chapters]) => {
      const choices = chapters.map(p => `<option value="${p.n}"${n === p.n ? " selected" : ""}>${p.n} · ${esc(p.title)}</option>`).join("");
      return topic ? `<optgroup label="${esc(topic)}">${choices}</optgroup>` : choices;
    }).join("");
    detail.innerHTML += `<div class="page-picker">
        ${prev}<select aria-label="Jump to ${row.book === 'cost' ? 'ring proof' : 'clock derivation'} section">${options}
        </select>${next}
      </div>
      <div class="kicker">${name} <i></i> ${n} / ${parts.length}</div>
      <h1>${esc(title)}</h1>
      <article class="manuscript derivation">${html}</article>
      <nav class="prev-next step-nav" aria-label="Proof navigation">${prev}
        ${n < parts.length ? link(start+(n+1), parts[n].title + " →") : next}</nav>
      <div class="related">
        <h2>Check this step</h2>
        ${examples.map(c => `<p>${link("check/" + row.book + "/" + stem(c.path),filename(c.path))} ${esc(c.scope.purpose)}</p>`).join("")}
        <details><summary>${related.length} Lean file${related.length === 1 ? "" : "s"} · ${declarations} named results</summary>
        ${related.map(m => `<p>${link("source/"+m.path,filename(m.path))} ${esc(m.scope.checked)}</p>`).join("")}</details>
        <details class="tex"><summary>Markdown and equations</summary>${codeBlock(tex)}</details>
        <p class="caption">${original("studies/formal/" + file,"Complete derivation")} ${link(row.book,"Return to the study guide")}</p>
      </div>`;
    if (row.book === "time" && n === 743) orderExperiment($(".derivation",detail));
    if (row.book === "time" && n === 748) localExperiment($(".derivation",detail));
    if (row.book === "time" && n === 753) stillExperiment($(".derivation",detail));
    if (row.book === "time" && n === 758) residentNotebook($(".derivation",detail));
    if (row.book === "time" && (n === 764 || n === 771)) residentInterference($(".derivation",detail),n === 771);
    if (row.book === "time" && n === 773) residentNeighbour($(".derivation",detail));
    if (row.book === "time" && n === 777) residentGuess($(".derivation",detail));
    if (row.book === "time" && n === 780) overlapRecords($(".derivation",detail));
    if (row.book === "time" && n === 783) overlapWiring($(".derivation",detail));
    if (row.book === "time" && n === 792) overlapPhase($(".derivation",detail));
    if (row.book === "time" && n === 796) overlapStack($(".derivation",detail));
    if (row.book === "time" && n === 802) overlapProbes($(".derivation",detail));
    $(".page-picker select", detail).onchange = e => location.hash = start + e.target.value;
    wrapMath();
  }
  function revision(k,n) {
    if (k === "time") {
      const part = data.emergence[([1,22,17,21,11,9,9,9,18,20,24,25,10,12,14,1][n-1] || 1)-1];
      return `<p class="revision">New local clock model · ${link("emergence/" + part.n, part.title)}</p>`;
    }
    if (k !== "cost" && k !== "readout") return "";
    if (k === "readout") return `<p class="revision">Later result · ${link("cost","The formal extension sharpens the lower bound for N ≥ 4 and settles N = 6.")}</p>`;
    const part = ring[[1,6,8,9,10,7,10,13][n-1]-1];
    return `<p class="revision">Original proof attempt · This page predates the Lean proof. Read
      ${link("ring/" + part.n, part.title)} in the new derivation.</p>`;
  }
  function manuscript(row) {
    const {page, n} = row.target;
    const k = row.book;
    const {path, pages} = books[k];
    const prev = n === 1 ? link(k, "← Guide") : link(`page/${k}/${n-1}`, "← Previous");
    const next = n === pages.length ? link(k, "Guide →") : link(`page/${k}/${n+1}`, "Next →");
    const related = books[k].moduleList.filter(m => m.scope.pages.includes(n));
    const examples = checks.filter(c => k === "direction" ? c.directionPages?.includes(n) :
      c.book === k && c.scope.pages.includes(n));
    const indexedProofs = k === "direction" ? directionProofs.filter(([, ref]) => ref.pages.includes(n)) : [];
    detail.innerHTML += `<div class="page-picker">
        ${prev}<select aria-label="Jump to manuscript page">${
          pages.map((p,i) => `<option value="${i+1}"${n === i+1 ? " selected" : ""}>${i+1} · ${esc(p.title)}</option>`).join("")
        }</select>${next}
      </div>
      <div class="kicker">${k === "direction" ? "Private paper draft" : "Manuscript"} · ${n} / ${pages.length}${k !== "direction" && page.section ? " · Section " + esc(page.section) : ""}</div>
      <h1>${esc(page.title)}</h1>
      <div class="resource-links">${browse(k, "page", "All pages")}${browse(k, "lean", "Lean proofs")}${browse(k, "check", "Checks")}${pdf(k, n)}</div>
      ${revision(k,n)}<article class="manuscript${k === "direction" ? " direction-text" : ""}">${page.html}</article>
      ${page.figures.map(f => `<details class="figure-text"><summary>Figure description and labels</summary>
        <p>${esc(f.alt)}</p><p class="caption">${esc(f.text)}</p></details>`).join("")}
      ${indexedProofs.length ? `<details class="paper-proofs" open><summary>Lean proofs for this page · ${indexedProofs.length}</summary>
        ${directionIndex(indexedProofs)}</details>` : ""}
      ${derivations[k] ? `<details><summary>Related formal work · ${related.length} modules</summary>
        <ul class="directory">${related.map(m => `<li>${link("source/"+m.path, filename(m.path))}</li>`).join("")}</ul></details>` :
        related.length ? `<div class="related"><h2>Related formal work</h2>${
        related.map(m => link("source/" + m.path, filename(m.path) + " →") + scope(m)).join("")
      }</div>` : ""}
      ${examples.length ? `<div class="related"><h2>Related computations</h2>${
        examples.map(c => `<p>${link(`check/${c.book}/${stem(c.path)}`, filename(c.path))} ${esc(c.scope.purpose)}</p>`).join("")
      }</div>` : ""}
      <details class="tex"><summary>LaTeX for this page</summary>${codeBlock(page.tex)}</details>
      <p class="caption">Reflowed from ${original(path + ".tex", filename(path) + ".tex")}. For the original layout, see the ${pdf(k,n)}.</p>
      <nav class="prev-next" aria-label="Page navigation">${prev}${next}</nav>`;
    $(".page-picker select", detail).onchange = e => location.hash = `page/${k}/${e.target.value}`;
    wrapMath();
  }
  function wrapMath() {
    for (const node of $$('math[display="block"], table', detail)) {
      const wrap = document.createElement(node.localName === "math" ? "span" : "div");
      wrap.className = node.localName === "math" ? "formula" : "table-wrap";
      node.before(wrap);
      wrap.append(node);
      if (node.dataset.tag) {
        const tag = document.createElement("span");
        tag.className = "eq-no";
        tag.textContent = "(" + node.dataset.tag + ")";
        wrap.append(tag);
      }
    }
  }
  function fitMath() {
    // Inline MathML is indivisible. Give only oversized expressions a
    // scrollable line and keep ordinary formulas on the text baseline.
    const paper = $(".manuscript", detail);
    if (!paper) return;
    const changes = [];
    for (const math of $$('math[display="inline"]', paper)) {
      if (math.closest("table")) continue;
      const parent = math.closest("p,li,h2,article");
      const wrapped = math.parentElement.classList.contains("long-math");
      // An inline MathML box can shrink even while its operators extend beyond it.
      const wide = Math.max(math.scrollWidth, math.getBoundingClientRect().width) > parent.clientWidth - 1;
      if (wrapped !== wide) changes.push([math, wide]);
    }
    for (const [math, wide] of changes) {
      if (wide) {
        const wrap = document.createElement("span");
        wrap.className = "formula long-math";
        math.before(wrap);
        wrap.append(math);
      } else math.parentElement.replaceWith(math);
    }
  }
  function proofLinks(uses, usedBy) {
    if (!uses.length && !usedBy.length) return "";
    const group = (heading, refs, style) => !refs.length ? "" :
      `<div class="${style}"><h3>${heading} <span>${refs.length}</span></h3>
        <ul>${refs.map(name => `<li>${link("proof/" + name, name)}</li>`).join("")}</ul></div>`;
    return `<nav class="proof-links" aria-label="Related Lean theorems">
      ${group("Uses", uses, "uses")}${group("Used by", usedBy, "used-by")}
      <p class="caption">Named results referenced in the checked statements and proof terms, including through auxiliary proofs. Definitions and external libraries are omitted.</p>
    </nav>`;
  }
  function proof(row) {
    const {m, first, last, deps, signature} = row.target;
    const assumptions = deps === "-" ? "No axioms" : deps.split(",").join(" · ");
    const index = m.declarations.findIndex(d => d[0] === row.title);
    const near = pos => m.declarations[pos] && "proof/" + m.declarations[pos][0];
    detail.innerHTML += `<div class="kicker">Lean · ${esc(row.note)}</div>
      <h1 class="symbol">${esc(row.title)}</h1>
      <div class="resource-links">${link("source/" + m.path, "Full module")}${browse(m.book,"lean","Proofs in this study")}${original(m.path, "Original file")}</div>
      <p class="deps"><strong>Axiom dependencies</strong> ${esc(assumptions)}</p>
      ${row.direction ? inDirection(row.direction.pages, row.direction.item + " · " + row.direction.scope) : ""}
      <details class="signature"><summary>Lean statement with section parameters and hypotheses</summary>${codeBlock(signature)}</details>
      ${toolbar("Lean 4.24.0 · lines " + first + "–" + last, '<button id="wrap">Wrap lines</button>')}
      ${codeBlock(row.text, first)}
      ${proofLinks(row.target.uses, row.target.usedBy)}
      <p class="caption">This is the declaration as written. Section variables, definitions and earlier hypotheses appear in ${link("source/" + m.path, filename(m.path))}. The <a href="#${m.book}">study guide</a> explains the scope of the proof.</p>
      ${scope(m)}
      <nav class="prev-next" aria-label="Nearby declarations">
        ${near(index-1) ? link(near(index-1), "← Previous proof") : link("source/" + m.path, "← Module")}
        ${near(index+1) ? link(near(index+1), "Next proof →") : link("source/" + m.path, "Module →")}
      </nav>`;
    wrapButton();
  }
  function wrapButton() {
    $("#wrap").onclick = e => {
      const wrapping = $(".file-bar + pre", detail).classList.toggle("wrap");
      e.currentTarget.textContent = wrapping ? "Scroll lines" : "Wrap lines";
    };
  }
  function source(row) {
    const m = row.target;
    const imports = m.scope?.part ? [...m.source.matchAll(/^import (?:Formal\.)?(\w+)$/gm)]
      .map(([,name]) => link("source/studies/formal/" + name + ".lean", name)) : [];
    const list = m.declarations ?
      `<details><summary>${m.declarations.length} declarations in this module</summary><ul class="directory">
        ${m.declarations.map(d => `<li>${link("proof/" + d[0],d[0])}</li>`).join("")}</ul></details>` : "";
    detail.innerHTML += `<div class="kicker">${row.note}</div><h1>${esc(row.title)}</h1>
      <div class="resource-links">${browse(row.book, "source", "Study sources")}${original(m.path, "Original file")}</div>
      ${m.scope ? scope(m) : ""}
      ${imports.length ? `<p class="caption">Local imports · ${imports.join(" · ")}</p>` : ""}${list}
      ${toolbar(m.path, '<button id="wrap">Wrap lines</button>')}
      ${codeBlock(m.source, 1)}`;
    wrapButton();
  }
  function check(row) {
    const c = row.target;
    const interpreter = c.parent ? "python3 -I -B -Werror" : c.path.endsWith(".py") ? "python3 -Werror" : "node";
    const drift = c.path.endsWith("check_swap.py") ?
      " The new run printed a maximum error of 4.72e−16. The archived run below printed 4.16e−16. Both pass the 2e−12 tolerance." :
      c.book === "internal" ? " Reference values come from the supplied checks.json. Diagonalization and logarithms can differ in the final digits across platforms." : "";
    const supporting = support.filter(p => p.book === c.book && c.source.includes("from " + stem(p.path) + " import"));
    const files = supporting.map(p => link("source/" + p.path, filename(p.path)));
    const demo = c.path.endsWith("explorer_test.js") ? link("demo/" + c.book, "Explore in browser") : "";
    detail.innerHTML += `<div class="kicker">Computational check</div><h1>${esc(row.title)}</h1>
      <div class="resource-links">${browse(row.book, "check", "Checks in this study")}${files.join("")}${demo}${original(c.path, "Original program")}</div>
      ${scope(c)}
      ${c.directionPages ? inDirection(c.directionPages, "Reproduce examples and scores") : ""}
      <p class="caption">Run <code>${esc(interpreter + " " + row.title)}</code> in <code>${esc(c.path.slice(0, -row.title.length))}</code>.${drift}</p>
      <h2>Reference output</h2>${codeBlock(c.output)}
      <details open><summary>Program source</summary>${codeBlock(c.source,1)}</details>`;
  }

  function media(row) {
    const e = row.target;
    if (!e.f) {
      detail.innerHTML += `<div class="file-bar"><h1>${esc(row.title)}</h1>${original(e.path, "Open standalone")}</div>
        <iframe title="${esc(row.title)}" sandbox="allow-scripts"></iframe>
        <p class="caption">Original interactive supplied with the ${link(e.book, label(e.book))} study.
        ${link("check/" + e.book + "/explorer_test", "Read the logic checks")}.</p>`;
      $("iframe", detail).srcdoc = e.source;
      return;
    }
    const {f,cues} = e;
    const vtt = "WEBVTT\n\n" + f.captions.replace(/(\d\d:\d\d:\d\d),(\d{3})/g, "$1.$2");
    detail.innerHTML += `<div class="kicker">Film · Illustration</div><h1>${esc(row.title)}</h1>
      <video controls playsinline preload="none" src="${f.path}.mp4" poster="${f.path}.jpg">
        <track kind="captions" label="English" srclang="en" src="data:text/vtt;charset=utf-8,${encodeURIComponent(vtt)}">
      </video>
      <div class="resource-links"><a href="${f.path}.mp4">Video ↗</a><a href="${f.path}.srt">Captions ↗</a>
        ${link("phase","Read the argument")}${link("library?type=media","Other films and explorers")}</div>
      <h2>Transcript</h2><p class="caption">Select a line to play from that time. The film needs the accompanying MP4 file.</p>
      <div class="transcript">${cues.map((cue,i) => `<button data-cue="${i}"><time>${cue.at}</time><span>${esc(cue.text)}</span></button>`).join("")}</div>`;
    const video = $("video", detail);
    $(".transcript",detail).onclick = event => {
      const btn = event.target.closest("[data-cue]");
      if (!btn) return;
      video.currentTime = cues[btn.dataset.cue].seconds;
      video.play().catch(() => {
        $(".caption",detail).textContent = "Playback unavailable. Check that the video is beside the guide and supported in this browser.";
      });
      video.scrollIntoView({block:"center"});
    };
    video.ontimeupdate = () => {
      const active = cues.findLastIndex(c => c.seconds <= video.currentTime);
      $(".transcript .playing",detail)?.classList.remove("playing");
      $(`[data-cue="${active}"]`,detail)?.classList.add("playing");
    };
  }

  function openDetail(row) {
    const back = lastLibrary ? link(lastLibrary, "← Search results") : "";
    detail.innerHTML = `<div class="crumb">${back}${link(row.book || "overview", label(row.book))}${
      browse(row.book, row.type, kinds[row.type])}</div>`;
    const guide = row.target?.kind ? inquiry : row.route.startsWith("literature") ? relatedWork : derivation;
    ({page:manuscript, note:researchNote, guide, lean:proof, source, check, media})[row.type](row);
    if (activeTerms.length) {
      if (row.type === "page" || row.type === "note" || row.type === "guide") {
        const found = highlight($(".manuscript",detail));
        for (const figure of $$(".figure-text", detail)) {
          const match = activeTerms.every(t => normalize(figure.textContent).includes(t));
          if (match && highlight(figure)) figure.open = true;
        }
        if (!found && $(".tex pre",detail) && !$(".figure-text[open]",detail) && highlight($(".tex pre", detail))) {
          $(".tex",detail).open = true;
        }
      }
      if (row.type === "check" || row.type === "lean" || row.type === "source") {
        $$("pre",detail).forEach(highlight);
      }
      if ($(".transcript",detail)) highlight($(".transcript",detail));
    }
  }

  const mathWords = {
    "π":"pi", "ρ":"rho", "θ":"theta", "ω":"omega", "σ":"sigma", "δ":"delta",
    "ε":"epsilon", "λ":"lambda", "γ":"gamma", "α":"alpha", "β":"beta",
    "√":"sqrt", "∑":"sum", "≤":"le", "≥":"ge", "→":"to", "∈":"in"
  };
  function normalize(text) {
    return text.normalize("NFKD").toLowerCase().replace(/\p{M}/gu, "")
      .replace(/[πρθωσδελγαβ√∑≤≥→∈]/g, s => " " + mathWords[s] + " ")
      .replace(/[^\p{Letter}\p{Number}]+/gu, " ").trim();
  }
  function indexRows() {
    if (indexed) return;
    for (const r of rows) {
      r.heading = normalize(r.title);
      // Padded, normalized text has a space at every word boundary, including both ends.
      r.search = " " + normalize([r.title, r.note, label(r.book), r.text,
                            r.direction?.item, r.direction?.scope,
                            r.target?.signature, r.target?.scope?.checked, r.target?.scope?.outside,
                            r.target?.deps?.replace("-", "no axioms")].join(" ")) + " ";
    }
    indexed = true;
  }
  // Match the same accented Latin names that the search index folds to ASCII.
  const variants = {};
  for (let cp = 0xc0; cp <= 0x17f; cp++) {
    const glyph = String.fromCodePoint(cp);
    const key = normalize(glyph);
    if (/^[a-z]$/.test(key)) variants[key] = (variants[key] || key) + glyph;
  }
  function highlightRE() {
    if (!activeTerms.length) return null;
    const tokens = activeTerms.slice(0,16).sort((a,b) => b.length-a.length);
    // All tokens contain only Unicode letters and numbers after normalization.
    for (const [sym, word] of Object.entries(mathWords)) if (tokens.includes(word)) tokens.push(sym);
    const patterns = tokens.map(t => t.replace(/[a-z]/g, c => variants[c] ? `[${variants[c]}]` : c));
    return new RegExp(patterns.join("|"), "giu");
  }
  function highlight(node) {
    const re = highlightRE();
    if (!node || !re) return false;
    const walker = document.createTreeWalker(node, NodeFilter.SHOW_TEXT);
    const changed = [];
    while (walker.nextNode()) {
      const text = walker.currentNode;
      if (!text.parentElement.closest("math,mark") && text.data.search(re) >= 0) changed.push(text);
    }
    for (const text of changed) {
      const parts = [];
      let i = 0;
      for (const match of text.data.matchAll(re)) {
        const mark = document.createElement("mark");
        mark.textContent = match[0];
        parts.push(text.data.slice(i, match.index), mark);
        i = match.index + match[0].length;
      }
      text.replaceWith(...parts, text.data.slice(i));
    }
    return !!changed.length;
  }
  function excerpt(r) {
    let body = r.text;
    if (r.type === "guide" && r.book && !r.target && !activeTerms.length) body = books[r.book].summary;
    if (r.type === "check" && !activeTerms.length) body = r.target.scope.purpose;
    if (r.direction?.item) body = r.direction.item + " · " + r.direction.scope + " " + body;
    if (r.type === "source" && r.target.scope) body = r.target.scope.checked + "\n" + body;
    if (r.type === "page") {
      body = body.replace(/\\(?:sub|textbf|heading|hd|result|emph|small|begin|end)\b/g, " ")
        .replace(/[$\{\}]/g, " ");
    }
    if (r.type === "media" && r.route.startsWith("demo/")) {
      body = body.replace(/<style>[\s\S]*?<\/style>|<[^>]+>/g, " ");
    }
    body = body.replace(/\s+/g, " ").trim();
    const re = highlightRE();
    const start = Math.max(0, (re ? body.search(re) : 0) - 55);
    const end = start + 185;
    return (start ? "…" : "") + body.slice(start, end) + (end < body.length ? "…" : "");
  }
  function moreResults() {
    const batch = results.slice(shown, shown+30);
    const fragment = document.createDocumentFragment();
    for (const row of batch) {
      const a = document.createElement("a");
      a.href = "#" + row.route;
      a.className = "hit" + (row.type === "lean" ? " lean" : "");
      a.innerHTML = `<div><span>${esc(kinds[row.type])}</span>${esc(label(row.book))} · ${esc(row.note)}</div>
        <strong>${esc(row.title)}</strong><p>${esc(excerpt(row))}</p>`;
      if (activeTerms.length) highlight(a);
      fragment.appendChild(a);
    }
    $("#results").appendChild(fragment);
    shown += batch.length;
    $("#more").hidden = shown >= results.length;
  }
  function search() {
    indexRows();
    const phrase = normalize(query.value);
    const complete = " " + phrase + " ";
    activeTerms = [...new Set(phrase.split(" ").filter(Boolean))];
    const matches = [];
    const counts = Object.fromEntries(Object.keys(kinds).map(k => [k,0]));
    for (const row of rows) {
      if (filter.value === "frontiers" ? !inquiryTitles.has(row.book) :
          filter.value === "new" ? !row.fresh : filter.value && row.book !== filter.value &&
          !(filter.value === "direction" && row.direction)) continue;
      if (activeTerms.some(t => !row.search.includes(t))) continue;
      counts[row.type]++;
      counts.all++;
      if (searchType !== "all" && row.type !== searchType) continue;
      row.score = !phrase ? 0 :
        (row.heading === phrase ? 100 : row.heading.startsWith(phrase) ? 45 :
         row.heading.includes(" " + phrase) ? 35 : row.heading.includes(phrase) ? 15 : 0) +
        // Break ties in favour of a complete name or phrase, e.g. Acín over tracing.
        (row.search.includes(complete) ? 5.5 : row.search.includes(phrase) ? 5 : 0) +
        activeTerms.filter(t => row.heading.includes(t)).length * 3 +
        (row.type === "guide" ? 2 : row.type === "page" ? 1 : 0);
      matches.push(row);
    }
    const layout = sixKey(phrase);
    if (layout && (!filter.value || filter.value === "cost")) {
      const {kind, normal} = data.layouts[layout];
      counts.guide++;
      counts.all++;
      if (searchType === "all" || searchType === "guide") matches.push({
        type:"guide", route:"cost?layout=" + layout.replaceAll(" ", "+"), book:"cost",
        note:"Six stations · three Bell pairs", title:layout + " · " + sixCases[kind][0],
        text:"Inspect this placement, its reduction to " + normal + " and the exact Lean case.",
        score:200
      });
    }
    results = matches.sort((a,b) => b.score-a.score);
    for (const btn of $$("#types button")) {
      btn.setAttribute("aria-pressed", btn.dataset.type === searchType);
      $("span",btn).textContent = counts[btn.dataset.type].toLocaleString("en-US");
    }
    const n = results.length;
    $("#resultCount").textContent = `${n.toLocaleString("en-US")} result${n === 1 ? "" : "s"}` +
      (query.value ? " for “" + query.value + "”" : "");
    $("#results").replaceChildren();
    if (!n) {
      $("#results").innerHTML = '<p class="empty">Try a shorter phrase, a theorem name or a different study. Each word must occur somewhere in one result.</p>';
    }
    shown = 0;
    moreResults();
  }

  function menu(open) {
    document.body.classList.toggle("menu-open", open);
    $("#content").inert = open;
    $(".menu").setAttribute("aria-expanded", open);
    $(".menu").setAttribute("aria-label", open ? "Close chapters" : "Show chapters");
    if (open) ($("#chapters a[aria-current]") || $("#chapters a")).focus();
  }

  function render(typing = false) {
    clearTimeout(pending);
    let [path, options] = (location.hash.slice(1) || "overview").split("?");
    // Browsers escape Unicode in URL fragments. Route keys use the exact Lean names.
    // Leave the query encoded for URLSearchParams, including any literal % or +.
    try { path = decodeURIComponent(path); } catch { path = "overview"; }
    const params = new URLSearchParams(options);
    const row = byRoute.get(path);
    const k = row?.book || "";
    const isLibrary = path === "library";
    let title = row?.title || "Overview";
    let screen;
    menu(false);
    detail.replaceChildren();
    if (isLibrary) {
      if (!typing) {
        query.value = params.get("q") || "";
        searchType = Object.hasOwn(kinds,params.get("type")) ? params.get("type") : "all";
        filter.value = [...keys, ...inquiryTitles.keys(), "new", "frontiers"].includes(params.get("book")) ? params.get("book") : "";
      }
      title = "Search the collection";
      lastLibrary = location.hash.slice(1);
      screen = library;
      search();
    } else if (row && (row.type !== "guide" || row.target)) {
      screen = detail;
      openDetail(row);
    } else {
      query.value = "";
      activeTerms = [];
      lastLibrary = "";
      searchType = "all";
      filter.value = "";
      screen = row ? $("#" + path) : $("#overview");
    }
    for (const child of $("#content").children) {
      if (child.tagName !== "FOOTER") child.hidden = child !== screen;
    }
    for (const a of $$("#chapters a")) {
      a.removeAttribute("aria-current");
      const active = isLibrary ? (searchType === "media" ? "library?type=media" : "library") :
        path.startsWith("review") ? "review" : path.startsWith("literature") ? "literature" : path === "frontiers" ? path : k || screen.id;
      if (a.getAttribute("href") === "#" + active) {
        a.setAttribute("aria-current", "page");
        const rect = a.getBoundingClientRect();
        if (rect.bottom > innerHeight || rect.top < 75) a.scrollIntoView({block:"nearest"});
      }
    }
    document.title = title + " · Quantum clock networks";
    fitMath();
    if (!typing && isLibrary && priorHit?.hash === location.hash) {
      while (shown <= priorHit.index && shown < results.length) moreResults();
      const match = $("#results").children[priorHit.index];
      if (match) {
        match.focus({preventScroll:true});
        match.scrollIntoView({block:"center"});
        return;
      }
    }
    if (!typing) $("#content").focus({preventScroll:true});
    const layout = path === "cost" && sixKey(params.get("layout") || "");
    const cite = row?.type === "page" && params.has("cite") &&
      $$("[data-cite]", detail).find(p => p.dataset.cite === params.get("cite"));
    const section = params.get("section");
    const heading = row?.type === "note" && section && $$("h2,h3",detail).find(h =>
      normalize(h.textContent).replaceAll(" ","-") === section);
    if (heading) {
      heading.scrollIntoView({block:"start"});
    } else if (cite) {
      cite.classList.add("cited");
      cite.scrollIntoView({block:"center"});
    } else if (path === "direction" && params.get("lab") === "delay") {
      setDirection(params);
      $("#delayLab").scrollIntoView({block:"start"});
    } else if (layout) {
      showLayout(layout);
      $("#sixLab").scrollIntoView({block:"start"});
    } else if (path === "time" && showClockLab(params.get("lab"), params.get("test"))) {
      $("#clockLab [data-pane]:not([hidden])").scrollIntoView({block:"start"});
    } else if (path === "internal" && ["force","loop","control"].includes(params.get("lab"))) {
      $(`[data-switch="${params.get("lab")}"]`).scrollIntoView({block:"start"});
    } else scrollTo(0,0);
  }

  function updateSearch() {
    priorHit = undefined;
    const params = new URLSearchParams();
    if (searchType !== "all") params.set("type", searchType);
    if (filter.value) params.set("book", filter.value);
    if (query.value) params.set("q", query.value);
    const hash = "#library" + (params.size ? "?" + params : "");
    if (!location.hash.startsWith("#library")) history.pushState(null, "", hash);
    else history.replaceState(null, "", hash);
    render(true);
  }

  function listeners() {
    for (const [type,name] of Object.entries(kinds)) {
      const btn = document.createElement("button");
      btn.dataset.type = type;
      btn.innerHTML = name + " <span></span>";
      btn.onclick = () => { searchType = type; updateSearch(); };
      $("#types").appendChild(btn);
    }
    filter.onchange = updateSearch;
    query.oninput = () => {
      clearTimeout(pending);
      pending = setTimeout(updateSearch, 100);
    };
    $("#searchForm").onsubmit = e => { e.preventDefault(); updateSearch(); };
    $("#reset").onclick = () => {
      filter.value = "";
      query.value = "";
      searchType = "all";
      updateSearch();
      query.focus();
    };
    $("#more").onclick = () => {
      const i = shown;
      moreResults();
      $("#results").children[i]?.focus({preventScroll:true});
    };
    $("#results").onclick = event => {
      const hit = event.target.closest(".hit");
      if (hit) priorHit = {hash:location.hash, index:[...$("#results").children].indexOf(hit)};
    };
    $(".menu").onclick = () => menu(!document.body.classList.contains("menu-open"));
    $(".veil").onclick = () => { menu(false); $(".menu").focus(); };
    $(".skip").onclick = e => { e.preventDefault(); $("#content").focus(); };
    $("#chapters").onclick = e => {
      if (e.target.closest("a")) menu(false);
    };
    document.addEventListener("keydown", e => {
      const writing = e.target === query || e.target.tagName === "SELECT";
      if ((!writing && e.key === "/") || ((e.metaKey || e.ctrlKey) && e.key === "k")) {
        e.preventDefault();
        menu(false);
        query.focus();
        query.select();
      }
      if (e.key === "Escape") {
        if (document.body.classList.contains("menu-open")) {
          menu(false);
          $(".menu").focus();
        } else if (e.target === query && !query.value) query.blur();
      }
    });
    addEventListener("hashchange", () => render());
    addEventListener("resize", () => {
      if (innerWidth > 950 && document.body.classList.contains("menu-open")) menu(false);
      fitMath();
    });
  }
  prepare();
  const showClockLab = createClockLab(data.clocks);
  const setDirection = directionExperiment();
  experiments();
  listeners();
  render();
})();
