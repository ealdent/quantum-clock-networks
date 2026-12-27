import Formal.ClockLampFilterAccuracy

/-!
The three filter rows in trillionths, in column order
from clock_direction.tsv. Each polynomial is checked at
all fourteen nodes by integer multiplication.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampDirection

def target : Fin 3 → Edge := ![(0,1),(1,3),(3,0)]

def weights : Fin 3 → Fin 14 → Gaussian :=
  ![![(22607882693,73392215729),
      (3240458944,113570209835),
      (-48428865183,84378670628),
      (-72944977916,74219145862),
      (-84107442975,79049172645),
      (-89788064345,100119275890),
      (-111177449974,91756835880),
      (-137114393988,44490282924),
      (-132678818085,21956710484),
      (-111855083355,28482871824),
      (-101785139653,21661873454),
      (-97185879483,-4474356818),
      (-94054707856,-63736999193),
      (-49761861818,-58491801117)],
    ![(62842619982,-32926946853),
      (-27846874768,-55006868701),
      (-52197485724,60947982366),
      (92352331801,8087589799),
      (-4700970488,-102054526798),
      (-34355778306,27349924862),
      (70952448959,501917783),
      (-31155487418,-63748235571),
      (-9789998216,42807637495),
      (94038972942,-39923641259),
      (-47254456410,-79758251280),
      (-32358920142,73431153863),
      (61640161522,1301739707),
      (2490817050,-70902570797)],
    ![(38861609194,38555856684),
      (-22938881388,53875696110),
      (-62228553851,-39953288087),
      (55021696887,-49071603020),
      (63648808467,80992935441),
      (-55425050251,86131146718),
      (-60755010511,-46156806670),
      (54817287757,-53072469955),
      (65300678166,78907110335),
      (-53536233520,88005102756),
      (-60480858285,-42160113051),
      (57020084913,-47088937765),
      (29199864170,50755796153),
      (-33986523744,42914973582)]]

def entry (m : Fin 3) (k : ℕ) := if h : k < 14 then weights m ⟨k,h⟩ else (0,0)

def expected (m : Fin 3) (e : Edge) : Gaussian := if e = target m then (1,0) else (0,0)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem residual : ∀ m : Fin 3, ∀ e ∈ lines,
    Within (poly (entry m) (node e) Q 14) (Q*Q^14) (expected m e) 1 (10^8) := by
  decide

theorem size : ∀ m k, sq (weights m k) ≤ Q*Q := by decide

theorem inside : ∀ m, target m ∈ lines := by decide

end ClockNetwork.LampFilter
