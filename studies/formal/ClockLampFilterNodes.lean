import Formal.ClockLampFilterTaylor

/-!
Fourteen candidate complex advance factors, rounded
inside the unit circle. The other positions are unused.
Integer evaluation checks all the displayed candidates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampDirection

def nodes : Fin 5 → Fin 5 → Gaussian :=
  ![![(0,0),
      (918664225717,-395039289666),
      (-992418771484,-122902327073),
      (-111403808853,993775221751),
      (796633227794,604462985109)],
    ![(918664225717,395039289666),
      (0,0),
      (-863148374310,-504950377679),
      (-494922951493,868936863114),
      (493051819126,869999944626)],
    ![(-992418771484,122902327073),
      (-863148374310,504950377679),
      (0,0),
      (0,0),
      (0,0)],
    ![(-111403808853,-993775221751),
      (-494922951493,-868936863114),
      (0,0),
      (0,0),
      (0,0)],
    ![(796633227794,-604462985109),
      (493051819126,-869999944626),
      (0,0),
      (0,0),
      (0,0)]]

def node (e : Edge) := nodes e.1 e.2

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem table : ∀ e ∈ lines, sq (node e) ≤ Q*Q ∧
    Within (poly (term 32) (0,residue e) mesh 32) ((Nat.factorial 32:ℤ)*mesh^32)
      (node e) Q (10^10) := by
  decide

end ClockNetwork.LampFilter
