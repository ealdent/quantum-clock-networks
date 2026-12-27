import Formal.ClockHiddenBitWeights

/-!
Two unit phase changes cancel the stored amplitude exactly.
All other components keep phase one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum
theorem phases :
    ∃ a b : ℂ, Complex.normSq a = 1 ∧ Complex.normSq b = 1 ∧
      1 + (a-1)*(fraction r2.value:ℂ) + (b-1)*(fraction r8.value:ℂ) = 0 := by
  let x := fraction r2.value
  let y := fraction r8.value
  let z := 1-x-y
  obtain ⟨_,u,v⟩ := first
  obtain ⟨_,j,k⟩ := second
  change 43/100 < x at u
  change x < 44/100 at v
  change 45/100 < y at j
  change y < 46/100 at k
  have r : 0 < z := by unfold z;linarith only [v,k]
  obtain ⟨a,b,p,q,t⟩ := closing (x:=x) (y:=y) (by linarith only [u])
    (by linarith only [j]) r (by unfold z;linarith) (by unfold z;linarith)
    (by unfold z;linarith)
  refine ⟨a,b,p,q,?_⟩
  unfold z at t
  push_cast at t
  change 1 + (a-1)*(x:ℂ) + (b-1)*(y:ℂ) = 0
  linear_combination t

end ClockNetwork.HiddenBit
