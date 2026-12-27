import Formal.ClockLampFilterDiagonal

/-!
Exact rational verification of the three diagonal
certificates, followed by a deterministic uniform
error bound for each row of the tabulated filter.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4000 in
theorem certificates (m : Fin 3) :
    Certificate (price m) (fun k => (coefficient m k).re) (fun k => (coefficient m k).im) := by
  refine ⟨positive m,?_,?_⟩ <;>
    fin_cases m <;>
    norm_num [dot,re,im,price,weights,diag,Fin.sum_univ_succ]

theorem noise (m : Fin 3) (x y : Fin 14 → ℝ) (w : ∀ k, |x k-y k| ≤ 45/1000) :
    ‖read m x-read m y‖ ≤ gain m * (45/1000) := by
  have b : read m x-read m y = read m (fun k => x k-y k) := by
    simp only [read,Complex.ofReal_sub,mul_sub,sum_sub_distrib]
  rw [b]
  exact read_bound (certificates m) (sum_price m) _ w
    (by fin_cases m <;> norm_num [gain])

end ClockNetwork.LampFilter
