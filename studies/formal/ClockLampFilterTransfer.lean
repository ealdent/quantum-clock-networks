import Formal.ClockLampFilterPolynomial

/-!
A conservative one-in-a-million error per response of
the tabulated filter. The finite sum has fourteen terms.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampDirection Density
variable {a h : ℝ} {e : Edge} {z w : ℂ}

theorem move (m : Fin 3) (j : ‖z‖ ≤ 1) (q : ‖w‖ ≤ 1) (l : ‖z-w‖ ≤ 1/10^9) :
    ‖selector m z-selector m w‖ ≤ 14*(14/10^9) := by
  rw [selector,selector,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  suffices b : ∀ k, ‖coefficient m k * z^k.val - coefficient m k * w^k.val‖ ≤ 14/10^9 by
    simpa using sum_le_sum (s:=univ) (fun k _ => b k)
  intro k
  rw [← mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_right (norm_coefficient m k) (norm_nonneg _)).trans
  rw [one_mul]
  apply (powers j q k.val).trans
  have v : (k.val:ℝ) ≤ 14 := by exact_mod_cast k.isLt.le
  exact (mul_le_mul v l (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem transfer (m : Fin 3) (p : a*h = 864/125) (j : e ∈ lines) :
    ‖selector m (rotation (frequency a e) h) - point m e‖ ≤ 1/10^6 := by
  have b := move m (mod_one _ _).le (small_val Q_pos (table e j).1) (accurate j p)
  exact (WindowCert.across b (node_error m j)).trans (by norm_num)

end ClockNetwork.LampFilter
