import Formal.ClockLampFilterTable

/-!
Convert the finite integer checks to approximation of a
selector polynomial at the fourteen physical advances.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampFilter
open Readout Resonance Register Offset Apparatus Grouped

open LampDirection Density
variable {a h : ℝ} {e : Edge} {z w : ℂ}

def coefficient (m : Fin 3) (k : Fin 14) := frac (weights m k) Q
def selector (m : Fin 3) (z : ℂ) := ∑ k, coefficient m k * z^k.val
def point (m : Fin 3) (e : Edge) : ℂ := if e = target m then 1 else 0

theorem norm_coefficient (m k) : ‖coefficient m k‖ ≤ 1 := small_val Q_pos (size m k)

theorem node_error (m : Fin 3) (j : e ∈ lines) :
    ‖selector m (frac (node e) Q) - point m e‖ ≤ 1/10^8 := by
  have d := LampFilter.dist (mul_pos Q_pos (pow_pos Q_pos 14)) one_pos
    (by norm_num : (0:ℤ) < 10^8) (residual m e j)
  have k : frac (expected m e) 1 = point m e := by
    unfold expected point
    split <;> simp [frac,value]
  rw [k,evaluate _ _ Q_pos,← Fin.sum_univ_eq_sum_range] at d
  simp only [entry,Fin.isLt,dif_pos] at d
  norm_num at d ⊢
  exact d

theorem powers (j : ‖z‖ ≤ 1) (q : ‖w‖ ≤ 1) (n : ℕ) :
    ‖z^n-w^n‖ ≤ n*‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      show z^n*z-w^n*w=(z^n-w^n)*z + w^n*(z-w) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left j (norm_nonneg _)).trans (by simpa using ih))
      ((mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) q)
        (norm_nonneg _)).trans_eq (one_mul _))

end ClockNetwork.LampFilter
