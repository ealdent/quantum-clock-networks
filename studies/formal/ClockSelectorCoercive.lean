import Formal.ClockSelectorMode

/-!
There are two ways to lose fidelity. The path amplitudes
can oscillate, or mass can leave the path entirely. Bound both
terms separately to retain their different energy scales.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {X : Type} [Fintype X] {m : ℕ}

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) {a : ℝ}
variable (C : Family Bool X) (u : ArraySpace m X → ℂ)
open scoped ComplexConjugate

theorem mean_iff :
    dot (ideal C m) u = 0 ↔ ∑ k, profile C u k = 0 := by
  have p : amp (m+1) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [ideal,path,left_sum]
  simp only [amp_real,← mul_sum,mul_eq_zero,p,false_or,profile,Family.coefficients]

theorem full_poincare (hm : 0 < m) (w : dot (ideal C m) u = 0) :
    rate m * weight (profile C u) ≤ strain (profile C u) :=
  path_bound hm _ ((mean_iff C u).mp w)

def margin (m : ℕ) (δ a : ℝ) := min (a-δ) (a*rate m)

theorem margin_pos (hm : 0 < m) (d : 0 ≤ δ) (h : δ < a) : 0 < margin m δ a :=
  lt_min (sub_pos.mpr h) (mul_pos (lt_of_le_of_lt d h) (rate_pos hm))

theorem off_path (hm : 0 < m) (d : 0 ≤ δ) (h : δ ≤ a) (p : dot (ideal C m) u = 0) :
    margin m δ a * weight u ≤
      a * loss C u - δ * ∑ i, (leakage C i).cost u := by
  have e := full_poincare C u hm p
  have k := ground_bound C u
  have r := away C u
  have n := rest_nonneg C u
  have l : (∑ i, (leakage C i).cost u) ≤ restCost C u :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Test.nonneg ..)
  have positive : 0 ≤ margin m δ a :=
    le_min (sub_nonneg.mpr h) (mul_nonneg (d.trans h) (rate_pos hm).le)
  calc
    _ ≤ margin m δ a * (weight (profile C u) + restCost C u) :=
      mul_le_mul_of_nonneg_left r positive
    _ ≤ (a*rate m) * weight (profile C u) + (a-δ) * restCost C u := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (weight_nn _))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) n)
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left e (d.trans h),
      mul_le_mul_of_nonneg_left k (d.trans h),mul_le_mul_of_nonneg_left l d]

theorem lower_gap (s : SymmetricOp G) (k : Lower G 1) (hm : 0 < m) (d : 0 ≤ δ)
    (h : δ ≤ a) (v : Sides m X → ℂ) (p : dot (prepared P (m+1)) v = 0) :
    margin m δ a * weight v ≤ energy P a v - total (m+1) δ * weight v := by
  rw [← wire_dot,← same_clock] at p
  have e := off_path _ _ hm d h p
  rw [wire_mass,← charge_eq] at e
  linarith only [full_bound P a s k v,e]

end ClockNetwork.Selection
