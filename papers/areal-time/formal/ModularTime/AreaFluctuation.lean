import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Correlated simultaneous observations. Work in the underlying real Hilbert
space, including possible purification and pointer registers. No independence
assumption between the measured blocks.
-/
noncomputable section
namespace ModularTime.Gowdy.Pair
open Real Finset
open scoped InnerProductSpace

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- B is the centered, dilated binary outcome and Q the projection off the
reference vector in a block. Only the properties used in the proof are listed. -/
structure Blocks (ι H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  B : ι → H →ₗ[ℝ] H
  Q : ι → H →ₗ[ℝ] H
  small : ∀ i v, ‖B i v‖ ≤ ‖v‖
  good : ∀ i v, ‖v - Q i v‖ ≤ ‖v‖
  symm : ∀ i u v, ⟪Q i u,v⟫_ℝ = ⟪u,Q i v⟫_ℝ
  centered : ∀ i v, Q i (B i (v - Q i v)) = B i (v - Q i v)
  sep : ∀ i j, i ≠ j → ∀ v, Q i (B j v) = B j (Q i v)
  commute : ∀ i j, ∀ v, Q i (Q j v) = Q j (Q i v)

namespace Blocks
variable (A : Blocks ι H)

def created (i : ι) (v : H) := A.B i (v - A.Q i v)

theorem created_bound (i : ι) (v : H) : ‖A.created i v‖ ≤ ‖v‖ :=
  (A.small _ _).trans (A.good i v)

theorem disjoint {i j : ι} (hij : i ≠ j) (v : H) :
    A.Q i (A.created j v) = A.created j (A.Q i v) := by
  rw [created, A.sep i j hij, map_sub, A.commute, created]

/-- Cross terms cost the product of the two local defect norms. -/
theorem cross {i j : ι} (hij : i ≠ j) (v : H) :
    ⟪A.created i v,A.created j v⟫_ℝ ≤ ‖A.Q i v‖ * ‖A.Q j v‖ := by
  have hi : A.Q i (A.created i v) = A.created i v := A.centered _ _
  have hj : A.Q j (A.created j v) = A.created j v := A.centered _ _
  calc
    _ = ⟪A.Q j (A.created i v), A.Q i (A.created j v)⟫_ℝ := by
      rw [A.symm j, A.commute, hj, ← A.symm i, hi]
    _ ≤ _ := by
      rw [A.disjoint hij.symm, A.disjoint hij, mul_comm]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul (A.created_bound i _) (A.created_bound j _) (norm_nonneg _) (norm_nonneg _))

theorem created_sum_le (s : Finset ι) (w : ι → ℝ) (v : H)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ‖v‖ ≤ 1) :
    ‖∑ i ∈ s, w i • A.created i v‖ ^ 2 ≤
    (∑ i ∈ s, w i ^ 2) + (∑ i ∈ s, w i * ‖A.Q i v‖)^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if i = j then (w i)^2 else 0) +
          (w i * ‖A.Q i v‖) * (w j * ‖A.Q j v‖)) := by
      apply sum_le_sum
      intro i hi
      rw [inner_sum]
      apply sum_le_sum
      intro j hj
      rw [real_inner_smul_left,real_inner_smul_right]
      have hi0 := hw i hi
      by_cases he : i = j
      · subst j
        rw [if_pos rfl, real_inner_self_eq_norm_sq]
        have hc : ‖A.created i v‖ ^ 2 ≤ 1 := by
          nlinarith only [(A.created_bound i v).trans hv, norm_nonneg (A.created i v)]
        calc
          _ ≤ w i * (w i * 1) := by gcongr
          _ ≤ _ := by nlinarith only [sq_nonneg (w i * ‖A.Q i v‖)]
      · rw [if_neg he, zero_add]
        have hj0 := hw j hj
        calc
          _ ≤ w i * (w j * (‖A.Q i v‖ * ‖A.Q j v‖)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.cross he v) hj0) hi0
          _ = _ := by ring
    _ = _ := by
      simp_rw [sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro i hi
        simp [hi]
      · rw [sq, sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]

/-- A second-moment inequality about the product-reference prediction. It
continues to hold if different blocks are entangled, including across trials. -/
theorem fluctuation_le (s : Finset ι) (w : ι → ℝ) (v : H)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ‖v‖ ≤ 1) :
    ‖∑ i ∈ s, w i • A.B i v‖ ^ 2 ≤
    2*(∑ i ∈ s, w i ^ 2) + 4*(∑ i ∈ s, w i * ‖A.Q i v‖)^2 := by
  have split : (∑ i ∈ s, w i • A.B i v) =
      (∑ i ∈ s, w i • A.created i v) + ∑ i ∈ s, w i • A.B i (A.Q i v) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [created,← smul_add,← map_add,sub_add_cancel]
  have hb : ‖∑ i ∈ s, w i • A.B i (A.Q i v)‖ ≤ ∑ i ∈ s, w i * ‖A.Q i v‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum ?_)
    intro i hi
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
    exact mul_le_mul_of_nonneg_left (A.small _ _) (hw i hi)
  rw [split]
  have aux (a b : H) : ‖a+b‖^2 ≤ 2*‖a‖^2 + 2*‖b‖^2 := by
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      (by nlinarith only [sq_nonneg (‖a‖ - ‖b‖)])
  refine (aux _ _).trans ?_
  linarith only [A.created_sum_le s w v hw hv, pow_le_pow_left₀ (norm_nonneg _) hb 2]

theorem created_sum (s : Finset ι) (w : ι → ℝ) (v : H)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ‖v‖ = 1) :
    ‖∑ i ∈ s, w i • A.created i v‖ ^ 2 ≤
    (∑ i ∈ s, w i ^ 2) + (∑ i ∈ s, w i * ‖A.Q i v‖)^2 :=
  A.created_sum_le s w v hw hv.le

theorem fluctuation (s : Finset ι) (w : ι → ℝ) (v : H)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ‖v‖ = 1) :
    ‖∑ i ∈ s, w i • A.B i v‖ ^ 2 ≤
    2*(∑ i ∈ s, w i ^ 2) + 4*(∑ i ∈ s, w i * ‖A.Q i v‖)^2 :=
  A.fluctuation_le s w v hw hv.le

end Blocks
end ModularTime.Gowdy.Pair
