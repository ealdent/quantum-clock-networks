import SplitMomentFourCount

/-! # The total of normalized cell moments on a finite grid -/
noncomputable section
namespace ADM.Split.Moment.Four
open SplitLimit Cost Finset
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {n : ℕ}

/-- A uniform cell estimate, with two inverse powers of the site count
gained as soon as one of the four sites is isolated. -/
def Controlled (F : Site n → Site n → Site n → Site n → ℂ) (C : ℝ) : Prop :=
  ∀ x y z w, ‖F x y z w‖ ≤ C ∧ (Isolated x y z w → ‖F x y z w‖ ≤ C / (count n)^2)

variable {F : Site n → Site n → Site n → Site n → ℂ} {C M : ℝ}

theorem Controlled.weight (h : Controlled F C) {a : Site n → ℂ}
    (ha : ∀ s, ‖a s‖ ≤ M) :
    Controlled (fun x y z w => a x * (a y * (a z * (a w * F x y z w)))) (M^4 * C) := by
  intro x y z w
  have hm := (norm_nonneg _).trans (ha x)
  have ht (L : ℝ) (hf : ‖F x y z w‖ ≤ L) :
      ‖a x * (a y * (a z * (a w * F x y z w)))‖ ≤ M^4 * L := by
    simp only [norm_mul]
    rw [show M^4 * L = M * (M * (M * (M * L))) by ring]
    exact mul_le_mul (ha x) (mul_le_mul (ha y) (mul_le_mul (ha z)
      (mul_le_mul (ha w) hf (norm_nonneg _) hm) (by positivity) hm) (by positivity) hm)
      (by positivity) hm
  refine ⟨ht C (h x y z w).1,fun hi => ?_⟩
  rw [mul_div_assoc]
  exact ht _ ((h x y z w).2 hi)

theorem Controlled.envelope (h : Controlled F C) (hC : 0 ≤ C) (x y z w : Site n) :
    ‖F x y z w‖ ≤ C * pairings x y z w + C / (count n)^2 := by
  by_cases hi : Isolated x y z w
  · exact ((h x y z w).2 hi).trans (le_add_of_nonneg_left (mul_nonneg hC (pairings_nonneg _ _ _ _)))
  exact (h x y z w).1.trans ((le_mul_of_one_le_right hC (covers hi)).trans
    (le_add_of_nonneg_right (by positivity)))

theorem Controlled.bound (h : Controlled F C) (hC : 0 ≤ C) :
    ‖∑ x, ∑ y, ∑ z, ∑ w, F x y z w‖ ≤
      (3 * 9^3 * 25^3 + 1) * C * (count n)^2 := by
  calc
    _ ≤ ∑ x, ∑ y, ∑ z, ∑ w, (C * pairings (n:=n) x y z w + C / (count n)^2) := by
      exact norm_sum_le_of_le _ fun x _ => norm_sum_le_of_le _ fun y _ =>
        norm_sum_le_of_le _ fun z _ => norm_sum_le_of_le _ fun w _ => h.envelope hC x y z w
    _ = C * (∑ x : Site n, ∑ y, ∑ z, ∑ w, pairings x y z w) + C * (count n)^2 := by
      simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,card_site]
      have hn := count_pos n
      field_simp
    _ ≤ C * ((3 * 9^3 * 25^3) * (count n)^2) + C * (count n)^2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left (count_bound n) hC) _
    _ = _ := by ring

#print axioms Controlled.weight
#print axioms Controlled.envelope
#print axioms Controlled.bound
end ADM.Split.Moment.Four
