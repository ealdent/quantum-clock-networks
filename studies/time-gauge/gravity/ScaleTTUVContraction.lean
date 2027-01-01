import ScaleTTTriple

/-! # Extracting a supported three-particle entry from a coherent contraction -/
noncomputable section
namespace ADM.Quantum.ScaleTT.Triple
open Bargmann
open scoped ComplexConjugate
set_option maxHeartbeats 850000

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The occupation-factorial normalization grows by the new multiplicity. -/
theorem weight_cons_sq (i : ι) (μ : Multiset ι) :
    weight (i ::ₘ μ) ^ 2 = ((μ.count i : ℝ) + 1) * weight μ ^ 2 := by
  have hp (ν : Multiset ι) : 0 ≤ ∏ j : ι, ((ν.count j).factorial : ℝ) := by positivity
  rw [weight,weight,Real.sq_sqrt (hp _),Real.sq_sqrt (hp _)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => ((μ.count j).factorial : ℝ)) (Finset.mem_univ i),
    Multiset.count_cons_self,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by
    rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hj).1]

theorem weight_le_factorial (μ : Multiset ι) :
    weight μ ^ 2 ≤ (μ.card.factorial : ℝ) := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons i μ ih =>
    rw [weight_cons_sq,Multiset.card_cons,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul (add_le_add_right (Nat.cast_le.mpr (Multiset.count_le_card i μ)) _) ih
      (sq_nonneg _) (by positivity)

theorem weight_three (i j k : ι) :
    weight (↑[i,j,k] : Multiset ι) ≤ Real.sqrt 6 := by
  apply Real.le_sqrt (weight_pos _).le (by norm_num) |>.mpr
  simpa [Nat.factorial] using weight_le_factorial (↑[i,j,k] : Multiset ι)

variable (z : ι → ℂ) (M : Multiset ι → ℂ)

/-- Each summand is majorized using only entries on the displacement support. -/
theorem contraction_le {B : ℝ}
    (hm : ∀ i j k, z i ≠ 0 → z j ≠ 0 → z k ≠ 0 → ‖M ↑[i,j,k]‖ ≤ B) :
    ‖contraction z M‖ ≤ (∑ i, ‖z i‖)^3 * Real.sqrt 6 * B := by
  calc
    ‖contraction z M‖ ≤ ∑ i, ∑ j, ∑ k, ‖z i‖ * ‖z j‖ * ‖z k‖ * Real.sqrt 6 * B := by
      apply norm_sum_le_of_le
      intro i _
      apply norm_sum_le_of_le
      intro j _
      apply norm_sum_le_of_le
      intro k _
      by_cases hi : z i = 0
      · simp [hi]
      by_cases hj : z j = 0
      · simp [hj]
      by_cases hk : z k = 0
      · simp [hk]
      simp only [norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (weight_pos _)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (weight_three i j k) (by positivity))
        (hm i j k hi hj hk) (norm_nonneg _) (by positivity)
    _ = _ := by
      simp only [← Finset.sum_mul,← Finset.mul_sum]
      ring

theorem supported_max (hne : contraction z M ≠ 0) :
    ∃ i j k, z i ≠ 0 ∧ z j ≠ 0 ∧ z k ≠ 0 ∧
      ‖contraction z M‖ ≤ (∑ i, ‖z i‖)^3 * Real.sqrt 6 * ‖M ↑[i,j,k]‖ := by
  classical
  obtain ⟨l,hl⟩ : ∃ i, z i ≠ 0 := by
    by_contra! hall
    exact hne (by simp [contraction,hall])
  let A := Finset.univ.filter fun t : ι × ι × ι => z t.1 ≠ 0 ∧ z t.2.1 ≠ 0 ∧ z t.2.2 ≠ 0
  have ha : A.Nonempty := ⟨(l,l,l),by simp [A,hl]⟩
  obtain ⟨⟨i,j,k⟩,hijk,hm⟩ := Finset.exists_max_image A
    (fun t => ‖M ↑[t.1,t.2.1,t.2.2]‖) ha
  obtain ⟨hi,hj,hk⟩ := (Finset.mem_filter.mp hijk).2
  exact ⟨i,j,k,hi,hj,hk,contraction_le z M
    (fun a b c ha hb hc => hm (a,b,c) (by simp [A,ha,hb,hc]))⟩

#print axioms weight_three
#print axioms contraction_le
#print axioms supported_max
end ADM.Quantum.ScaleTT.Triple
