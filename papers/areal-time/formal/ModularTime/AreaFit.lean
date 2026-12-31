import ModularTime.AreaAggregate

/-! A single simultaneous estimate for every member of the compact class.
A bound on each score in mean square suffices, including when the two scores
are computed from the same random schedule and the same dilation bits. -/
noncomputable section
namespace ModularTime.Gowdy.Dilation
open Real Set Filter Finset
open scoped Topology
set_option maxHeartbeats 900000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  {S : Set X} {f : X → Y} {C : ℝ}

theorem fit (hs : IsCompact S) (hne : S.Nonempty) (hf : ContinuousOn f S)
    (hp : 0 < C) (hinv : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ C*‖f x-f y‖) :
    ∃ g : Y → X, (∀ y, g y ∈ S) ∧
      ∀ x ∈ S, ∀ y, ‖g y-x‖ ≤ 2*C*‖y-f x‖ := by
  choose g hg hmin using fun y => hs.exists_isMinOn hne ((continuousOn_const
    (c:=y)).sub hf).norm
  refine ⟨g,hg,fun x hx y => ?_⟩
  have hl := dist_triangle (f (g y)) y (f x)
  simp only [dist_eq_norm] at hl
  rw [norm_sub_rev (f (g y)) y] at hl
  have h := hinv _ (hg y) _ hx
  have hm : ‖y-f (g y)‖ ≤ ‖y-f x‖ := hmin y hx
  linarith only [h,mul_le_mul_of_nonneg_left hm hp.le,mul_le_mul_of_nonneg_left hl hp.le]

variable {Ω : Type*} [Fintype Ω] {V : Chart → Chart} {K : Set Chart}

theorem component_error (x : Chart) : ‖x‖^2 ≤ x.1^2 + x.2^2 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |x.1| |x.2| with h|h
  · rw [max_eq_right h,sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left h,sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem fit_risk (hs : IsCompact K) (hne : K.Nonempty) (hf : ContinuousOn V K)
    (hp : 0 < C) (hinv : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ C*‖V x-V y‖) :
    ∃ g : Chart → Chart, (∀ y, g y ∈ K) ∧
    ∀ x ∈ K, ∀ (Z : Ω → Chart) (P : Ω → ℝ) (D : ℝ), (∀ i, 0 ≤ P i) →
      (∑ i, P i*((Z i).1-(V x).1)^2) ≤ D →
      (∑ i, P i*((Z i).2-(V x).2)^2) ≤ D →
      (∑ i, P i*((g (Z i)).1-x.1)^2) ≤ 8*C^2*D := by
  obtain ⟨g,hg,he⟩ := fit hs hne hf hp hinv
  refine ⟨g,hg,fun x hx Z P D hP ha hb => ?_⟩
  calc
    _ ≤ (2*C)^2 * ((∑ i, P i*((Z i).1-(V x).1)^2) + ∑ i, P i*((Z i).2-(V x).2)^2) := by
      rw [← sum_add_distrib,mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_add,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hP i)
      have h0 : |(g (Z i)).1 - x.1| ≤ ‖g (Z i)-x‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]
        exact le_max_left _ _
      have h := pow_le_pow_left₀ (abs_nonneg _) (h0.trans (he _ hx _)) 2
      rw [sq_abs,mul_pow] at h
      exact h.trans (mul_le_mul_of_nonneg_left (component_error (Z i-V x)) (sq_nonneg _))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (add_le_add ha hb) (sq_nonneg (2*C))]

end ModularTime.Gowdy.Dilation
