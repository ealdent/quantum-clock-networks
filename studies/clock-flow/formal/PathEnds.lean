import ClockFlow.SharpDistance

/-! Probabilities at both ends of the extremal law. Every allowed
left probability occurs and fixes the right one uniquely. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Real
variable {m : ℕ} {t s a : ℝ}

theorem sq_coord (f : Fin (m+1) → ℝ) : ‖coord 1 f‖ ^ 2 = 1 + ∑ i, f i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_option]
  simp [coord,Real.norm_eq_abs]

theorem start_size (hm : 0 < m) (ht : 1 < t) (s : ℝ) :
    ‖start m t s‖ ^ 2 = 1 + s^2 * wave m t := by
  rw [start,sq_coord,← mass_sum hm t,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_pow,amp,sq_sqrt (grid_mass hm ht j).le]

theorem stop_size (hm : 0 < m) (ht : 1 < t) (s : ℝ) :
    ‖stop m t s‖ ^ 2 = 1 + (s⁻¹)^2 * wave m t := by
  rw [stop,sq_coord,← mass_sum hm t,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_pow,mul_pow,sq_peak hm,mul_one,neg_sq,amp,sq_sqrt (grid_mass hm ht j).le]

theorem wave_pos (hm : 0 < m) (ht : 1 < t) : 0 < wave m t := by
  rw [← mass_sum hm t]
  exact sum_pos (fun j _ => grid_mass hm ht j) univ_nonempty

theorem attain (hm : 0 < m) (ht : 1 < t) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    ∃ s : ℝ, 0 < s ∧ Far (m+1) (lineOp m t) (start m t s) (stop m t s) ∧
      (‖start m t s‖ ^ 2)⁻¹ = a ∧
      (‖stop m t s‖ ^ 2)⁻¹ = (1-a)/(1-a+a*wave m t ^ 2) := by
  let s := √((1-a)/(a*wave m t))
  have w := wave_pos hm ht
  have p : 0 < a := ha.1
  have q : 0 < 1-a := sub_pos.mpr ha.2
  have z : 0 < (1-a)/(a*wave m t) := by positivity
  have pos : 0 < s := sqrt_pos.mpr z
  have sqr : s^2 = (1-a)/(a*wave m t) := sq_sqrt z.le
  refine ⟨s,pos,sharp hm ht pos.ne',?_,?_⟩
  · rw [start_size hm ht,sqr,inv_eq_iff_eq_inv]
    field_simp
    ring
  rw [stop_size hm ht,inv_pow,sqr,inv_eq_iff_eq_inv,inv_div]
  field_simp

end ClockFlow.Distance
