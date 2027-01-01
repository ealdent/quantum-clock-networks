import TorusAntiWickMoments

/-! # Uniform Gaussian tails along finite-dimensional coherent rays -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Ray
open Filter MeasureTheory
open scoped Topology

private theorem wide_plane (c : ℂ) :
    (∫ y : ℂ, Real.exp (-‖c - y‖ ^ 2 / 2)) = 2 * Real.pi := by
  rw [integral_sub_left_eq_self (fun x : ℂ => Real.exp (-‖x‖ ^ 2 / 2)) volume c]
  have h : (∫ x : ℂ, Real.exp (-‖x‖ ^ 2)) = Real.pi := by simpa using plane_moment 0
  have hs := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : ℂ => Real.exp (-‖x‖ ^ 2)) (Real.sqrt_nonneg 2)
  rw [h, Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin,
    Real.sq_sqrt (by norm_num), smul_eq_mul] at hs
  rw [← hs]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
  congr 1
  ring

private theorem wide_mass {ι : Type} [Fintype ι] (c : ι → ℂ) :
    (∫ y : ι → ℂ, Real.exp (-(∑ i, ‖c i - y i‖ ^ 2) / 2) ∂area ι) =
      2 ^ Fintype.card ι := by
  let f (i : ι) (x : ℂ) := Real.exp (-‖c i - x‖ ^ 2 / 2)
  have hp (y : ι → ℂ) :
      Real.exp (-(∑ i, ‖c i - y i‖ ^ 2) / 2) = ∏ i, f i (y i) := by
    simp only [f, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  simp_rw [hp]
  rw [area_integral, integral_fintype_prod_volume_eq_prod f]
  simp [f, wide_plane, smul_eq_mul, mul_pow]
  rw [mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ Real.pi_ne_zero), mul_one]

/-- Outside the ball, half the exponent gives a uniform penalty and half
remains available for integration. The product norm is the supremum norm. -/
private theorem tail_bound {ι : Type} [Fintype ι] (c : ι → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ y : ι → ℂ, (if r ≤ ‖c - y‖ then (1 : ℝ) else 0) *
      Real.exp (-(∑ i, ‖c i - y i‖ ^ 2)) ∂area ι) ≤
      Real.exp (-r ^ 2 / 2) * 2 ^ Fintype.card ι := by
  have hi : Integrable (fun y : ι → ℂ =>
      Real.exp (-(∑ i, ‖c i - y i‖ ^ 2) / 2)) (area ι) := by
    by_contra hn
    exact (show (0 : ℝ) < 2 ^ Fintype.card ι by positivity).ne
      ((integral_undef hn).symm.trans (wide_mass c))
  rw [← wide_mass c, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) (hi.const_mul _)
    (ae_of_all _ fun y => ?_)
  · exact mul_nonneg (by split <;> norm_num) (Real.exp_pos _).le
  · dsimp only
    split
    · rename_i hy
      have hsq : r ^ 2 ≤ ∑ i, ‖c i - y i‖ ^ 2 := by
        apply (Real.le_sqrt hr (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp
        refine hy.trans ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_)
        exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖c j - y j‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      rw [one_mul, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hsq]
    · rw [zero_mul]
      positivity

private theorem decay (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n : ℕ => (4 * ((n : ℝ) + 1)) ^ d * (Real.exp (-b * n) * 2 ^ d))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d b hb).comp hs).const_mul
    (4 ^ d * Real.exp b * 2 ^ d)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Real.rpow_natCast]
  rw [show -b * (n : ℝ) = b + -b * ((n : ℝ) + 1) by ring, Real.exp_add, mul_pow]
  ring

theorem tail_limit {ι : Type} [Fintype ι] (z : ι → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (4*((n:ℝ)+1))^(Fintype.card ι) *
      (∫ y : ι → ℂ, (if δ*Real.sqrt (n:ℝ) ≤ ‖Real.sqrt (n:ℝ) • z - y‖ then (1:ℝ) else 0) *
        Real.exp (-(∑ i, ‖(Real.sqrt (n:ℝ) • z) i - y i‖^2)) ∂area ι)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (decay (Fintype.card ι) (show 0 < δ ^ 2 / 2 by positivity)) ?_ ?_
  · intro n
    refine mul_nonneg (by positivity) (integral_nonneg fun y => ?_)
    exact mul_nonneg (by split <;> norm_num) (Real.exp_pos _).le
  · intro n
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h := tail_bound (Real.sqrt (n : ℝ) • z)
      (show 0 ≤ δ * Real.sqrt (n : ℝ) by positivity)
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n),
      show -(δ ^ 2 * (n : ℝ)) / 2 = -(δ ^ 2 / 2) * (n : ℝ) by ring] at h

#print axioms tail_limit

end ADM.Quantum.AntiWick.Infinite.Ray
