import SplitShiftNoiseParticle

/-! # A lower bound from every first derivative of a real Wick polynomial -/
noncomputable section
namespace ADM.Split.ShiftNoise
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Semi (displaced)
variable {n : ℕ}


theorem particle_orthonormal (n : ℕ) :
    Orthonormal ℂ (fun w : Cell n × Slot =>
      (Real.sqrt (count n / 2) : ℂ)⁻¹ • Finite.embed (particle w)) := by
  have hp := half_pos (count_pos n)
  have hs := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  rw [orthonormal_iff_ite]
  intro w v
  rw [inner_smul_left, inner_smul_right, Finite.realizes.inner, particle_gram,
    map_inv₀, Complex.conj_ofReal]
  split
  · nth_rw 3 [← Real.sq_sqrt hp.le]
    rw [Complex.ofReal_pow, pow_two,
      inv_mul_cancel_left₀ hs, inv_mul_cancel₀ hs]
  · rw [mul_zero, mul_zero]

theorem particle_bessel (n : ℕ) (v : Finite.Space) :
    ∑ w : Cell n × Slot, ‖⟪Finite.embed (particle w), v⟫_ℂ‖^2 ≤
      count n / 2 * ‖v‖^2 := by
  have h := (particle_orthonormal n).sum_inner_products_le (s := univ) v
  simp only [inner_smul_left, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (half_pos (count_pos n)).le] at h
  rw [← Finset.mul_sum] at h
  exact (inv_mul_le_iff₀ (half_pos (count_pos n))).mp h

/-- Squared length of the canonical gradient at a site, scaled by the site count. -/
def gradientSq (F : Raw n → ℝ) (z : Raw n) (x : Cell n) : ℝ :=
  ∑ a : Slot, ((count n * coord F (x,a,false) z)^2 + (count n * coord F (x,a,true) z)^2)

theorem particle_square (z : Raw n) (d : ℝ) (P : Chart n Slot) (c : ℂ) (w : Cell n × Slot) :
    ‖⟪Finite.embed (particle w),
        Finite.embed (P.wick (displaced (Fock n) z d) 1 - c • (1 : Repeat.State))⟫_ℂ‖^2 =
      (d / 2)^2 * ((count n * coord P.eval (w.1,w.2,false) z)^2 +
        (count n * coord P.eval (w.1,w.2,true) z)^2) := by
  rw [map_sub, map_smul, inner_sub_right, inner_smul_right, Finite.realizes.inner,
    Finite.realizes.inner, particle_zero, mul_zero, sub_zero, particle_response,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.sq_norm, Complex.normSq_apply]
  simp
  left
  ring

/-- Scalar subtraction cannot change any one-particle amplitude. -/
theorem gradient_lower (z : Raw n) (d : ℝ) (P : Chart n Slot) (c : ℂ) :
    d^2 / 2 * mean n (gradientSq P.eval z) ≤
      ‖Finite.embed (P.wick (displaced (Fock n) z d) 1 - c • (1 : Repeat.State))‖^2 := by
  have h := particle_bessel n
    (Finite.embed (P.wick (displaced (Fock n) z d) 1 - c • (1 : Repeat.State)))
  rw [Fintype.sum_prod_type] at h
  simp only [particle_square, ← Finset.mul_sum] at h
  apply (mul_le_mul_iff_right₀ (half_pos (count_pos n))).mp
  have he : count n / 2 * (d^2 / 2 * mean n (gradientSq P.eval z)) =
      (d / 2)^2 * ∑ x, gradientSq P.eval z x := by
    rw [mean_eq]
    have hc := (count_pos n).ne'
    field_simp
  rw [he]
  exact h

theorem raw_lower (z : Raw n) (d : ℝ) (e : E) (c : ℂ) :
    d^2 / 2 * mean n (gradientSq (e.grid n) z) ≤
      ‖Finite.embed (Semi.raw [.leaf e] d z 1 - c • (1 : Repeat.State))‖^2 := by
  rw [NodalWick.raw_leaf, ← eval_grid]
  exact gradient_lower z d _ c

#print axioms particle_orthonormal
#print axioms particle_bessel
#print axioms gradientSq
#print axioms particle_square
#print axioms gradient_lower
#print axioms raw_lower

end ADM.Split.ShiftNoise
