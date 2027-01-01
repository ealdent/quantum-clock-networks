import OscillatorApproxBorn
import HJWeakModes

/-! # A sharp distinction between fixed directions and all directions at once -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

open HJ.Oscillation

theorem weak_slope (p : P) (σ a : R) :
    Tendsto (fun n => (d (a * HJ.mode n) p).val σ) atTop (𝓝 0) := by
  induction p using polys_induction with
  | constant z =>
    simp only [d_lit]
    exact tendsto_const_nhds
  | add p q ih ik =>
    simp only [map_add]
    change Tendsto (fun n => (d (a * HJ.mode n) p).val σ + (d (a * HJ.mode n) q).val σ)
      atTop (𝓝 0)
    simpa only [zero_add] using (ih.add ik)
  | step f p ih =>
    simp only [d_step]
    change Tendsto (fun n => B f (a * HJ.mode n) * p.val σ +
      B f σ * (d (a * HJ.mode n) p).val σ) atTop (𝓝 0)
    have hv : Tendsto (fun n => B f (a * HJ.mode n)) atTop (𝓝 0) := by
      simpa only [B,mul_assoc,Complex.ofReal_zero] using cast_tendsto (weak_mode (f*a))
    simpa only [zero_mul,mul_zero,zero_add] using
      (hv.mul_const (p.val σ)).add (ih.const_mul (B f σ))

theorem Section.high_derivative {F : R → P} (h : Section F) (σ a : R) :
    Tendsto (fun n => derivative F σ (a * HJ.mode n)) atTop (𝓝 0) := by
  induction h with
  | atom p q =>
    simp only [derivative_atom,map_smul]
    simpa only [zero_smul] using (weak_slope p σ a).smul
      (tendsto_const_nhds (x := embed q))
  | @add F G h k ih ik =>
    have add (r : R) : derivative (fun τ => F τ + G τ) σ r =
        derivative F σ r + derivative G σ r := by
      simp only [derivative,map_add]
      exact ((h.has_deriv σ r).add (k.has_deriv σ r)).deriv
    simp only [add]
    simpa only [zero_add] using ih.add ik

theorem norm_field_sq (f : R) : ‖embed (field f)‖ ^ 2 = avg (f*f) := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),embed_field]
  rfl

theorem high_field (f : R) :
    Tendsto (fun n => ‖embed (field (HJ.mode n * f))‖) atTop
      (𝓝 (Real.sqrt ((1/2:ℝ) * avg (f*f)))) := by
  have a (n : ℕ) : ‖embed (field (HJ.mode n * f))‖ =
      Real.sqrt (avg (f*f*(HJ.mode n * HJ.mode n))) := by
    rw [show f*f*(HJ.mode n*HJ.mode n) = HJ.mode n*f*(HJ.mode n*f) by ring,
      ←norm_field_sq,Real.sqrt_sq (norm_nonneg _)]
  simp only [a]
  exact (weak_square (f*f)).sqrt

theorem field_contract (f L : R) (h : ∀ x, |eval x L| ≤ 1) :
    ‖embed (field (L*f))‖ ≤ ‖embed (field f)‖ := by
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_field_sq,norm_field_sq,
    ←sub_nonneg,←map_sub]
  have nn (s : R) (hs : ∀ x, 0 ≤ eval x s) : 0 ≤ avg s := by
    by_contra! hn
    have a := avg_pos (s - avg s • (1:R)) (fun x => by
      rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one]
      exact sub_pos.mpr (hn.trans_le (hs x)))
    rw [map_sub,map_smul,avg_one,smul_eq_mul,mul_one,sub_self] at a
    exact lt_irrefl _ a
  apply nn
  intro x
  simp only [map_sub,map_mul,←sq,mul_pow]
  exact sub_nonneg.mpr (mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr (h x)))

#print axioms Section.high_derivative
#print axioms high_field
#print axioms field_contract
end ADM.Quantum.HalfFock.Oscillator.Approx
