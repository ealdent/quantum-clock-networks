import MellinClock

/-! # Shape-dependent normalization and scalar boundary values

The scalar coordinate h is unrestricted and real. The ADM scalar that
realizes it is amp(m) · ν · h. The normalization is a function only of
the conformal geometry, independent of any elapsed time profile. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin
open TorusSpace Wheeler HJ Retarded
open HalfFock (embed P)
open HalfFock.Oscillator (amp)
open HalfFock.Oscillator.Profile (excited state_norm excited_norm)
open ShapeTime (Regular reference)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

variable {m c : ℝ} {z : Q}

/-- Scale of the raw Mellin coefficient in the Gaussian scalar norm. -/
def normalization (m : ℝ) (z : Q) : ℝ :=
  amp m * ‖embed (HalfFock.field (reference z))‖

theorem normalization_level (m c : ℝ) (z : Q) :
    normalization m z = amp m * ‖embed (Moving.level m c reference z)‖ := by
  rw [Moving.level_eq,excited,state_norm,normalization]

theorem normalization_sq (m : ℝ) (z : Q) :
    normalization m z ^ 2 = amp m ^ 2 * avg (reference z * reference z) := by
  rw [normalization_level m 1,mul_pow,Moving.level_eq,excited_norm]

theorem normalization_pos (hm : 0 < m) (hz : Regular z) : 0 < normalization m z := by
  rw [normalization_level m 1]
  exact mul_pos (amp_positive hm)
    (norm_pos_iff.mpr (Moving.level_ne m 1 (U := reference) (ShapeTime.reference_pos hz)))

theorem normalization_shape (m : ℝ) {y : Q} {f : R} (hf : Half.Positive f)
    (h : (g y).q = f • (g z).q) : normalization m y = normalization m z := by
  rw [normalization,normalization,ShapeTime.reference_shape hf h]

theorem normalization_run (m r : ℝ) (z : Q) (T : R) :
    normalization m (ShapeTime.run r z T) = normalization m z := by
  rw [normalization,normalization,ShapeTime.run_reference]

theorem normalization_fixed (m : ℝ) (z : Q) (p : R) :
    normalization m (fixed z p) = normalization m z := by
  rw [normalization,normalization,fixed_reference]

/-- Invariance also covers the infinitesimal spatial constraints. -/
theorem normalization_invariant (m : ℝ) (hc : c ≠ 0) (hz : Regular z) :
    Moving.Invariant m c z (fun y => (normalization m y : ℂ)) := by
  have hs : Moving.Solves m c z (Moving.level m c reference) :=
    (((Moving.intrinsic c hz).solves hc m).add ((Moving.ground m c z).constant (-1)))
  have hn := norm_ne_zero_iff.mpr
    (Moving.level_ne m c (U := reference) (ShapeTime.reference_pos hz))
  intro v A k
  have a := (hs.norm_sq k).sqrt (by rw [Moving.start]; exact pow_ne_zero _ hn)
  simp only [Real.sqrt_sq (norm_nonneg _),zero_div] at a
  have b := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (a.const_mul (amp m))
  simpa only [Function.comp_def,Complex.ofRealCLM_apply,mul_zero,Complex.ofReal_zero,
    normalization_level m c] using b

/-- The scalar function obtained by evaluating the two boundary coefficients
on actual configurations of one fixed metric. -/
def boundary (m c : ℝ) (b d : ℂ) (z : Q) (h : R) : ℂ :=
  b + d * value m (rateH c) (fixed z (amp m • (nu z * h))) / (normalization m z : ℂ)

theorem boundary_apply (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) (h : R) :
    boundary m c b d z h = (Moving.pair m c reference b d z).val h := by
  have ha := Complex.ofReal_ne_zero.mpr (amp_positive hm).ne'
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
    (Moving.level_ne m c (U := reference) (ShapeTime.reference_pos hz)))
  rw [boundary,value_full hm hc hz,normalization_level m c,Complex.ofReal_mul]
  change _ = b * (1 : ℂ) + d * ((‖embed (Moving.level m c reference z)‖:ℂ)⁻¹ *
    (Moving.level m c reference z).val h)
  field_simp

theorem boundary_eq (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) :
    boundary m c b d z = (Moving.pair m c reference b d z).val :=
  funext (boundary_apply hm hc hz b d)

theorem boundary_raw (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) (h : R) :
    b + d * value m (rateH c) (fixed z (amp m • (nu z * h))) =
      (Moving.pair m c reference b (d * (normalization m z : ℂ)) z).val h := by
  rw [←boundary_apply hm hc hz,boundary,mul_right_comm d (normalization m z:ℂ),
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (normalization_pos hm hz).ne')]

/-- Recover the normalized section directly at the original scalar. -/
theorem pair_coordinate (hm : 0 < m) (hc : c ≠ 0) (hz : Regular z) (b d : ℂ) :
    (Moving.pair m c reference b d z).val (coordinate m z) =
      b + d * value m (rateH c) z / (normalization m z : ℂ) := by
  rw [←boundary_apply hm hc hz,boundary,value_full hm hc hz,value_level hm hc hz]

#print axioms normalization_sq
#print axioms normalization_pos
#print axioms normalization_shape
#print axioms normalization_run
#print axioms normalization_invariant
#print axioms boundary_eq
#print axioms boundary_raw
#print axioms pair_coordinate
end ADM.Quantum.Response.Mellin
