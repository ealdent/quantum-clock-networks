import HalfVarianceHilbert

/-! # Opposite Gaussian phases and their failure to descend

The vacuum overlap depends continuously on variance. The full insertion
map is sensitive to null polynomials, so it does not act on the quotient.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Variance
open TorusSpace MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 235000

def phase (a : ℝ) (f : R) : P →ₗ[ℂ] ℂ :=
  (single (a • f) (-Complex.I)).comp (rescale a).toLinearMap

theorem phase_apply (a : ℝ) (f : R) (p : P) :
    phase a f p = ⟪embed 1,U (a • f) (embed (rescale a p))⟫_ℂ := by
  rw [U_embed]
  rfl

theorem phase_series (a : ℝ) (f : R) (p : P) :
    HasSum (fun n => coefficient (-Complex.I) n * moment a (field f ^ n * p))
      (phase a f p) := by
  refine (single_series (a • f) (-Complex.I) (rescale a p)).congr_fun fun n => ?_
  rw [moment_apply,map_mul,map_pow,rescale_field,field_smul]

theorem phase_vacuum (a : ℝ) (f : R) :
    phase a f 1 = (Real.exp (-(a^2 * avg (f^2))/2):ℂ) := by
  rw [phase_apply,map_one (rescale a),characteristic]
  rw [smul_pow,map_smul,smul_eq_mul]

theorem overlap (t : ℝ) (ht : 0 ≤ t) (f g : R) :
    ⟪U (Real.sqrt t • g) (embed 1),U (Real.sqrt t • f) (embed 1)⟫_ℂ =
      (Real.exp (-(t * avg ((f-g)^2))/2):ℂ) := by
  have he := phase_vacuum (Real.sqrt t) (f-g)
  rw [phase_apply,map_one (rescale (Real.sqrt t)),Real.sq_sqrt ht,smul_sub,sub_eq_add_neg] at he
  rw [U_move,U_add,add_comm]
  exact he

theorem phase_field (a : ℝ) (f g : R) :
    phase a f (field g) = (-Complex.I)*(a:ℂ)^2*B f g*phase a f 1 := by
  have k := single_tilt (a • f) (-Complex.I) g 1
  simp only [mul_one,d_one,map_zero,zero_add] at k
  rw [B_symm,B_smul,B_symm g f] at k
  change single (a • f) (-Complex.I) (rescale a (field g)) = _ * single (a • f) (-Complex.I) (rescale a 1)
  rw [rescale_field,map_smul,smul_eq_mul,k,map_one (rescale a)]
  ring

theorem phase_detects_null {a : ℝ} (ha : a ≠ 0) {f : R} (hf : f ≠ 0) :
    phase a f (field f) ≠ 0 := by
  rw [phase_field,B_self,phase_vacuum]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha)))
      (Complex.ofReal_ne_zero.mpr (variance_pos hf).ne'))
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

theorem phase_not_descending {f : R} (hf : f ≠ 0) :
    ¬ ∃ A : Physical → Physical, ∀ p,
      ⇑(A (rig p)) =ᵐ[μ] fun t => phase (Real.sqrt t.val) f p := by
  rintro ⟨A,h⟩
  have e := h (field f)
  have k := h 0
  rw [rig_field] at e
  rw [map_zero] at k
  have hp : ∀ᵐ t ∂μ, (t:Band).val ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq,not_not] using
      ((Set.countable_singleton (0:ℝ)).preimage
        (Subtype.val_injective (p:=fun t => t ∈ Band))).measure_zero μ
  obtain ⟨t,ht,he,hk⟩ := (hp.and (e.and k)).exists
  have hs := (Real.sqrt_pos.mpr (lt_of_le_of_ne t.property.1 (Ne.symm ht))).ne'
  exact phase_detects_null hs hf (he.symm.trans (hk.trans (map_zero _)))

#print axioms phase_series
#print axioms phase_vacuum
#print axioms overlap
#print axioms phase_field
#print axioms phase_not_descending
end ADM.Quantum.HalfFock.Variance
