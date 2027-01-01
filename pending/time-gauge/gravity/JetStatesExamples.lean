import JetStatesMomentBound

/-!
# Identical one-normal covariance with any physical weight below one

The variance law has two atoms. The nonzero atom is moved so that
the covariance of every pair of one-normal words remains fixed.
-/
noncomputable section
namespace ADM.Quantum.JetStates
open TorusSpace hiding field
open JetWard HalfFock.Moments MeasureTheory Polynomial
open scoped InnerProductSpace NNReal
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1280000

def twoPoint (r : ℝ) (b : ℝ≥0) : Measure ℝ≥0 :=
  addAtom (ENNReal.ofReal (1-r) • Measure.dirac b) r

private theorem single_moments (r : ℝ) (b : ℝ≥0) :
    HasMoments (ENNReal.ofReal (1-r) • Measure.dirac b) :=
  fun _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem two_moments (r : ℝ) (b : ℝ≥0) : HasMoments (twoPoint r b) :=
  addAtom_moments (single_moments r b) _

variable {r : ℝ} (hr : 0 ≤ r) (hl : r ≤ 1) (b : ℝ≥0)
include hr hl

theorem two_average (q : ℂ[X]) :
    average (two_moments r b) q =
      ((1-r : ℝ):ℂ) * q.eval ((b:ℝ):ℂ) + (r:ℂ) * q.eval 0 := by
  change (∫ t : ℝ≥0, q.eval ((t:ℝ):ℂ) ∂twoPoint r b) = _
  rw [twoPoint,addAtom,integral_add_measure ((single_moments r b).polynomial q)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
    ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal (sub_nonneg.mpr hl),
    NNReal.coe_zero,Complex.ofReal_zero,Complex.real_smul,Complex.real_smul]

theorem two_probability : IsProbabilityMeasure (twoPoint r b) := by
  have h := (two_average hr hl b (X^0)).symm.trans (average_power _ _)
  simp only [pow_zero,eval_one,mul_one,← Complex.ofReal_add,sub_add_cancel,
    Complex.ofReal_one,integral_const,smul_eq_mul] at h
  rw [isProbabilityMeasure_iff,← ENNReal.toReal_eq_one_iff]
  exact Complex.ofReal_injective h.symm

theorem two_mean : (∫ t : ℝ≥0, (t:ℝ) ∂twoPoint r b) = (1-r)*(b:ℝ) := by
  have h := (two_average hr hl b (X^1)).symm.trans (average_power _ _)
  simp only [pow_one,eval_X,mul_zero,add_zero,← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h.symm

theorem two_weight (u : Interaction) (Λ : ℝ) (hb : b ≠ 0) :
    weight (realize u Λ (two_moments r b)) = r := by
  have h := realize_represents u Λ (two_moments r b)
  apply le_antisymm _ ((addAtom_mass (single_moments r b) r).trans
    (weight_max _ (h.dominates (two_moments r b))))
  have hb' : ((b:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hb)
  let q : ℂ[X] := C ((b:ℝ):ℂ) - X
  have hq : q.eval ((b:ℝ):ℂ) = 0 := by simp only [q,eval_sub,eval_C,eval_X,sub_self]
  have hz : q.eval 0 ≠ 0 := by simpa only [q,eval_sub,eval_C,eval_X,sub_zero] using hb'
  have h0 : (square q).eval ((b:ℝ):ℂ) = 0 := by
    rw [square,eval_mul,hq,mul_zero]
  have hm := (h.moment_test (two_moments r b) _).mp le_rfl q
  rw [two_average hr hl b,h0,mul_zero,zero_add,
    show (square q).eval 0 = _ from evalZero_square q,← Complex.ofReal_mul,
    Complex.ofReal_re] at hm
  exact le_of_mul_le_mul_right hm (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))

omit hl in
/-- Positive covariance does not decide whether the Hilbert solution exists.
Each member has the same minimal null space, even at zero physical weight. -/
theorem fixed_response (u : Interaction) (Λ : ℝ) (hlt : r < 1) :
    ∃ (μ : Measure ℝ≥0) (hm : HasMoments μ), IsProbabilityMeasure μ ∧
      response (realize u Λ hm) = 1 ∧ weight (realize u Λ hm) = r ∧
      LinearMap.ker (realize u Λ hm) = defects u Λ ∧
      ((∃ v : Half.Classification.sector hm, v ≠ 0 ∧
        ∀ N p, ⟪v,realize u Λ hm (Hcyc u Λ N p)⟫_ℂ = 0) ↔ 0 < r) := by
  have hp := sub_pos.mpr hlt
  let b : ℝ≥0 := ⟨(1-r)⁻¹,by positivity⟩
  have hb : b ≠ 0 := NNReal.coe_ne_zero.mp (inv_ne_zero hp.ne')
  let hm := two_moments r b
  letI hμ := two_probability hr hlt.le b
  have h := realize_kinematic u Λ hm
  have ha : response (realize u Λ hm) = 1 := by
    rw [(realize_represents u Λ hm).mean hm,two_mean hr hlt.le b]
    exact mul_inv_cancel₀ hp.ne'
  have hw := two_weight hr hlt.le b u Λ hb
  refine ⟨twoPoint r b,hm,hμ,ha,hw,h.minimal_kernel (by rw [ha]; exact one_ne_zero),?_⟩
  rw [solution_iff_atomic _ h (realize_dense u Λ hm),atomic_iff _ h,hw]

#print axioms two_probability
#print axioms two_weight
#print axioms fixed_response
end ADM.Quantum.JetStates
