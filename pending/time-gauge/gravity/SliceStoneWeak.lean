import SliceStoneDomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # From the weak adjoint identity to strong orbit differentiability -/
noncomputable section
namespace ADM.Slice.GroupLaw
open Set Filter Pair MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : ℝ → Op E}

theorem reverse_inner (hu : GroupLaw U) (t : ℝ) (x y : E) :
    ⟪U (-t) x, y⟫_ℂ = ⟪x, U t y⟫_ℂ := by
  rw [← hu.inner t, ← ContinuousLinearMap.mul_apply, ← hu.add, add_neg_cancel,
    hu.zero, ContinuousLinearMap.one_apply]

/-- Transfer the derivative to a translated test vector. Differentiability of x
is the conclusion of the subsequent strong integral identity. -/
theorem adjoint_test (hu : GroupLaw U) {x y : E}
    (hw : ∀ u : ↥(domain U), ⟪energy U u,x⟫_ℂ = ⟪u.val,y⟫_ℂ)
    (u : ↥(domain U)) (t : ℝ) :
    HasDerivAt (fun s => ⟪u.val, U s x⟫_ℂ) ⟪u.val, (-Complex.I) • U t y⟫_ℂ t := by
  have hd : HasDerivAt (fun s => U (-s) u.val) (Complex.I • U (-t) (energy U u)) t := by
    have h := (hu.orbit_deriv u (-t)).scomp (h := fun s : ℝ => -s) t (hasDerivAt_id' t).fun_neg
    simpa only [Function.comp_def, neg_smul, one_smul, neg_neg] using h
  have h := hd.inner ℂ (hasDerivAt_const t x)
  obtain ⟨v,hv,he⟩ := hu.invariant u (-t)
  have hvx : ⟪U (-t) (energy U u), x⟫_ℂ = ⟪u.val, U t y⟫_ℂ := by
    rw [← he, hw, hv, hu.reverse_inner]
  rw [inner_zero_right, zero_add] at h
  simp only [inner_smul_left, Complex.conj_I, hvx, hu.reverse_inner] at h
  rw [inner_smul_right]
  exact h

variable [CompleteSpace E]

/-- The continuous candidate velocity has a strong primitive. -/
theorem adjoint_integral (hu : GroupLaw U)
    (hd : Dense {v | ∃ w, HasDerivAt (fun s => U s v) w 0})
    {x y : E} (hw : ∀ u : ↥(domain U), ⟪energy U u,x⟫_ℂ = ⟪u.val,y⟫_ℂ) (t : ℝ) :
    U t x = x + ∫ s in (0:ℝ)..t, (-Complex.I) • U s y := by
  let F : ℝ → E := fun s => (-Complex.I) • U s y
  have hc : Continuous F :=
    continuous_const.smul (hu.joint.comp (continuous_id.prodMk continuous_const))
  let G : ℝ → E := fun s => x + ∫ r in (0:ℝ)..s, F r
  have hg (s : ℝ) : HasDerivAt G (F s) s :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add x
  have he (u : ↥(domain U)) : ⟪u.val, U t x⟫_ℂ = ⟪u.val, G t⟫_ℂ := by
    let Z : ℝ → ℂ := fun s => ⟪u.val,U s x⟫_ℂ - ⟪u.val,G s⟫_ℂ
    have hz (s : ℝ) : HasDerivAt Z 0 s := by
      have h := (hasDerivAt_const s u.val).inner ℂ (hg s)
      rw [inner_zero_left, add_zero] at h
      have h1 := (hu.adjoint_test hw u s).sub h
      rw [show (-Complex.I) • U s y = F s from rfl, sub_self] at h1
      exact h1
    have hzt : Z t = Z 0 :=
      isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
        (fun s _ => (hz s).differentiableAt.differentiableWithinAt)
        (fun s _ => (hz s).deriv) (mem_univ _) (mem_univ _)
    have hzero : Z 0 = 0 := by simp [Z,G,hu.zero]
    exact sub_eq_zero.mp (hzt.trans hzero)
  apply ext_inner_left ℂ
  intro z
  exact closure_minimal (s := {v | ∃ w, HasDerivAt (fun s => U s v) w 0})
    (t := {v | ⟪v, U t x⟫_ℂ = ⟪v, G t⟫_ℂ})
    (fun v hv => he ⟨v,hv⟩)
    (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    (hd z)

theorem adjoint_deriv (hu : GroupLaw U)
    (hd : Dense {v | ∃ w, HasDerivAt (fun s => U s v) w 0})
    {x y : E} (hw : ∀ u : ↥(domain U), ⟪energy U u,x⟫_ℂ = ⟪u.val,y⟫_ℂ) (t : ℝ) :
    HasDerivAt (fun s => U s x) ((-Complex.I) • U t y) t := by
  have he : (fun s => U s x) =
      (fun s => x + ∫ r in (0:ℝ)..s, (-Complex.I) • U r y) :=
    funext (hu.adjoint_integral hd hw)
  have hc : Continuous (fun r => (-Complex.I) • U r y) :=
    continuous_const.smul (hu.joint.comp (continuous_id.prodMk continuous_const))
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add x

theorem maximal (hu : GroupLaw U)
    (hd : Dense {v | ∃ w, HasDerivAt (fun s => U s v) w 0})
    (x y : E) (hw : ∀ u : ↥(domain U), ⟪energy U u,x⟫_ℂ = ⟪u.val,y⟫_ℂ) :
    ∃ v : ↥(domain U), v.val = x ∧ energy U v = y := by
  have he := hu.adjoint_deriv hd hw 0
  rw [hu.zero, ContinuousLinearMap.one_apply] at he
  let v : ↥(domain U) := ⟨x,⟨_,he⟩⟩
  refine ⟨v, rfl, ?_⟩
  have hv : velocity U v = (-Complex.I) • y := (domain_deriv v).unique he
  rw [energy_eq, hv, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

#print axioms adjoint_test
#print axioms adjoint_integral
#print axioms adjoint_deriv
#print axioms maximal

end ADM.Slice.GroupLaw
