import OscillatorProfileTangent
import Mathlib.Analysis.Calculus.DSlope

/-! # Profile chain rule for scalar phases -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


variable {L G : ℝ → R} {l : R}

/-- The scalar chain rule uses continuous divided differences even where
the profile has stationary zeros. Only agreement near the base is needed. -/
theorem compose_zero (h : Variation L l) (e : L 0 = 0) {φ : ℝ → ℝ} {a : ℝ}
    (hφ : HasDerivAt φ a 0)
    (hg : ∀ᶠ t in 𝓝 0, ∀ x, eval x (G t) = φ (eval x (L t))) :
    Variation G (a • l) := by
  intro x
  have d : ContinuousAt (dslope φ 0) (eval x (L 0)) := by
    rw [e,map_zero,continuousAt_dslope_same]
    exact hφ.differentiableAt
  refine ((d.comp (f := fun y : ℝ × Point => eval y.2 (L y.1)) (h.joint x)).mul (h x)).congr ?_
  filter_upwards [continuousAt_fst.tendsto.eventually hg] with y hy
  simp only [Function.comp_def]
  by_cases ht : y.1 = 0
  · rw [ht,e,map_zero,dslope_same,hφ.deriv,secant_zero,secant_zero,map_smul,smul_eq_mul]
  rw [secant_eval _ _ _ ht, secant_eval _ _ _ ht, hy y.2,
    hg.self_of_nhds y.2,e,map_zero,←sub_smul_dslope,smul_eq_mul]
  ring

theorem variation_sin (h : Variation L l) (e : L 0 = 0) :
    Variation (fun t => sinProfile (L t)) l := by
  simpa only [Real.cos_zero,one_smul] using
    compose_zero (G := fun t => sinProfile (L t)) h e (Real.hasDerivAt_sin 0)
      (Eventually.of_forall fun t x => sin_eval _ _)

theorem variation_cos (h : Variation L l) (e : L 0 = 0) :
    Variation (fun t => cosProfile (L t)) 0 := by
  simpa only [Real.sin_zero,neg_zero,zero_smul] using
    compose_zero (G := fun t => cosProfile (L t)) h e (Real.hasDerivAt_cos 0)
      (Eventually.of_forall fun t x => cos_eval _ _)

theorem spin_tangent_zero (h : Variation L l) (e : L 0 = 0) (p : P) :
    Tangent (fun t => spin (L t) p) (Complex.I • number l p) := by
  induction p using creation_induction with
  | const z => simp only [spin_lit, number_lit, smul_zero]; exact .constant _
  | add p q ih ik => simp only [map_add, smul_add]; exact ih.add ik
  | scale a p ih =>
    simp only [map_smul]
    rw [smul_comm]
    exact ih.scale a
  | step f p ih =>
    have hc : cosProfile 0 = 1 := eval_ext fun x => by rw [cos_eval,map_zero,Real.cos_zero,map_one]
    have hs : sinProfile 0 = 0 := eval_ext fun x => by rw [sin_eval,map_zero,Real.sin_zero]
    have a := ih.up ((variation_cos h e).mul (Variation.const f))
    have b := ih.up ((variation_sin h e).mul (Variation.const f))
    simp only [e,hc,hs,zero_mul,mul_zero,one_mul,add_zero,zero_add,
      spin_zero,rise_zero,map_smul,smul_zero] at a b
    simp only [spin_rise,number_rise,smul_add,add_comm (Complex.I • rise (l * f) p)]
    exact a.add (b.scale _)

theorem spin_tangent (h : Variation L l) (p : P) :
    Tangent (fun t => spin (L t) p) (Complex.I • number l (spin (L 0) p)) := by
  have e := spin_tangent_zero (h.sub (Variation.const (L 0))) (sub_self _)
    (spin (L 0) p)
  simpa only [spin_sum,sub_add_cancel,sub_zero] using e

#print axioms compose_zero
#print axioms spin_tangent
end ADM.Quantum.HalfFock.Oscillator.Profile
