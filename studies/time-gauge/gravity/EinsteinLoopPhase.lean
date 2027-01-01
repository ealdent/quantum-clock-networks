import EinsteinLoopTerm

/-! # Every local subtraction is purely imaginary -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Loop
open Filter Set Flow RadialTT Flow.DeSitter Flow.DeSitter.Torus
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Window
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096


variable {s t : ℝ} {u v : ℝ → ℂ}

theorem contact_star (s t c : ℝ) (u v : ℝ → ℂ) :
    conj (contact s t c u v) = contact s t c v u := by
  simp only [contact,raise,intervalIntegral,map_sub,← integral_conj,map_mul,
    starRingEnd_self_apply,Complex.conj_ofReal]
  congr 1 <;> apply MeasureTheory.integral_congr_ae <;>
    exact Eventually.of_forall fun r => by ring

theorem contact_step (hu : Bump s t u) (hv : Bump s t v) (c : ℝ) :
    contact s t c (step c u) v = -contact s t c u (step c v) := by
  let b := fun r => conj (raise c v r)
  have h₁ := hu.raise c
  have h₂ := hv.raise c
  have db (r : ℝ) : HasDerivAt b (conj (step c v r)) r :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt r
      ((contDiff_infty_iff_deriv.mp h₂.regular).1 r).hasDerivAt
  have cb : Continuous b := continuous_star.comp h₂.regular.continuous
  have cd : Continuous (fun r => conj (step c v r)) :=
    continuous_star.comp h₂.slope.regular.continuous
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=s) (b:=t) cb.continuousOn h₁.regular.continuous.continuousOn
    (fun r _ => db r) (fun r _ => ((contDiff_infty_iff_deriv.mp h₁.regular).1 r).hasDerivAt)
    (cd.intervalIntegrable _ _) (h₁.slope.regular.continuous.intervalIntegrable _ _)
  rw [h₁.left.eq_of_nhds,h₁.right.eq_of_nhds,Pi.zero_apply,Pi.zero_apply,mul_zero,mul_zero,sub_zero,
    zero_sub] at eq
  have hc : contact s t c v (step c u) = -contact s t c (step c v) u := by
    refine Eq.trans ?_ eq
    apply intervalIntegral.integral_congr
    intro r _
    simp only [b,raise,step,map_mul,Complex.conj_ofReal]
    ring
  have hr := congrArg (starRingEnd ℂ) hc
  rwa [map_neg,contact_star,contact_star] at hr

theorem face_step (hu : Bump s t u) (hv : Bump s t v) (c S : ℝ) (n : ℕ) :
    face s t c S (step c u) v n = -face s t c S u (step c v) n := by
  induction n generalizing v with
  | zero => simp [face]
  | succ n ih =>
    have hd : Bump s t (step c v) := (hv.raise c).slope
    rw [face,face,contact_step hu hv,ih hd]
    ring

theorem face_star (hu : Bump s t u) (hv : Bump s t v) (c S : ℝ) (n : ℕ) :
    conj (face s t c S u v n) = -face s t c S v u n := by
  induction n generalizing v with
  | zero => simp [face]
  | succ n ih =>
    have hd : Bump s t (step c v) := (hv.raise c).slope
    rw [face,map_div₀,map_sub,contact_star,ih hd,
      face_step hv hu,map_mul,Complex.conj_I,Complex.conj_ofReal,
      face]
    ring

theorem subtraction_re {c : ℝ} {f : ℝ → ℂ}
    (h : Bump s t f) (hc : c ≠ 0) (g : Triad) (n : ℕ) :
    (subtraction s t c f g n).re = 0 := by
  have hv := (slow_control h hc).bump g
  have he := congrArg Complex.re (face_star hv hv c (frequencies g).sum n)
  rw [Complex.conj_re,Complex.neg_re] at he
  rw [subtraction,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_eq_zero_of_right _ (by linarith)

#print axioms contact_step
#print axioms face_star
#print axioms subtraction_re
end ADM.Quantum.HJ.TensorCubic.Loop
