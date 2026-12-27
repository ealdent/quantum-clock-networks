import Frontiers.path_capacity.extensions.MixedSpeedLaw

/-! The discarded branch must carry the missing average coherence. The trace argument allows any stationary input marginal and any finite joint preparation. -/
namespace MixedDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {C : Clock 2}

open SignalRead DateBit ChosenDate
open Filter Topology

/-- Reported dates and signal states conditional on a success.
M is the signal marginal before any trial is discarded. -/
def delivers (R : Orbit C) (τ : Measure Interval) (q : ℝ) (M : CMat (Fin 2)) : Prop :=
  0 ≤ q ∧ ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (B : Joint C J) (D : FilterReader J), read B.state 1 = M ∧
      ∀ s, MeasurableSet s → read B.state (D.E s) = q • weight τ R.state s

theorem trace_bound {A : CMat (Fin 2)} (p : A.PosSemidef) :
    2 * ‖A 0 1‖ ≤ A.trace.re := by
  let z := wave (A 0 1).arg
  have a : star z * z = 1 := phase_unit _
  have b : (z * A 0 1).re = ‖A 0 1‖ := turn_real _
  have u := (Complex.nonneg_iff.mp (p.2 ![1,-z])).1
  simp only [dotProduct,mulVec,Fin.sum_univ_two,Pi.star_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,star_one,one_mul,mul_one,star_neg] at u
  have t : A 0 0 + A 0 1 * -z + -star z * (A 1 0 + A 1 1 * -z) =
      A.trace - (z * A 0 1 + star (z * A 0 1)) := by
    rw [StarMul.star_mul,p.1.apply 1 0,trace,Fin.sum_univ_two,diag_apply,diag_apply]
    linear_combination A 1 1 * a
  rw [t,Complex.sub_re,Complex.add_re,Complex.star_def,Complex.conj_re,b] at u
  linarith

theorem at_most (R : Orbit C) : radius R ≤ 1 := by
  have a := trace_bound R.ps
  rwa [tr R,Complex.one_re] at a

variable {M : CMat (Fin 2)} {q : ℝ} {R : Orbit C} {τ : Measure Interval} [IsProbabilityMeasure τ]

omit [IsProbabilityMeasure τ] in
theorem remainder (h : delivers R τ q M) :
    C.quiet M ∧ M.trace = 1 ∧ (M-q • R.avg τ).PosSemidef := by
  obtain ⟨_,J,f,e,B,D,rfl,w⟩ := h
  refine ⟨marginal B,?_,?_⟩
  · simp only [trace,diag_apply,read_total]
    simpa only [trace,diag_apply,Fintype.sum_prod_type] using B.tr
  have t := positive_read B.state B.pos D.fail
  rw [read_sub,w _ MeasurableSet.univ] at t
  simpa only [weight,Measure.restrict_univ,Orbit.avg,Source.average,Orbit.path] using t

theorem residual (h : delivers R τ q M) (n : C.energy 0 ≠ C.energy 1) :
    2*q * ‖R.avg τ 0 1‖ ≤ 1-q := by
  obtain ⟨d,t,r⟩ := remainder h
  have a := trace_bound r
  rw [trace_sub,t,trace_smul,R.normalized,Matrix.sub_apply,d _ _ n,zero_sub,
    norm_neg,Matrix.smul_apply,Complex.real_smul,Complex.real_smul,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1,mul_one,Complex.sub_re,
    Complex.one_re,Complex.ofReal_re] at a
  linarith only [a]

theorem loss (h : delivers R τ q M) (l : 0 < frequency C) (v : frequency C ≤ π/2) :
    q * (1 + radius R * cos (frequency C)) ≤ 1 := by
  let g := C.energy 0-C.energy 1
  have f : frequency C = |g|/2 := by rw [frequency,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [f] at l v
  have n : C.energy 0 ≠ C.energy 1 := by intro t;simp [g,t] at l
  have a := residual h n
  rw [R.avg_cell,norm_mul] at a
  have m := (centered τ g (by linarith)).trans (Complex.re_le_norm _)
  rw [norm_mul,wave_norm,one_mul,← f] at m
  have b := mul_le_mul_of_nonneg_left m (show 0 ≤ 2*q*‖R.init 0 1‖ by have := h.1;positivity)
  change 2*q * (‖R.init 0 1‖ * ‖phase τ g‖) ≤ 1-q at a
  rw [radius]
  linarith only [b,a]

end
end MixedDate
