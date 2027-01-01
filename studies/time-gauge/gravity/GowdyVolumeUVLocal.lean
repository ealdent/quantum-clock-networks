import GowdyVolumeUVLocalContinuous
import GowdyVolumeUVLocalSpan

/-! # The exact oscillator propagator

The integrated coefficient equation is continuous in the initial
state, so it extends from the invariant dense domain to every input.
Each fixed coefficient is differentiable, including for states outside
the domain of the strong generator. -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

theorem jacobi_joint (w : ℝ) (j : ℕ) :
    Continuous (fun p : ℝ × Oscillator => jacobi w p.1 p.2 j) := by
  have hc (i : ℕ) : Continuous (fun p : ℝ × Oscillator => p.2 i) := by
    simp only [← coordinate_apply]
    exact (coordinate i).continuous.comp continuous_snd
  exact ((continuous_const.mul (hc (j-1))).sub (continuous_const.mul (hc (j+1)))).sub
    ((continuous_const.mul (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_fst))).mul (hc j))

theorem localOp_jacobi_joint (w a : ℝ) (j : ℕ) :
    Continuous (Function.uncurry fun (x : Oscillator) (t : ℝ) =>
      jacobi w t (localOp w a t x) j) := by
  have hc : Continuous (fun p : Oscillator × ℝ => ((w,a,p.2),p.1)) :=
    (continuous_const.prodMk (continuous_const.prodMk continuous_snd)).prodMk continuous_fst
  exact (jacobi_joint w j).comp (continuous_snd.prodMk (localOp_joint.comp hc))

theorem localOp_jacobi_cont (w a : ℝ) (x : Oscillator) (j : ℕ) :
    Continuous (fun t => jacobi w t (localOp w a t x) j) := by
  have hc : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
  have h := (localOp_jacobi_joint w a j).comp hc
  exact h

theorem localOp_integral (w a b : ℝ) (x : Oscillator) (j : ℕ) :
    (∫ t in a..b, jacobi w t (localOp w a t x) j) = localOp w a b x j - x j := by
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) (localOp_jacobi_joint w a j) a b
  have he : Continuous (fun y : Oscillator => localOp w a b y j - y j) := by
    simp only [← coordinate_apply]
    exact ((coordinate j).continuous.comp (localOp w a b).continuous).sub (coordinate j).continuous
  refine closure_minimal ?_ (isClosed_eq hi he) (ray_dense x)
  intro y hy
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => localOp w a t y j) (fun t _ => (localOp_jacobi w a t hy).coeff j)
    ((localOp_jacobi_cont w a y j).intervalIntegrable a b)
  simp only [localOp_self] at h
  exact h

/-- Every initial Hilbert vector satisfies the component equation,
even when no strong derivative has been assumed. -/
theorem localOp_coeff_deriv (w a b : ℝ) (x : Oscillator) (j : ℕ) :
    HasDerivAt (fun t => localOp w a t x j) (jacobi w b (localOp w a b x) j) b := by
  have hc := localOp_jacobi_cont w a x j
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a b)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const (x j)
  simpa only [localOp_integral,sub_add_cancel] using h

/-- If a strong derivative exists, the tridiagonal formula identifies it uniquely. -/
theorem localOp_deriv_iff (w a b : ℝ) (x y : Oscillator) :
    HasDerivAt (fun t => localOp w a t x) y b ↔
      DifferentiableAt ℝ (fun t => localOp w a t x) b ∧
      ∀ j, y j = jacobi w b (localOp w a b x) j := by
  have h (u : Oscillator) (hd : HasDerivAt (fun t => localOp w a t x) u b) (j : ℕ) :
      u j = jacobi w b (localOp w a b x) j := by
    have he := ((coordinate j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt b hd
    rw [← coordinate_apply]
    exact he.unique ((localOp_coeff_deriv w a b x j).congr_of_eventuallyEq
      (Eventually.of_forall fun t => coordinate_apply j (localOp w a t x)))
  refine ⟨fun hy => ⟨hy.differentiableAt,h y hy⟩,fun ⟨hd,he⟩ => ?_⟩
  refine hd.hasDerivAt.congr_deriv ?_
  exact lp.ext <| funext fun j => (h _ hd.hasDerivAt j).trans (he j).symm

#print axioms jacobi_joint
#print axioms localOp_jacobi_joint
#print axioms localOp_jacobi_cont
#print axioms localOp_integral
#print axioms localOp_coeff_deriv
#print axioms localOp_deriv_iff

end ADM.Gowdy.VolumeUV
