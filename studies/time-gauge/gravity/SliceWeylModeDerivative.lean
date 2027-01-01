import SliceWeylModeConformal
import SliceWeylModeGauge
import SliceWeylModeInverse

/-! # The calculated linear tensor is the actual derivative of all-lowered Weyl

The inverse is computed along the perturbed metric. The first-derivative
terms of Riemann are quadratic, so only continuity of that inverse is needed.
The conformal factor, its gradient and Hessian are held fixed. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

theorem weyl_scale_R (g b : Two) (R : Four) (e : ℝ) :
    weyl g b (e • R) = e • weyl g b R := by
  funext i j k l
  simp only [weyl,ricci_scale,trace_scale,kul,Pi.smul_apply,smul_eq_mul]
  ring

private def quotientR (b : Two) (d : Three) (D : Four) (e : ℝ) : Four :=
  fun i j k l => curvature D i j k l + e *
    (dot4 b (connection d i l) (connection d j k) -
     dot4 b (connection d i k) (connection d j l))

private theorem factorR (b : Two) (d : Three) (D : Four) (e : ℝ) :
    riemann b (e • d) (e • D) = e • quotientR b d D e := by
  funext i j k l
  simp only [riemann,curvature_scale,connection_scale,dot4_scale,
    Pi.smul_apply,smul_eq_mul,quotientR]
  ring

theorem continuousAt_trace (h : Two) (U : ℝ → Two) (hU : ∀ i j, ContinuousAt (fun e => U e i j) 0) :
      ContinuousAt (fun e => trace (inverse h e) (U e)) 0 := by
    unfold ContinuousAt trace
    exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      (continuousAt_inverse h i j).tendsto.mul (hU i j).tendsto

private theorem quotient_cont (h : Two) (d : Three) (D : Four) (i j k l : Axis) :
    ContinuousAt (fun e => quotientR (inverse h e) d D e i j k l) 0 := by
  have hd (u v : One) : ContinuousAt (fun e => dot4 (inverse h e) u v) 0 :=
    continuousAt_trace h (fun _ i j => u i * v j) (fun _ _ => continuousAt_const)
  simp only [quotientR]
  fun_prop

private theorem quotient_ricci_cont (h : Two) (d : Three) (D : Four) (j l : Axis) :
    ContinuousAt (fun e => ricci (inverse h e) (quotientR (inverse h e) d D e) j l) 0 :=
  continuousAt_trace h (fun e i k => quotientR (inverse h e) d D e i j k l)
    (fun i k => quotient_cont h d D i j k l)

private theorem factorW (h : Two) (d : Three) (D : Four) (i j k l : Axis) :
    ContinuousAt (fun e => weyl (metric h e) (inverse h e)
      (quotientR (inverse h e) d D e) i j k l) 0 := by
  have hg (i j : Axis) : ContinuousAt (fun e => metric h e i j) 0 := by
    simp only [metric,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have hc := quotient_cont h d D
  have hr := quotient_ricci_cont h d D
  have ht' := continuousAt_trace h (fun e => ricci (inverse h e) (quotientR (inverse h e) d D e)) hr
  have hK (B : ℝ → Two) (hB : ∀ i j, ContinuousAt (fun e => B e i j) 0) :
      ContinuousAt (fun e => kul (metric h e) (B e) i j k l) 0 :=
    ((((hg i k).mul (hB j l)).sub ((hg i l).mul (hB j k))).sub
      ((hg j k).mul (hB i l))).add ((hg j l).mul (hB i k))
  exact ((hc i j k l).sub ((hK _ hr).div_const 2)).add
    ((ht'.mul (hK _ hg)).div_const 12)

theorem deriv_linear_factor {f : ℝ → ℝ} (h : ContinuousAt f 0) :
    HasDerivAt (fun e => e * f e) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (h.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have hn : e ≠ 0 := he
  simp [smul_eq_mul,hn]

theorem flat_ricci_derivative (h : Two) (d : Three) (D : Four) (i j : Axis) :
    HasDerivAt (fun e => ricci (inverse h e) (riemann (inverse h e) (e • d) (e • D)) i j)
      (ricci flat (curvature D) i j) 0 := by
  have hr := deriv_linear_factor (quotient_ricci_cont h d D i j)
  have ht (b : Two) : quotientR b d D 0 = curvature D := by
    funext a b c d
    simp [quotientR]
  simp only [inverse_zero,ht] at hr
  simp only [factorR,ricci_scale,Pi.smul_apply,smul_eq_mul]
  exact hr

/-- Any spatial or spacetime perturbation in the flat conformal chart. -/
theorem flat_derivative (h : Two) (d : Three) (D : Four) (i j k l : Axis) :
    HasDerivAt (fun e => field (metric h e) (inverse h e) (e • d) (e • D) i j k l)
      (linear D i j k l) 0 := by
  have hr := deriv_linear_factor (factorW h d D i j k l)
  have ht (b : Two) : quotientR b d D 0 = curvature D := by
    funext a b c d
    simp [quotientR]
  simp only [metric_zero,inverse_zero,ht] at hr
  simp only [field,factorR,weyl_scale_R,Pi.smul_apply,smul_eq_mul,linear]
  exact hr

/-- Curvature of a conformally related spacetime with multiplier s,
log-scale gradient u and log-scale Hessian F. -/
def physical (s : ℝ) (u : One) (F h : Two) (d : Three) (D : Four) (e : ℝ) : Four :=
  field (s • metric h e) (s⁻¹ • inverse h e)
    (s • rescaledD (metric h e) u (e • d))
    (s • rescaledDD (metric h e) u F (e • d) (e • D))

theorem physical_derivative {h : Two} (hs : Symmetric h)
    {d : Three} (hd : ∀ a, Symmetric (d a)) (D : Four)
    {s : ℝ} (hpos : s ≠ 0) (u : One) (F : Two) (i j k l : Axis) :
    HasDerivAt (fun e => physical s u F h d D e i j k l)
      (s * linear D i j k l) 0 := by
  refine ((flat_derivative h d D i j k l).const_mul s).congr_of_eventuallyEq ?_
  filter_upwards [dual_near hs] with e he
  have hds (a : Axis) : Symmetric ((e • d) a) := by
    intro i j
    simp only [Pi.smul_apply,smul_eq_mul,hd a i j]
  rw [physical,he.conformal u F (e • d) (e • D) hds hpos]
  rfl

/-- At a conformally flat background a tetrad variation multiplies zero. -/
theorem physical_zero (s : ℝ) (hs : s ≠ 0) (u : One) (F h : Two) (d : Three) (D : Four) :
    physical s u F h d D 0 = 0 := by
  have hd (i : Axis) : Symmetric (((0:ℝ) • d) i) := by simp [Symmetric]
  rw [physical,metric_zero,inverse_zero,flat_dual.conformal _ _ _ _ hd hs,
    field,factorR,zero_smul,weyl_zero,smul_zero]

#print axioms flat_ricci_derivative
#print axioms flat_derivative
#print axioms physical_derivative
#print axioms physical_zero
end ADM.Slice.Tidal.Mode
