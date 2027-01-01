import HalfDilationResolvent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The polynomial domain is a core for the strong generator
The closed graph is contained in the derivative graph by integration
and continuity. Surjectivity of one resolvent gives the reverse inclusion,
because a unitary orbit cannot have a nonzero real growth eigenvalue.
-/
noncomputable section
namespace ADM.Quantum.HalfFock.Dilation
open MeasureTheory Set Filter Polynomial
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 235000

theorem continuous_joint : Continuous (fun v : H × ℝ => U v.2 v.1) := by
  rw [continuous_iff_continuousAt]
  intro v
  refine ((U_continuous v.1).comp continuous_snd |>.tendsto v).congr_dist ?_
  simp only [Function.comp_apply,Isometry.dist_eq (LinearIsometryEquiv.isometry _)]
  simpa only [dist_self] using
    ((continuous_const (y:=v.1)).dist continuous_fst).tendsto v

theorem graph_integral {x y : H} (h : (x,y) ∈ graph) (t : ℝ) :
    (∫ s in (0:ℝ)..t, U s y) = U t x - x := by
  have hc : Continuous (fun y : H => ∫ s in (0:ℝ)..t, U s y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun y : H => fun s : ℝ => U s y) continuous_joint _ _
  refine graph_induction h
    (C:=fun v => (∫ s in (0:ℝ)..t, U s v.2) = U t v.1 - v.1)
    (isClosed_eq (hc.comp continuous_snd)
      (((U t).continuous.comp continuous_fst).sub continuous_fst)) ?_
  intro p
  simpa only [U_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => U_deriv p s)
      ((U_continuous (J (corrected p))).intervalIntegrable 0 t)

theorem deriv_of_integral {x y : H}
    (h : ∀ t, (∫ s in (0:ℝ)..t, U s y) = U t x - x) (t : ℝ) :
    HasDerivAt (fun s => U s x) (U t y) t := by
  have hd := U_continuous y
  have he := intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 t)
    hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  simpa only [h,sub_add_cancel] using he.add_const x

theorem graph_hasDerivAt {x y : H} (h : (x,y) ∈ graph) :
    HasDerivAt (fun s => U s x) y 0 := by
  simpa only [U_zero] using deriv_of_integral (graph_integral h) 0

theorem deriv_skew {x y u v : H} (h : HasDerivAt (fun s => U s x) y 0)
    (k : HasDerivAt (fun s => U s u) v 0) :
    ⟪x,v⟫_ℂ + ⟪y,u⟫_ℂ = 0 := by
  have e := h.inner ℂ k
  simp only [LinearIsometryEquiv.inner_map_map,U_zero] at e
  exact e.unique (hasDerivAt_const (0:ℝ) ⟪x,u⟫_ℂ)

theorem core_iff (x y : H) :
    (x,y) ∈ graph ↔ HasDerivAt (fun s => U s x) y 0 := by
  refine ⟨graph_hasDerivAt,fun h => ?_⟩
  obtain ⟨u,v,hg,he⟩ := graph_resolvent (x - (2:ℂ) • y)
  have ha : x-u = (2:ℂ) • (y-v) := by
    rw [smul_sub]
    calc
      _ = (x-(2:ℂ) • y) - (u-(2:ℂ) • v) + ((2:ℂ) • y - (2:ℂ) • v) := by abel
      _ = _ := by rw [he,sub_self,zero_add]
  have hd : HasDerivAt (fun s => U s (x-u)) (y-v) 0 := by
    simp only [map_sub]
    exact h.fun_sub (graph_hasDerivAt hg)
  have e := deriv_skew hd hd
  rw [ha,inner_smul_left,inner_smul_right,map_ofNat] at e
  have hy : y-v = 0 := by
    apply (inner_self_eq_zero (𝕜:=ℂ)).mp
    linear_combination (1/4:ℂ) * e
  rw [hy,smul_zero] at ha
  rw [sub_eq_zero.mp ha,sub_eq_zero.mp hy]
  exact hg

theorem graph_U (t : ℝ) {x y : H} (h : (x,y) ∈ graph) : (U t x,U t y) ∈ graph := by
  apply (core_iff _ _).mpr
  have e := ((U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    0 (graph_hasDerivAt h)
  apply e.congr_of_eventuallyEq
  refine Eventually.of_forall fun s => ?_
  change U s (U t x) = U t (U s x)
  rw [U_add,U_add,add_comm]

theorem graph_unique {x y z : H} (h : (x,y) ∈ graph) (k : (x,z) ∈ graph) : y = z :=
  (graph_hasDerivAt h).unique (graph_hasDerivAt k)

#print axioms graph_integral
#print axioms core_iff
#print axioms graph_U
#print axioms graph_unique
end ADM.Quantum.HalfFock.Dilation
