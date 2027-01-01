import ConeEnergyMoving
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A scalar comparison estimate with an adjustable exponential rate -/
noncomputable section
namespace ADM.Cone.Energy
open MeasureTheory Set Filter KG
open scoped Interval Topology RealInnerProductSpace
set_option maxHeartbeats 840000

theorem compare_energy {E S : ℝ → ℝ} {V δ : ℝ}
    (hV : 1 ≤ V) (hδ : 0 < δ) (hE : Differentiable ℝ E) (hS : Continuous S)
    (hpos : ∀ t ∈ Icc 1 V, 0 ≤ S t)
    (h : ∀ t ∈ Icc 1 V, deriv E t ≤ δ * E t + δ⁻¹ * S t) :
    E V ≤ Real.exp (δ*(V-1)) * (E 1 + δ⁻¹ * ∫ t in (1:ℝ)..V, S t) := by
  let J t := Real.exp (δ*(1-t)) * E t - δ⁻¹ * (∫ s in (1:ℝ)..t, S s)
  let D t := Real.exp (δ*(1-t)) * (deriv E t - δ * E t) - δ⁻¹ * S t
  have hd (t : ℝ) : HasDerivAt J (D t) t := by
    have h1 := ((((hasDerivAt_id' t).const_sub 1).const_mul δ).exp.mul (hE t).hasDerivAt)
    have h2 := (hS.integral_hasStrictDerivAt 1 t).hasDerivAt.const_mul δ⁻¹
    convert h1.sub h2 using 1
    unfold D
    ring
  have hnon (t : ℝ) (ht : t ∈ Icc 1 V) : D t ≤ 0 := by
    have he : Real.exp (δ*(1-t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr ht.1))
    have hp := hpos t ht
    apply sub_nonpos.mpr
    exact (mul_le_mul_of_nonneg_left (show deriv E t - δ * E t ≤ δ⁻¹ * S t by
      linarith only [h t ht]) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_left (by positivity) he)
  have ha : AntitoneOn J (Icc 1 V) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 1 V)
      (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).continuousOn
      (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => hnon t (interior_subset ht))
  have q := ha (left_mem_Icc.mpr hV) (right_mem_Icc.mpr hV) hV
  dsimp only [J] at q
  rw [sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, mul_zero,
    sub_zero, show δ*(1-V) = -(δ*(V-1)) by ring, Real.exp_neg] at q
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp (by linarith only [q])

theorem moving_cont {f : Scalar} {a b : ℝ → ℝ} (hf : Continuous f)
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => ∫ x in a t..b t, f (t,x)) := by
  have d (w : ℝ → ℝ) (hw : Continuous w) :
      Continuous (fun t => ∫ x in (0:ℝ)..w t, f (t,x)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun t x => f (t,x)) hf hw
  refine (d b hb |>.sub (d a ha)).congr (fun t => ?_)
  have h : Continuous (fun x => f (t,x)) := hf.comp (continuous_const.prodMk continuous_id)
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 (a t)) (h.intervalIntegrable (a t) (b t))).symm

#print axioms compare_energy
#print axioms moving_cont
end ADM.Cone.Energy
