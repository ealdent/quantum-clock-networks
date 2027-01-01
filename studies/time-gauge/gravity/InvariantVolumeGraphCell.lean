import ADMLocalMetric
import SplitTranslation

/-! # Pointwise control by a single integrated local expression

Integrate the derivative of t f(t) on a periodic coordinate. Iterating
the resulting bound along the three axes controls every point by the
same normalized integral, even for a spike of arbitrarily small support.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation.Sampling
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

namespace Cell

private abbrev period := 2 * Real.pi

private def mean (i : I) (F : Point → ℝ) (x : Point) : ℝ :=
  (∫ t in (0:ℝ)..period, F (x + t • axis i)) / period

private theorem cont (i : I) {F : Point → ℝ} (h : Continuous F) :
    Continuous (mean i F) :=
  (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t => F (x+t • axis i)) (by unfold Function.uncurry; fun_prop)
    (0:ℝ) period).div_const _

private theorem mono (i : I) {F G : Point → ℝ} (hf : Continuous F) (hg : Continuous G)
    (he : ∀ x, F x ≤ G x) (x : Point) : mean i F x ≤ mean i G x := by
  apply div_le_div_of_nonneg_right _ Real.two_pi_pos.le
  apply intervalIntegral.integral_mono_on Real.two_pi_pos.le
    ((show Continuous (fun t : ℝ => F (x+t • axis i)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => G (x+t • axis i)) by fun_prop).intervalIntegrable _ _)
  exact fun _ _ => he _

private def control (i : I) (a : L) : L :=
  1 + a^2 + period • (1+(region.space.d i a)^2)

private def atConfig (z : Q) (a : L) (x : Point) : ℝ := eval x (region.read z a)

private theorem regular (z : Q) (a : L) : Continuous (atConfig z a) :=
  (smooth _).continuous

private theorem estimate (i : I) (z : Q) (a : L) (x : Point) :
    atConfig z a x ≤ mean i (atConfig z (control i a)) x := by
  let f := fun t : ℝ => atConfig z a (x+t • axis i)
  let d := fun t : ℝ => atConfig z (region.space.d i a) (x+t • axis i)
  have hf : Continuous f := (regular z a).comp (by fun_prop : Continuous (fun t : ℝ => x+t • axis i))
  have hd : Continuous d :=
    (regular z _).comp (by fun_prop : Continuous (fun t : ℝ => x+t • axis i))
  have hder (t : ℝ) : HasDerivAt (fun t => t*f t) (f t + t*d t) t := by
    have h : HasDerivAt f (d t) t := by
      unfold d atConfig
      rw [Region.read_space]
      exact hasDerivAt_axis _ _ _ _
    simpa only [one_mul,id_eq] using (hasDerivAt_id' t).mul h
  have hi := (hf.add (continuous_id.mul hd)).intervalIntegrable (μ := volume) 0 period
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hi
  have he : f period = atConfig z a x := periodic (region.read z a) i x
  rw [he,zero_mul,sub_zero,mul_comm] at h
  rw [mean,le_div_iff₀ Real.two_pi_pos,← h]
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hi
    (((regular z _).comp
      (by fun_prop : Continuous (fun t : ℝ => x+t • axis i))).intervalIntegrable _ _) ?_
  intro t ht
  have hl (r : ℝ) : r ≤ 1+r^2 := by nlinarith [sq_nonneg (r-1)]
  have hb := (mul_le_mul_of_nonneg_left (hl (d t)) ht.1).trans
    (mul_le_mul_of_nonneg_right ht.2 (by positivity))
  have e := add_le_add (hl (f t)) hb
  simp only [atConfig,control,map_add,map_one,map_pow,map_smul,smul_eq_mul]
  exact e

private theorem three (f : R) (x : Point) :
    mean 0 (mean 1 (mean 2 (fun y => eval y f))) x = avg f := by
  have he (a b c : ℝ) : x + a • axis 0 + b • axis 1 + c • axis 2 = ![a,b,c]+x := by
    funext i
    fin_cases i <;> simp [axis,add_comm]
  rw [← avg_translate x f,avg_apply]
  simp only [mean,he,eval_translate,intervalIntegral.integral_div]
  ring

def majorant (a : L) := control 2 (control 1 (control 0 a))

theorem point_le (a : L) (z : Q) (x : Point) :
    eval x (region.read z a) ≤ avg (region.read z (majorant a)) := by
  rw [← three _ x]
  exact (estimate 0 z a x).trans
    (mono 0 (regular _ _) (cont 1 (cont 2 (regular _ _)))
      (fun y => (estimate 1 z _ y).trans
        (mono 1 (regular _ _) (cont 2 (regular _ _)) (estimate 2 z _) y)) x)

#print axioms point_le
end Cell
end ADM.Quantum.HJ.Oscillation.Sampling
