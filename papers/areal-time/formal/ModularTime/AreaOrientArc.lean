import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import ModularTime.AreaOrientPlane

/-! Turning a quadratic speed-acceleration bound into a sharp Lipschitz
bound in the arcsine coordinate, including contact at the endpoints. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Orientation
open Real Set MeasureTheory Filter Topology Level
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {x y C D : ℝ} {v a : ℝ → ℝ}

theorem inside (hc : 0 < C) (h : (y/2)^2+x^2 ≤ C^2) : |x| ≤ C := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) hc.le (show 2 ≠ 0 by decide)).mp
  rw [sq_abs]
  linarith only [h,sq_nonneg (y/2)]

theorem open_bound (hp : 0 < D) (h : (y/2)^2+x^2 < D^2) :
    |1/√(1-(x/D)^2)*(y/D)| ≤ 2 := by
  have hl : (y/D)^2 < 4*(1-(x/D)^2) := by
    field_simp
    linarith only [h]
  have hh : 0 < 1-(x/D)^2 := by linarith only [hl,sq_nonneg (y/D)]
  rw [one_div,inv_mul_eq_div,abs_div,abs_of_pos (sqrt_pos.mpr hh),
      div_le_iff₀ (sqrt_pos.mpr hh)]
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (show 2 ≠ 0 by decide)).mp
  rw [sq_abs,mul_pow,sq_sqrt hh.le]
  linarith only [hl]

theorem lipschitz_above (hc : 0 < C) (hd : C < D)
    (hv : ∀ x, HasDerivAt v (a x) x)
    (h : ∀ x, (a x/2)^2+v x^2 ≤ C^2) (s t : ℝ) :
    |arcsin (v t/D)-arcsin (v s/D)| ≤ 2*|t-s| := by
  have hp := hc.trans hd
  let F := fun x => arcsin (v x/D)
  let G := fun x => 1/√(1-(v x/D)^2)*(a x/D)
  have hdv (x : ℝ) : HasDerivAt F (G x) x := by
    have hu : |v x/D| < 1 := by
      rw [abs_div,abs_of_pos hp,div_lt_one hp]
      exact (inside hc (h x)).trans_lt hd
    exact (hasDerivAt_arcsin (abs_lt.mp hu).1.ne' (abs_lt.mp hu).2.ne).comp
      x ((hv x).div_const D)
  have hb (x : ℝ) : ‖G x‖ ≤ 2 := by
    rw [norm_eq_abs]
    exact open_bound hp ((h x).trans_lt (pow_lt_pow_left₀ hd hc.le (by decide)))
  have hn := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hdv x).hasDerivWithinAt) (fun x _ => hb x) convex_univ
      (mem_univ s) (mem_univ t)
  simpa only [F,norm_eq_abs] using hn

theorem lipschitz (hc : 0 < C) (hv : ∀ x, HasDerivAt v (a x) x)
    (h : ∀ x, (a x/2)^2+v x^2 ≤ C^2) (s t : ℝ) :
    |arcsin (v t/C)-arcsin (v s/C)| ≤ 2*|t-s| := by
  have ht : ContinuousAt (fun D => |arcsin (v t/D)-arcsin (v s/D)|) C := by
    fun_prop (disch := exact hc.ne')
  apply le_of_tendsto (ht.continuousWithinAt (s := Ioi C) |>.tendsto)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact lipschitz_above hc hy hv h s t

end ModularTime.Gowdy.HistoryReader.Orientation
