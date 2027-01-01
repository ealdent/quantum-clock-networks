import EinsteinConeSeries
import TensorCubicProjection

/-! # A summable majorant allowing arbitrarily unbalanced triangles

Remove the largest frequency. The other two momenta determine its
wavevector, leaving only a finite choice of polarization. This gives
the threshold r > 3 for the weight 1 / (S^r x y z).
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open Filter Flow.DeSitter.Torus
open Real
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 850000
variable {r : ℝ}

private theorem omit_max {x y z : ℝ} (hr : 3 < r)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ha : x ≤ z) (hb : y ≤ z) :
    1 / ((x+y+z)^r * (x*y*z)) ≤ x^(-((r+3)/2)) * y^(-((r+3)/2)) := by
  rw [rpow_neg hx.le,rpow_neg hy.le,← mul_inv,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  let d := (r+1)/2
  have hd : 0 < d := by unfold d; linarith
  have dx := rpow_le_rpow hx.le ha hd.le
  have dy := rpow_le_rpow hy.le hb hd.le
  have dz := rpow_le_rpow hz.le (show z ≤ x+y+z by linarith) (show 0 ≤ r by linarith)
  rw [show (r+3)/2 = d+1 by unfold d; ring,rpow_add_one hx.ne',rpow_add_one hy.ne']
  calc
    x ^ d * x * (y ^ d * y) = x ^ d * y ^ d * (x*y) := by ring
    _ ≤ z ^ d * z ^ d * (x*y) := mul_le_mul_of_nonneg_right
      (mul_le_mul dx dy (by positivity) (by positivity)) (by positivity)
    _ = z ^ r * (x*y*z) := by
      rw [← rpow_add hz,show d+d = r+1 by unfold d; ring,rpow_add_one hz.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right dz (by positivity)

private theorem triple_bound {x y z : ℝ} (hr : 3 < r)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    1 / ((x+y+z)^r * (x*y*z)) ≤
      x^(-((r+3)/2)) * y^(-((r+3)/2)) +
      x^(-((r+3)/2)) * z^(-((r+3)/2)) +
      y^(-((r+3)/2)) * z^(-((r+3)/2)) := by
  have low : 0 ≤ x^(-((r+3)/2)) * y^(-((r+3)/2)) := by positivity
  have mid : 0 ≤ x^(-((r+3)/2)) * z^(-((r+3)/2)) := by positivity
  have high : 0 ≤ y^(-((r+3)/2)) * z^(-((r+3)/2)) := by positivity
  rcases le_total (max x y) z with h | h
  · exact (omit_max hr hx hy hz (max_le_iff.mp h).1 (max_le_iff.mp h).2).trans
      ((le_add_of_nonneg_right mid).trans (le_add_of_nonneg_right high))
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy] at h
    rw [add_right_comm x y z,mul_right_comm x y z]
    exact (omit_max hr hx hz hy hxy h).trans
      ((le_add_of_nonneg_left low).trans (le_add_of_nonneg_right high))
  · rw [max_eq_left hyx] at h
    rw [add_comm x y,add_right_comm y x z,mul_comm x y,mul_right_comm y x z]
    exact (omit_max hr hy hz hx hyx h).trans (le_add_of_nonneg_left (add_nonneg low mid))

variable (e : Catalog)

private def keyAD (g : Ordered e) : (Site × Site) × Fin 2 :=
  ((g.val.a,g.val.d),g.val.b.2)

private def keyBD (g : Ordered e) : (Site × Site) × Fin 2 :=
  ((g.val.b,g.val.d),g.val.a.2)

private theorem injectiveAD : Function.Injective (keyAD e) := by
  intro g h he
  have ha : g.val.a = h.val.a := congrArg (fun z => z.1.1) he
  have hd : g.val.d = h.val.d := congrArg (fun z => z.1.2) he
  have hb : g.val.b.2 = h.val.b.2 := congrArg (fun z => z.2) he
  refine Burst.ordered_ext e ha (Prod.ext (Subtype.ext ?_) hb) hd
  apply add_left_cancel (a := g.val.a.1.val)
  rw [g.val.sum,ha,h.val.sum,hd]

private theorem injectiveBD : Function.Injective (keyBD e) := by
  intro g h he
  have hb : g.val.b = h.val.b := congrArg (fun z => z.1.1) he
  have hd : g.val.d = h.val.d := congrArg (fun z => z.1.2) he
  have ha : g.val.a.2 = h.val.a.2 := congrArg (fun z => z.2) he
  refine Burst.ordered_ext e (Prod.ext (Subtype.ext ?_) ha) hb hd
  apply add_right_cancel (b := g.val.b.1.val)
  rw [g.val.sum,hb,h.val.sum,hd]

/-- Every ordering of the sizes and every possible soft leg are covered. -/
theorem upper_rpow (hr : 3 < r) :
    Summable (fun g : Ordered e =>
      1 / ((frequencies g.val).sum ^ r * (frequencies g.val).prod)) := by
  have h := pair_sum (show 3 < (r+3)/2 by linarith)
  have h₁ := h.comp_injective (Burst.key_injective e)
  have h₂ := h.comp_injective (injectiveAD e)
  have h₃ := h.comp_injective (injectiveBD e)
  apply Summable.of_nonneg_of_le _ _ ((h₁.add h₂).add h₃)
  · intro g
    have := (frequencies g.val).positive
    let p := frequencies g.val
    exact div_nonneg zero_le_one (mul_nonneg (rpow_nonneg this.le _)
      (mul_nonneg (mul_nonneg p.hx.le p.hy.le) p.hz.le))
  · intro g
    exact triple_bound hr (siteK_pos g.val.a) (siteK_pos g.val.b) (siteK_pos g.val.d)

theorem upper :
    Summable (fun g : Ordered e =>
      1 / ((frequencies g.val).sum ^ 4 * (frequencies g.val).prod)) := by
  have hu := upper_rpow e (show (3:ℝ) < (↑(4:ℕ):ℝ) by norm_num)
  simpa only [rpow_natCast] using hu

#print axioms upper_rpow
#print axioms upper

end ADM.Quantum.HJ.TensorCubic.Shell
