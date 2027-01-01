import Blur

/- **Something bounded that can go around a slit is a number.** Weights that average over several instants at once. Every instant of the weight stays away from one stretch of time. Seen from a complex point, each instant is a pole on a line, and the stretch leaves a gap in this line. If what is seen on the right side can be continued across the line, then it does not depend on the point. -/
namespace Slit
open MeasureTheory Filter Topology Metric Set Ends Blur

/-- What an instant `t` adds as seen from the point `y`. -/
noncomputable def kern (y : ℂ) (t : ℝ) : ℂ := (y - 1 + t * Complex.I)⁻¹

theorem kern_measurable (y : ℂ) : Measurable (kern y) := by unfold kern; fun_prop

theorem kern_small {y : ℂ} {d : ℝ} (d0 : 0 < d) (h : d ≤ |y.re - 1|) (t : ℝ) : ‖kern y t‖ ≤ d⁻¹ := by
  rw [kern, norm_inv]
  refine inv_anti₀ d0 (h.trans ?_)
  have := Ends.far (y - 1) t
  rwa [Complex.sub_re, Complex.one_re] at this

/-- The points off the line, and the gap. -/
def open_ (p q : ℝ) : Set ℂ := {y | y.re ≠ 1 ∨ -y.im ∈ Ioo p q}

/-- Around each of these points there is room. -/
theorem room {p q : ℝ} {y : ℂ} (hy : y ∈ open_ p q) : ∃ r > 0, ∀ w ∈ ball y r, ∀ t ∉ Ioo p q, r ≤ ‖w - 1 + t * Complex.I‖ := by
  have key : ∀ r > 0, (∀ t ∉ Ioo p q, 2 * r ≤ ‖y - 1 + t * Complex.I‖) → ∃ r > 0, ∀ w ∈ ball y r, ∀ t ∉ Ioo p q, r ≤ ‖w - 1 + t * Complex.I‖ := fun r r0 h => ⟨r, r0, fun w hw t ht => by
    have h1 := h t ht
    rw [mem_ball, dist_eq_norm] at hw
    have : ‖y - 1 + t * Complex.I‖ ≤ ‖w - 1 + t * Complex.I‖ + ‖w - y‖ := by
      rw [show y - 1 + t * Complex.I = (w - 1 + t * Complex.I) - (w - y) by ring]
      exact norm_sub_le _ _
    linarith⟩
  rcases hy with h | h
  · have pos : 0 < |y.re - 1| := abs_pos.mpr (sub_ne_zero.mpr h)
    refine key (|y.re - 1| / 2) (by positivity) fun t _ => ?_
    have := Ends.far (y - 1) t
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  · refine key (min (-y.im - p) (q + y.im) / 2) (half_pos (lt_min (by linarith [h.1]) (by linarith [h.2]))) fun t ht => ?_
    have im := Complex.abs_im_le_norm (y - 1 + t * Complex.I)
    have e : (y - 1 + t * Complex.I).im = y.im + t := by simp
    rw [e] at im
    refine le_trans ?_ im
    rw [mul_div_cancel₀ _ two_ne_zero]
    by_cases ta : t ≤ p
    · exact (min_le_left _ _).trans (by rw [abs_of_neg (by linarith [h.1])]; linarith)
    · have : q ≤ t := not_lt.mp fun tb => ht ⟨not_le.mp ta, tb⟩
      exact (min_le_right _ _).trans (by linarith [le_abs_self (y.im + t)])

/-- **Around the slit.** A function `P` that is smooth off the line and in the gap, and one, `F`, that is smooth to the right of `1/2`, agree far to the right. Both are bounded. Then `P` is constant there, with the value that it has at infinity. -/
theorem around {p q : ℝ} (pq : p < q) {P F : ℂ → ℂ} {C L : ℝ} {l : ℂ} (hP : ∀ y ∈ open_ p q, DifferentiableAt ℂ P y) (bP : ∀ y : ℂ, 1 / 4 ≤ |y.re - 1| → ‖P y‖ ≤ C)
    (hF : DifferentiableOn ℂ F far) (bF : ∀ y : ℂ, 3 / 4 ≤ y.re → ‖F y‖ ≤ C) (e : ∀ y : ℂ, L < y.re → F y = P y) (lim : Tendsto (fun r : ℝ => P r) atTop (𝓝 l)) {y : ℂ} (hy : L < y.re) : P y = l := by
  have beyond : ∀ y : ℂ, 1 < y.re → F y = P y := fun y hy => unique (c := 1) (d := L) (hF.mono fun w (hw : 1 < w.re) => show 1 / 2 < w.re by linarith) (fun w (hw : 1 < w.re) => (hP w (Or.inl hw.ne')).differentiableWithinAt) e hy
  let m : ℝ := -(p + q) / 2
  have mem : -m ∈ Ioo p q := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  have re : Continuous Complex.re := Complex.continuous_re
  have im : Continuous fun z : ℂ => -z.im := Complex.continuous_im.neg
  -- in the gap
  let W : Set ℂ := {z | 1 / 2 < z.re} ∩ {z | -z.im ∈ Ioo p q}
  have Wo : IsOpen W := (isOpen_lt continuous_const re).inter (isOpen_Ioo.preimage im)
  have Wc : Convex ℝ W := (convex_halfSpace_re_gt _).inter (by
    rw [show {z : ℂ | -z.im ∈ Ioo p q} = {z | -q < z.im} ∩ {z | z.im < -p} from Set.ext fun z => ⟨fun h => ⟨show -q < z.im by linarith [h.2], show z.im < -p by linarith [h.1]⟩, fun h => ⟨by linarith [show z.im < -p from h.2], by linarith [show -q < z.im from h.1]⟩⟩]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have inW : ∀ z ∈ W, F z = P z := by
    refine ((hF.mono fun w hw => hw.1).analyticOnNhd Wo).eqOn_of_preconnected_of_eventuallyEq ((show DifferentiableOn ℂ P W from fun w hw => (hP w (Or.inr hw.2)).differentiableWithinAt).analyticOnNhd Wo) Wc.isPreconnected (z₀ := ⟨2, m⟩) ⟨show (1 / 2 : ℝ) < 2 by norm_num, mem⟩ ?_
    filter_upwards [(isOpen_lt continuous_const re).mem_nhds (show (1 : ℝ) < (⟨2, m⟩ : ℂ).re by norm_num)] with w hw
    exact beyond w hw
  -- to the left of the line
  let B : Set ℂ := {z | 1 / 2 < z.re} ∩ {z | z.re < 1}
  have Bo : IsOpen B := (isOpen_lt continuous_const re).inter (isOpen_lt re continuous_const)
  have Bc : Convex ℝ B := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have inB : ∀ z ∈ B, F z = P z := by
    refine ((hF.mono fun w hw => hw.1).analyticOnNhd Bo).eqOn_of_preconnected_of_eventuallyEq ((show DifferentiableOn ℂ P B from fun w hw => (hP w (Or.inl (ne_of_lt hw.2))).differentiableWithinAt).analyticOnNhd Bo) Bc.isPreconnected (z₀ := ⟨3 / 4, m⟩) ⟨show (1 / 2 : ℝ) < 3 / 4 by norm_num, show (3 / 4 : ℝ) < 1 by norm_num⟩ ?_
    filter_upwards [Wo.mem_nhds (show (⟨3 / 4, m⟩ : ℂ) ∈ W from ⟨show (1 / 2 : ℝ) < 3 / 4 by norm_num, mem⟩)] with w hw
    exact inW w hw
  -- the function on the whole plane
  let E : ℂ → ℂ := fun z => if 1 / 2 < z.re then F z else P z
  have Es : Differentiable ℂ E := fun z => by
    by_cases h : 1 / 2 < z.re
    · refine ((hF z h).differentiableAt (far_open.mem_nhds h)).congr_of_eventuallyEq ?_
      filter_upwards [far_open.mem_nhds h] with w hw
      exact if_pos hw
    · have h1 : z.re < 1 := by linarith [not_lt.mp h]
      refine (hP z (Or.inl h1.ne)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt re continuous_const).mem_nhds h1] with w hw
      by_cases k : 1 / 2 < w.re
      · exact (if_pos k).trans (inB w ⟨k, hw⟩)
      · exact if_neg k
  have Eb : ∀ z, ‖E z‖ ≤ C := fun z => by
    by_cases h : 1 / 2 < z.re
    · rw [show E z = F z from if_pos h]
      by_cases k : 3 / 4 ≤ z.re
      · exact bF z k
      · have k' := not_le.mp k
        rw [inB z ⟨h, show z.re < 1 by linarith⟩]
        exact bP z (by rw [abs_of_neg (by linarith)]; linarith)
    · rw [show E z = P z from if_neg h]
      exact bP z (by rw [abs_of_neg (by linarith)]; linarith)
  have flat : ∀ z w, E z = E w := Es.apply_eq_apply_of_bounded ((isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset (by rintro _ ⟨z, rfl⟩; simpa using Eb z))
  have val : ∀ z : ℂ, max L 1 < z.re → E z = P z := fun z hz => by
    have h1 : 1 < z.re := (le_max_right _ _).trans_lt hz
    exact (if_pos (show 1 / 2 < z.re by linarith)).trans (beyond z h1)
  have big : l = E 0 := by
    refine tendsto_nhds_unique (lim.congr' ?_) (tendsto_const_nhds (x := E 0))
    filter_upwards [eventually_gt_atTop (max L 1)] with r hr
    rw [← val r (by simpa using hr)]
    exact flat _ _
  rw [big, ← flat y 0]
  by_cases h : 1 / 2 < y.re
  · exact (e y hy).symm.trans (if_pos h).symm
  · exact (if_neg h).symm

#print axioms kern_measurable
#print axioms kern_small
#print axioms room
#print axioms around
end Slit
