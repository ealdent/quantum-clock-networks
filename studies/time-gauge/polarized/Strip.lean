import Ends

/- **Around two slits.** The poles of a function lie on two lines, one to the right and one to the left, and both lines have a gap at the same height. If the function can be continued across the line on the right, and also across the line on the left, then it is a number. -/
namespace Strip
open Filter Topology Metric Set Ends

/-- The points farther than `η` from both lines, and the gap. -/
def holes (η p q : ℝ) : Set ℂ := {y | 1 + η < |y.re| ∨ |y.re| < 1 - η ∨ -y.im ∈ Ioo p q}

theorem holes_neg {η p q : ℝ} {y : ℂ} (h : y ∈ holes η (-q) (-p)) : -y ∈ holes η p q := by
  rcases h with h | h | h
  · exact Or.inl (by rwa [Complex.neg_re, abs_neg])
  · exact Or.inr (Or.inl (by rwa [Complex.neg_re, abs_neg]))
  · exact Or.inr (Or.inr ⟨by rw [Complex.neg_im]; linarith [h.2], by rw [Complex.neg_im]; linarith [h.1]⟩)

/-- **Across one line.** Two functions that agree far to the right also agree between the lines, if both can be continued through the gap. -/
theorem across {η p q : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 8) (pq : p < q) {P F : ℂ → ℂ} {L : ℝ} (hP : ∀ y ∈ holes η p q, DifferentiableAt ℂ P y) (hF : DifferentiableOn ℂ F {y | 1 - 3 * η < y.re}) (e : ∀ y : ℂ, L < y.re → F y = P y)
    {z : ℂ} (h1 : 1 - 3 * η < z.re) (h2 : z.re < 1 - η) : F z = P z := by
  have re : Continuous Complex.re := Complex.continuous_re
  have im : Continuous fun z : ℂ => -z.im := Complex.continuous_im.neg
  have beyond : ∀ y : ℂ, 1 + η < y.re → F y = P y := fun y hy => unique (c := 1 + η) (d := L) (hF.mono fun w (hw : 1 + η < w.re) => show 1 - 3 * η < w.re by linarith)
    (fun w (hw : 1 + η < w.re) => (hP w (Or.inl (hw.trans_le (le_abs_self _)))).differentiableWithinAt) e hy
  let m : ℝ := -(p + q) / 2
  have mem : -m ∈ Ioo p q := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
  let W : Set ℂ := {z | 1 - 3 * η < z.re} ∩ {z | -z.im ∈ Ioo p q}
  have Wo : IsOpen W := (isOpen_lt continuous_const re).inter (isOpen_Ioo.preimage im)
  have Wc : Convex ℝ W := (convex_halfSpace_re_gt _).inter (by
    rw [show {z : ℂ | -z.im ∈ Ioo p q} = {z | -q < z.im} ∩ {z | z.im < -p} from Set.ext fun z => ⟨fun h => ⟨show -q < z.im by linarith [h.2], show z.im < -p by linarith [h.1]⟩, fun h => ⟨by linarith [show z.im < -p from h.2], by linarith [show -q < z.im from h.1]⟩⟩]
    exact (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have inW : ∀ z ∈ W, F z = P z := by
    refine ((hF.mono fun w hw => hw.1).analyticOnNhd Wo).eqOn_of_preconnected_of_eventuallyEq ((show DifferentiableOn ℂ P W from fun w hw => (hP w (Or.inr (Or.inr hw.2))).differentiableWithinAt).analyticOnNhd Wo) Wc.isPreconnected (z₀ := ⟨2, m⟩) ⟨show (1 - 3 * η : ℝ) < 2 by linarith, mem⟩ ?_
    filter_upwards [(isOpen_lt continuous_const re).mem_nhds (show (1 + η : ℝ) < (2 : ℝ) by linarith)] with w hw
    exact beyond w hw
  let B : Set ℂ := {z | 1 - 3 * η < z.re} ∩ {z | z.re < 1 - η}
  have Bo : IsOpen B := (isOpen_lt continuous_const re).inter (isOpen_lt re continuous_const)
  have Bc : Convex ℝ B := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
  have BP : DifferentiableOn ℂ P B := fun w hw => (hP w (Or.inr (Or.inl (abs_lt.mpr ⟨by linarith [show 1 - 3 * η < w.re from hw.1], hw.2⟩)))).differentiableWithinAt
  refine ((hF.mono fun w hw => hw.1).analyticOnNhd Bo).eqOn_of_preconnected_of_eventuallyEq (BP.analyticOnNhd Bo) Bc.isPreconnected (z₀ := ⟨1 - 2 * η, m⟩) ⟨show (1 - 3 * η : ℝ) < 1 - 2 * η by linarith, show (1 - 2 * η : ℝ) < 1 - η by linarith⟩ ?_ ⟨h1, h2⟩
  filter_upwards [Wo.mem_nhds (show (⟨1 - 2 * η, m⟩ : ℂ) ∈ W from ⟨show (1 - 3 * η : ℝ) < 1 - 2 * η by linarith, mem⟩)] with w hw
  exact inW w hw

/-- **Around both slits.** `P` is smooth away from the lines and in the gap. `F` continues it on the right and `F'` on the left. All are bounded where they are used. Then `F` is a number. -/
theorem around {η p q : ℝ} (η0 : 0 < η) (η1 : η ≤ 1 / 8) (pq : p < q) {P F F' : ℂ → ℂ} {C L : ℝ} (hP : ∀ y ∈ holes η p q, DifferentiableAt ℂ P y) (bP : ∀ y : ℂ, |y.re| ≤ 1 - 2 * η → ‖P y‖ ≤ C)
    (hF : DifferentiableOn ℂ F {y | 1 - 3 * η < y.re}) (bF : ∀ y : ℂ, 1 - 2 * η ≤ y.re → ‖F y‖ ≤ C) (e : ∀ y : ℂ, L < y.re → F y = P y)
    (hF' : DifferentiableOn ℂ F' {y | 1 - 3 * η < y.re}) (bF' : ∀ y : ℂ, 1 - 2 * η ≤ y.re → ‖F' y‖ ≤ C) (e' : ∀ y : ℂ, L < y.re → F' y = P (-y)) {y z : ℂ} (hy : 1 - 3 * η < y.re) (hz : 1 - 3 * η < z.re) : F y = F z := by
  have re : Continuous Complex.re := Complex.continuous_re
  have right : ∀ z : ℂ, 1 - 3 * η < z.re → z.re < 1 - η → F z = P z := fun z h1 h2 => across η0 η1 pq hP hF e h1 h2
  have left : ∀ z : ℂ, 1 - 3 * η < z.re → z.re < 1 - η → F' z = P (-z) := fun z h1 h2 =>
    across (p := -q) (q := -p) η0 η1 (by linarith) (P := fun y => P (-y)) (fun y hy => (hP (-y) (holes_neg hy)).comp y differentiableAt_id.neg) hF' e' h1 h2
  let E : ℂ → ℂ := fun z => if 1 - 3 * η < z.re then F z else if z.re < -(1 - 3 * η) then F' (-z) else P z
  have mid : ∀ z : ℂ, |z.re| < 1 - η → E z = P z := fun z h => by
    obtain ⟨h1, h2⟩ := abs_lt.mp h
    by_cases a : 1 - 3 * η < z.re
    · exact (if_pos a).trans (right z a h2)
    · refine (if_neg a).trans ?_
      by_cases b : z.re < -(1 - 3 * η)
      · refine (if_pos b).trans ?_
        rw [left (-z) (by rw [Complex.neg_re]; linarith) (by rw [Complex.neg_re]; linarith), neg_neg]
      · exact if_neg b
  have Es : Differentiable ℂ E := fun z => by
    by_cases a : 1 - 3 * η < z.re
    · refine ((hF z a).differentiableAt ((isOpen_lt continuous_const re).mem_nhds a)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const re).mem_nhds a] with w hw
      exact if_pos hw
    · by_cases b : z.re < -(1 - 3 * η)
      · have h : 1 - 3 * η < (-z).re := by rw [Complex.neg_re]; linarith
        refine (((hF' (-z) h).differentiableAt ((isOpen_lt continuous_const re).mem_nhds h)).comp z differentiableAt_id.neg).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt re continuous_const).mem_nhds b] with w hw
        have hw' : w.re < -(1 - 3 * η) := hw
        exact (if_neg (by linarith)).trans (if_pos hw')
      · have h : |z.re| < 1 - η := abs_lt.mpr ⟨by linarith [not_lt.mp b], by linarith [not_lt.mp a]⟩
        refine (hP z (Or.inr (Or.inl h))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt re.abs continuous_const).mem_nhds h] with w hw
        exact mid w hw
  have Eb : ∀ z, ‖E z‖ ≤ C := fun z => by
    by_cases h : |z.re| ≤ 1 - 2 * η
    · rw [mid z (by linarith)]
      exact bP z h
    · rcases lt_abs.mp (not_le.mp h) with a | b
      · rw [show E z = F z from if_pos (by linarith)]
        exact bF z a.le
      · rw [show E z = F' (-z) from (if_neg (by linarith)).trans (if_pos (by linarith))]
        exact bF' _ (by rw [Complex.neg_re]; exact b.le)
  have flat : ∀ z w, E z = E w := Es.apply_eq_apply_of_bounded ((isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset (by rintro _ ⟨z, rfl⟩; simpa using Eb z))
  exact (if_pos hy).symm.trans ((flat y z).trans (if_pos hz))

#print axioms holes_neg
#print axioms across
#print axioms around
end Strip
