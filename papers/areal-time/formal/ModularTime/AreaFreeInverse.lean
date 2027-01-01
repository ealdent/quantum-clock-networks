import ModularTime.AreaFreeOutcomes

/-! Invert a continuously increasing travel time on the full real
line. The uniform lower slope gives an explicit inverse bound. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set
set_option maxHeartbeats 1600000

variable {H h : ℝ → ℝ}

theorem inverse_path (hz : H 0 = 0) (hd : ∀ x, HasDerivAt H (h x) x)
    (hl : ∀ x, 1/2 ≤ h x) :
    ∃ G : ℝ → ℝ, G 0 = 0 ∧ (∀ x ≥ 0, 0 ≤ G x) ∧ ∀ x, HasDerivAt G (h (G x))⁻¹ x := by
  have hc := continuous_iff_continuousAt.mpr (show ∀ x, ContinuousAt H x from
    fun x => (hd x).continuousAt)
  have hi {x y : ℝ} (hxy : x ≤ y) : y-x ≤ 2*(H y-H x) := by
    rcases hxy.eq_or_lt with rfl|hxy
    · simp
    obtain ⟨z,_,he⟩ := exists_hasDerivAt_eq_slope H h hxy hc.continuousOn (fun t _ => hd t)
    have hm := (eq_div_iff (sub_pos.mpr hxy).ne').mp he
    linarith only [hm,mul_le_mul_of_nonneg_right (hl z) (sub_nonneg.mpr hxy.le)]
  have hh (x y : ℝ) : |x-y| ≤ 2*|H x-H y| := by
    rcases le_total x y with h|h
    · rw [abs_sub_comm x]
      exact (abs_of_nonneg (sub_nonneg.mpr h)).le.trans ((hi h).trans
        (by linarith only [neg_le_abs (H x-H y)]))
    exact (abs_of_nonneg (sub_nonneg.mpr h)).le.trans ((hi h).trans
      (by linarith only [le_abs_self (H x-H y)]))
  have hs : Function.Surjective H := by
    intro y
    have hy : 0 ≤ 2*|y| := by positivity
    have h' : y ∈ Icc (H (-(2*|y|))) (H (2*|y|)) := by
      constructor
      · linarith only [hi (neg_nonpos.mpr hy),hz,neg_le_abs y]
      linarith only [hi hy,hz,le_abs_self y]
    obtain ⟨x,_,he⟩ := intermediate_value_Icc ((neg_nonpos.mpr hy).trans hy) hc.continuousOn h'
    exact ⟨x,he⟩
  let G := Function.surjInv hs
  have hg (x : ℝ) : H (G x) = x := Function.surjInv_eq hs x
  have hj (x y : ℝ) : dist (G x) (G y) ≤ 2*dist x y := by
    have h := hh (G x) (G y)
    rwa [hg,hg,← Real.dist_eq,← Real.dist_eq] at h
  refine ⟨G,?_,?_,?_⟩
  · have h := hh (G 0) 0
    simpa [hg,hz] using h
  · intro x hx
    by_contra! h
    linarith only [h,hi h.le,hg x,hz,hx]
  intro x
  have cg : ContinuousAt G x := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε/2,by positivity,?_⟩
    intro y hy
    linarith only [hj y x,hy]
  exact HasDerivAt.of_local_left_inverse cg (hd (G x)) (by linarith only [hl (G x)])
    (Filter.Eventually.of_forall hg)

end ModularTime.Gowdy.Window
