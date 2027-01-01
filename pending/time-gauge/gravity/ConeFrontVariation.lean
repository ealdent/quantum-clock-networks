import ConeFrontBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! # Variation after subtracting the direct characteristic signal -/
noncomputable section
namespace ADM.Cone.KG.Front
open Set
open scoped Interval
set_option maxHeartbeats 1000000

variable {a R C G M L : ℝ} {P w : Field} {g h : ℝ → ℂ}

private theorem component {u q r : ℂ} (e : ℂ) (hq : ‖q‖ ≤ C*G) (hr : ‖r‖ ≤ M*G*R) :
    ‖u + e*q - r - u‖ ≤ (‖e‖*C+M*R)*G ∧
    ‖u - e*q - r - u‖ ≤ (‖e‖*C+M*R)*G := by
  have hi : ‖e*q‖ + ‖r‖ ≤ (‖e‖*C+M*R)*G := by
    rw [norm_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hq (norm_nonneg e)) hr).trans_eq (by ring)
  rw [show u + e*q - r - u = e*q - r by ring,
      show u - e*q - r - u = -(e*q + r) by ring, norm_neg]
  exact ⟨(norm_sub_le _ _).trans hi, (norm_add_le _ _).trans hi⟩

private theorem variation (hw : ContDiff ℝ 2 w) (hg : ContDiff ℝ 2 g)
    (h : ∀ x ∈ Icc a (a+R), ∀ y ∈ Icc a (a+R),
      ‖dt w (x,y) - deriv g x / 2‖ ≤ L ∧ ‖dx w (x,y) - deriv g y / 2‖ ≤ L)
    {t z : ℝ} (ht : t ∈ Icc a (a+R)) (hz : z ∈ Icc a (a+R)) :
    ‖(w (t,z) - g t/2) - (w (a,z) - g a/2)‖ ≤ L * (t-a) ∧
    ‖(w (z,t) - g t/2) - (w (z,a) - g a/2)‖ ≤ L * (t-a) := by
  have hd (x : ℝ) := ((hg.differentiable (by norm_num) x).hasDerivAt).div_const 2
  constructor
  · exact norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun r => w (r,z) - g r / 2) (f' := fun r => dt w (r,z) - deriv g r / 2)
      (fun r _ => ((has_dt hw r z).sub (hd r)).hasDerivWithinAt)
      (fun r hr => (h r (Ico_subset_Icc_self hr) z hz).1) t ht
  · exact norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun r => w (z,r) - g r / 2) (f' := fun r => dx w (z,r) - deriv g r / 2)
      (fun r _ => ((has_dx hw z r).sub (hd r)).hasDerivWithinAt)
      (fun r hr => (h z hz r (Ico_subset_Icc_self hr)).2) t ht

/-- The slope estimate contains no derivative of the initial profile.
It remains useful for arbitrarily flat or oscillating edges. -/
theorem relative_variation (v : ℝ) (hp : ContDiff ℝ 1 P)
    (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 1 h) (hR : 0 ≤ R) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a G : ℝ), 0 ≤ G → Bound a (a+R) M P →
      (∀ t ∈ Icc a (a+R), ‖g t‖ ≤ G) → (∀ t ∈ Icc a (a+R), ‖h t‖ ≤ C*G) →
      ∀ t ∈ Icc a (a+R), ∀ z ∈ Icc a (a+R),
      let w := series P (data v g h)
      ‖(w (t,z) - g t/2) - (w (a,z) - g a/2)‖ ≤ K*G*(t-a) ∧
      ‖(w (z,t) - g t/2) - (w (z,a) - g a/2)‖ ≤ K*G*(t-a) := by
  let A : ℂ := 1 / (2*(v:ℂ))
  obtain ⟨k,hk,hm⟩ := relative_bound R (1 + ‖A‖ * C * R) hM
  refine ⟨‖A‖ * C + M*k*R + 1, by positivity, ?_⟩
  intro a G hG hpM hgG hhG t ht z hz
  have hd := data_bound v hC hG hgG hhG
  rw [add_sub_cancel_left] at hd
  have hw := hm a G P _ hG hpM hd
  have hb : Bound a (a+R) (M*k*G) (P * series P (data v g h)) := by
    intro x hx y hy
    rw [Pi.mul_apply, norm_mul, mul_assoc M]
    exact mul_le_mul (hpM x hx y hy) (hw x hx y hy) (norm_nonneg _) hM
  refine variation (series_c2 v hp hg hh) hg ?_ ht hz
  intro x hx y hy
  have he := edges (by positivity) hb hx hy
  rw [add_sub_cancel_left] at he
  rw [series_dt v hp hg hh, series_dx v hp hg hh, data_dt v hg hh, data_dx v hg hh]
  have hs := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (a := ‖A‖*C+M*k*R) (show (0:ℝ) ≤ 1 by norm_num)) hG
  exact ⟨((component (u := deriv g x / 2) A (hhG x hx) he.1).1).trans hs,
    ((component (u := deriv g y / 2) A (hhG y hy) he.2).2).trans hs⟩

#print axioms relative_variation
end ADM.Cone.KG.Front
