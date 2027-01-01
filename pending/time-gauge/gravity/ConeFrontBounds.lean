import ConeDomain

/-! # Uniform bounds relative to the amplitude in a characteristic interval -/
noncomputable section
namespace ADM.Cone.KG.Front
open MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 850000

variable {a b M R G C : ℝ} {P D : Field} {g h : ℝ → ℂ}

theorem interval_length {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |x-y| ≤ b-a :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

theorem integral_bound (hC : 0 ≤ C) (hc : ∀ t ∈ Icc a b, ‖h t‖ ≤ C)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖∫ t in y..x, h t‖ ≤ C * (b-a) :=
  (intervalIntegral.norm_integral_le_of_norm_le_const (f := h)
    (fun t ht => hc t (uIcc_subset_Icc hy hx (Ioc_subset_Icc_self ht)))).trans
    (mul_le_mul_of_nonneg_left (interval_length hx hy) hC)

theorem data_bound (v : ℝ) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hg : ∀ t ∈ Icc a b, ‖g t‖ ≤ G) (hh : ∀ t ∈ Icc a b, ‖h t‖ ≤ C * G) :
    Bound a b ((1 + ‖1 / (2 * (v : ℂ))‖ * C * (b-a)) * G) (data v g h) := by
  intro x hx y hy
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
  have hs := (norm_add_le (g x) (g y)).trans (add_le_add (hg x hx) (hg y hy))
  have hi := integral_bound (mul_nonneg hC hG) hh hx hy
  calc
    _ ≤ (G+G)/2 + ‖1 / (2 * (v : ℂ))‖ * (C*G*(b-a)) :=
      add_le_add (div_le_div_of_nonneg_right hs (by norm_num))
        (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
    _ = _ := by ring

/-- The factor in this estimate depends only on the interval length
and coefficient bounds. It is independent of the interval's location. -/
theorem relative_bound (R C : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a G : ℝ) (P D : Field), 0 ≤ G →
      Bound a (a+R) M P → Bound a (a+R) (C*G) D →
      Bound a (a+R) (K*G) (series P D) := by
  let k := ∑' n, major C M R n
  refine ⟨|k|, abs_nonneg _, ?_⟩
  intro a G P D hG hp hd x hx y hy
  have hs : HasSum (major (C*G) M R) (k*G) := by
    have e : major (C*G) M R = fun n => major C M R n * G := by
      funext n
      unfold major
      ring
    rw [e]
    exact (major_sum C M R).hasSum.mul_right G
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self k) hG)
  apply tsum_of_norm_bounded hs
  intro n
  have h := box_bound ((norm_nonneg _).trans (hd x hx y hy)) hM hp hd n x hx y hy
  rwa [add_sub_cancel_left] at h

theorem edges (hM : 0 ≤ M) (hp : Bound a b M P)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖edgeX P (x,y)‖ ≤ M * (b-a) ∧ ‖edgeY P (x,y)‖ ≤ M * (b-a) := by
  constructor
  · exact integral_bound hM (fun t ht => hp x hx t ht) hx hy
  · rw [edgeY, norm_neg]
    exact integral_bound hM (fun t ht => hp t ht y hy) hx hy

#print axioms integral_bound
#print axioms data_bound
#print axioms relative_bound
#print axioms edges
end ADM.Cone.KG.Front
