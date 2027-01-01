import ModularTime.AreaAllocVariance

/-! The tangent line at a maximizing tag with zero displacement.
Concavity of the scalar success curve is the only regularity needed. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Allocation
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {a x y : ℝ} {G : ℝ → ℝ}

theorem linear_test {A C : ℝ} (hc : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → t*A ≤ t^2*C) : A ≤ 0 := by
  by_contra! hp
  let t := min 1 (A/(C+1))
  have ht : 0 < t := by unfold t; positivity
  have hl := (le_div_iff₀ (by positivity : 0 < C+1)).mp (min_le_right 1 (A/(C+1)))
  have hlt : t*C < A := by change t*(C+1) ≤ A at hl; linarith only [ht,hl]
  have ha := h t ht (min_le_left _ _)
  linarith only [ha,mul_lt_mul_of_pos_left hlt ht]

theorem tangent_on (ha : 0 ≤ a) (hx : x ∈ Icc (0:ℝ) π)
    (hy : y ∈ Icc (0:ℝ) π) (hc : ConcaveOn ℝ (Ici 0) G)
    (hm : ∀ z ∈ Icc (0:ℝ) π, a*cos z+G z ≤ a*cos x+G x) :
    G y ≤ G x+a*sin x*(y-x) := by
  apply sub_nonpos.mp
  apply linear_test (C := a*(y-x)^2/2) (by positivity)
  intro t ht ht'
  have hm' := hm ((1-t)*x+t*y)
    ((convex_Icc _ _ : Convex ℝ (Icc (0:ℝ) π)) hx hy (sub_nonneg.mpr ht') ht.le
      (sub_add_cancel _ _))
  have hc' := hc.2 (mem_Ici.mpr hx.1) (mem_Ici.mpr hy.1) (sub_nonneg.mpr ht') ht.le
    (sub_add_cancel _ _)
  simp only [smul_eq_mul] at hc'
  have h := mul_le_mul_of_nonneg_left (lower_cos x (t*(y-x))) ha
  rw [show x+t*(y-x)=(1-t)*x+t*y by ring] at h
  linarith only [hm',hc',h]

theorem tangent (ha : 0 ≤ a) (hx : x ∈ Icc (0:ℝ) π) (hy : 0 ≤ y)
    (hc : ConcaveOn ℝ (Ici 0) G) (ht : ∀ z, π ≤ z → G z ≤ G π)
    (hm : ∀ z ∈ Icc (0:ℝ) π, a*cos z+G z ≤ a*cos x+G x) :
    G y ≤ G x+a*sin x*(y-x) := by
  rcases le_total y π with h|h
  · exact tangent_on ha hx ⟨hy,h⟩ hc hm
  have hs := mul_nonneg ha (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
  exact (ht y h).trans ((tangent_on ha hx ⟨pi_pos.le,le_rfl⟩ hc hm).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub h (le_refl x)) hs)))

end ModularTime.Gowdy.HistoryReader.Allocation
