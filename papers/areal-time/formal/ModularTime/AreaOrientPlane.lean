import ModularTime.AreaLevelObstruction

/-! For any finite weighted family of doublets, the speed and half the
acceleration lie in a disk set by the total coherent occupation. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Orientation
open Real Set MeasureTheory Filter Topology Level
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def pair (j x y z : ℝ) : ℂ := ⟨j*(y-x),-2*z⟩

theorem single {j x y z : ℝ} (hj : 1 ≤ j) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z^2 ≤ x*y) : ‖pair j x y z‖ ≤ j*(x+y) := by
  have hp := zero_le_one.trans hj
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hp (add_nonneg hx hy))
    (show 2 ≠ 0 by decide)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,pair]
  simp only
  have hi := mul_le_mul_of_nonneg_right (one_le_pow₀ hj (n := 2)) (mul_nonneg hx hy)
  linarith only [hi,hz]

theorem disk {I : Type*} (s : Finset I) (j x y z : I → ℝ)
    (h : ∀ i ∈ s, 1 ≤ j i ∧ 0 ≤ x i ∧ 0 ≤ y i ∧ z i^2 ≤ x i*y i) :
    (∑ i ∈ s, j i*(y i-x i))^2 + (∑ i ∈ s, -2*z i)^2 ≤
       (∑ i ∈ s, j i*(x i+y i))^2 := by
  let f := fun i => pair (j i) (x i) (y i) (z i)
  have hl : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, j i*(x i+y i) := by
    apply (norm_sum_le s f).trans
    apply Finset.sum_le_sum
    intro i hi
    obtain ⟨hj,hx,hy,hz⟩ := h i hi
    exact single hj hx hy hz
  have he := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum] at he
  simpa only [sq,f,pair] using he

end ModularTime.Gowdy.HistoryReader.Orientation
