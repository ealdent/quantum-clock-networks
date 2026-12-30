import ModularTime.PlanarBisect

noncomputable section
namespace ModularTime.Undated
open Real

theorem angles {a b c : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (h : a+b+c = π) : bound ≤ chord a + chord b + chord c := by
  by_cases ha : π/3 ≤ a
  · exact largeAngle b0 c0 h ha
  by_cases hb : π/3 ≤ b
  · rw [add_comm (chord a)]
    exact largeAngle a0 c0 (by linarith) hb
  · rw [add_comm _ (chord c), ← add_assoc]
    exact largeAngle a0 b0 (by linarith) (by linarith)

def arc (a : ℝ) := (√(2 - 2*cos a) - √2)^2

lemma arc_even (a : ℝ) : arc (-a) = arc a := by
  unfold arc
  rw [Real.cos_neg]

lemma arc_eq {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 2*π) : arc a = chord (a/2) := by
  have h : 2-2*cos a = (2*sin (a/2))^2 := by
    have := Real.cos_two_mul (a/2)
    rw [show 2*(a/2) = a by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (a/2)]
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ a/2 by linarith) (by linarith)
  unfold arc chord
  rw [h, Real.sqrt_sq (by positivity)]

private lemma within {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2*π) :
    bound ≤ arc x + arc y + arc (y-x) := by
  rw [arc_eq hx (by linarith), arc_eq (by linarith : 0 ≤ y) hy,
    arc_eq (by linarith : 0 ≤ y-x) (by linarith)]
  have : chord (y/2) = chord (π-y/2) := by unfold chord; rw [Real.sin_pi_sub]
  rw [this]
  exact angles (by linarith) (by linarith) (by linarith) (by ring)

lemma wrap (a : ℝ) (n : ℤ) : arc (a - n • (2*π)) = arc a := by
  unfold arc
  rw [zsmul_eq_mul, Real.cos_sub_int_mul_two_pi]

theorem circle (x y : ℝ) : bound ≤ arc x + arc y + arc (y-x) := by
  have hp := show 0 < 2*π by positivity
  let m := toIcoDiv hp 0 x
  let n := toIcoDiv hp 0 y
  have hx := toIcoMod_mem_Ico hp 0 x
  have hy := toIcoMod_mem_Ico hp 0 y
  rw [zero_add] at hx hy
  change x - m • (2*π) ∈ Set.Ico 0 (2*π) at hx
  change y - n • (2*π) ∈ Set.Ico 0 (2*π) at hy
  rw [← wrap x m, ← wrap y n, ← wrap (y-x) (n-m), sub_smul,
    show y-x-(n • (2*π)-m • (2*π)) = (y-n • (2*π))-(x-m • (2*π)) by ring]
  rcases le_total (x-m • (2*π)) (y-n • (2*π)) with h|h
  · exact within hx.1 h hy.2.le
  · rw [add_comm (arc _) (arc _), ← arc_even (_-_ - (_-_)), neg_sub]
    exact within hy.1 h hx.2.le

end ModularTime.Undated

