import TorusMovingUpperBase

/-! # Quadratic upper comparison on the full equal-scale chart -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Coord frame)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

variable {s c ε K : ℝ} {u : Atlas s c}

private theorem price_bound {a k h m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (ha : |a - (k-h)| ≤ 1*x*(x+2*m)) (hk : |k| ≤ 1620*m^2) (hh : |h| ≤ x^2) :
    |a| ≤ 1620 * (m+x)^2 := by
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp ha).1,(abs_le.mp hk).1,(abs_le.mp hh).2,
      mul_nonneg hm hx,sq_nonneg x]
  · linarith only [(abs_le.mp ha).2,(abs_le.mp hk).2,(abs_le.mp hh).1,
      mul_nonneg hm hx,sq_nonneg x]

/-- Independent endpoints. Here the momentum is the full solved field. -/
theorem remainder_point (b : Gauge u) :
    ∀ᶠ p in 𝓝 (diagonal s),
      |remainder b p.1 p.2| ≤
        1620 * (M (momentum u p.1 p.2) + H1 (displacement p.1 p.2))^2 := by
  filter_upwards [remainder_error b one_pos,Upper.principalK b,Upper.principalR b]
    with p h hk hr
  exact price_bound (M_nonneg _) (Shift.size _) h hk hr

/-- Uniform bound by the free data. Only this elimination of the
complementary momentum uses the common scale. -/
theorem remainder_upper (b : Gauge u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in 𝓝 (diagonal s), p.1.1 = p.2.1 →
      |remainder b p.1 p.2| ≤ C * strength p.1 p.2 ^ 2 := by
  obtain ⟨K,hK,h⟩ := strong_bounds u
  refine ⟨1620*(K+1)^2,?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (hK.trans (le_add_of_nonneg_right zero_le_one)))
  filter_upwards [h,remainder_point b] with p hp hr hs
  have ht := add_le_add (hp hs).1 (Upper.first_le p.1 p.2)
  rw [← add_one_mul] at ht
  rw [mul_assoc,← mul_pow]
  exact hr.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (add_nonneg (M_nonneg _) (Shift.size _)) ht 2) (by norm_num))

/-- This bound does not require the lower bound, stationary normalization,
an identification of the linear tangent, or charge neutrality. -/
theorem corrected_upper (b : Gauge u) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in 𝓝 (diagonal s), p.1.1 = p.2.1 →
      |corrected b p.1 p.2| ≤ C * strength p.1 p.2 ^ 2 := by
  obtain ⟨K,hK,h⟩ := remainder_upper b
  refine ⟨K+1,hK.trans (le_add_of_nonneg_right zero_le_one),?_⟩
  filter_upwards [h] with p hp hs
  rw [corrected,add_one_mul]
  have hh := abs_add_le (remainder b p.1 p.2) (shearGap p.1 p.2)
  rw [abs_of_nonneg (gap_nonneg p.1 p.2)] at hh
  exact hh.trans (add_le_add (hp hs) (shear_strength p.1 p.2))

#print axioms remainder_point
#print axioms remainder_upper
#print axioms corrected_upper
end ADM.Quantum.Motion.Moving
