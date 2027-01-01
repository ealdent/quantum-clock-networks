import TorusClipFactor

/-! # The radial map has a bounded image and stays away from the origin above threshold -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}

theorem factor_sq (x : ℝ) : factor x ^ 2 = 1 / denominator x := by
  rw [factor,inv_pow,Real.sq_sqrt (denom_pos x).le,one_div]

theorem radial_le {a m : ℝ} (ha : 0 < a) :
    factor (m/a^2)^2 * m ≤ a^2 := by
  rw [factor_sq,one_div,inv_mul_le_iff₀ (denom_pos _)]
  by_cases h : m/a^2 ≤ 1
  · have hm : m ≤ a^2 := by simpa using (div_le_iff₀ (pow_pos ha 2)).mp h
    exact hm.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le _))
  rw [outer (show 1/2 ≤ m/a^2 by linarith),mul_assoc,div_mul_cancel₀ _ (pow_pos ha _).ne']
  have hm := (lt_div_iff₀ (pow_pos ha 2)).mp (lt_of_not_ge h)
  nlinarith [sq_nonneg a]

theorem radial_ge {a m : ℝ} (ha : 0 < a) (hm : a^2/4 ≤ m) :
    a^2/4 ≤ factor (m/a^2)^2 * m := by
  rw [factor_sq,one_div,le_inv_mul_iff₀ (denom_pos _)]
  have he : 0 ≤ 4*(m/a^2)-1 := by
    have hh := (le_div_iff₀ (pow_pos ha 2)).mpr (show (1:ℝ)/4*a^2 ≤ m by linarith)
    linarith
  have h : denominator (m/a^2) ≤ 4*(m/a^2) := by
    unfold denominator
    linarith [mul_le_of_le_one_right he (Real.smoothTransition.le_one (4*(m/a^2)-1))]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ a^2/4)).trans_eq (by field_simp)

def radial (a m x : ℝ) := factor (m/a^2) * x

theorem cap {a m x : ℝ} (ha : 0 < a) (hx : x^2 ≤ m) : |radial a m x| ≤ a := by
  apply le_of_sq_le_sq _ ha.le
  rw [sq_abs,radial,mul_pow]
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans (radial_le ha)

theorem contract (a m x : ℝ) : |radial a m x| ≤ |x| := by
  rw [radial,abs_mul,abs_of_pos (factor_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (factor_le _)

theorem identity_on {a m : ℝ} (ha : 0 < a) (hm : m ≤ a^2/4) (x : ℝ) : radial a m x = x := by
  rw [radial,inner ((div_le_iff₀ (pow_pos ha 2)).mpr (by linarith)),one_mul]

#print axioms radial_ge
#print axioms cap
#print axioms contract
#print axioms identity_on

end ADM.Quantum.TorusAtlas.Clip
