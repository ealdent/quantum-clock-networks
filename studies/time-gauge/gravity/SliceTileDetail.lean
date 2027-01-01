import SliceTileNear

/-! # Only cells three to six indices apart contribute to one scale -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
variable {x y : ℝ} {i j : ℤ} {n : ℕ}

/-- The scalar weights for pairs of distinct temporal cells. -/
def detail (i j : ℤ) := near (i/2) (j/2) - band i j

theorem detail_swap (i j : ℤ) : detail i j = detail j i := by
  unfold detail band
  rw [near_swap,abs_sub_comm i j]

theorem fine_zero (h : |i-j| ≤ 2) : detail i j = 0 := by
  have hh : |(i:ℝ)-j| ≤ 2 := by exact_mod_cast h
  have he : |(i:ℝ)/2-j/2| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  rw [detail,near_one he,band,if_pos h,sub_self]

theorem detail_bounds (i j : ℤ) : 0 ≤ detail i j ∧ detail i j ≤ 1 := by
  by_cases h : |i-j| ≤ 2
  · rw [fine_zero h]
    exact ⟨le_rfl,zero_le_one⟩
  rw [detail,band,if_neg h,sub_zero]
  exact near_bounds _ _

theorem half_support (h : hat j ((i:ℝ)/2) ≠ 0) : |i-2*j| ≤ 1 := by
  obtain ⟨ha,hb⟩ := abs_lt.mp (support h)
  have he : |(i:ℝ)-2*j| < 2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have he' : |i-2*j| < 2 := by exact_mod_cast he
  omega

theorem detail_support (h : detail i j ≠ 0) : 3 ≤ |i-j| ∧ |i-j| ≤ 6 := by
  have ha : ¬|i-j| ≤ 2 := fun h' => h (fine_zero h')
  refine ⟨by omega,?_⟩
  by_contra hb
  apply h
  rw [detail,band,if_neg ha,sub_zero]
  apply near_value
  intro p q hp hq
  have hs := half_support hp
  have ht := half_support hq
  apply if_neg
  intro hu
  apply hb
  rw [abs_le] at hs ht hu ⊢
  constructor <;> omega

theorem level_diff (x y : ℝ) :
    near (x/2) (y/2) - near x y =
      ∑ i ∈ nodes x, ∑ j ∈ nodes y, hat i x * hat j y * detail i j := by
  rw [near,near,patch_refine,patch_sub,patch_sum]
  rfl
#print axioms detail_swap
#print axioms fine_zero
#print axioms detail_bounds
#print axioms half_support
#print axioms detail_support
#print axioms level_diff

end Mesh

end ADM.Slice
