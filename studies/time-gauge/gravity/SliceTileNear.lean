import SliceTileRefine

/-! # A finite-range time kernel equal to one near the diagonal -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
variable {x y : ℝ} {i j : ℤ} {n : ℕ}

/-- Neighboring cells at one time scale. -/
def band (i j : ℤ) : ℝ := if |i-j| ≤ 2 then 1 else 0

def near (x y : ℝ) := patch band x y

theorem convex_bound {f : ℤ → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (x : ℝ) :
    0 ≤ blend x f ∧ blend x f ≤ 1 := by
  rw [blend_sum]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hat_nonneg _ _) (hf i).1,?_⟩
  exact (Finset.sum_le_sum (s:=nodes x) fun i _ =>
    mul_le_of_le_one_right (hat_nonneg _ _) (hf i).2).trans_eq (hat_sum x)

theorem near_bounds (x y : ℝ) : 0 ≤ near x y ∧ near x y ≤ 1 := by
  refine convex_bound (fun i => convex_bound (fun j => ?_) y) x
  unfold band
  split <;> norm_num

theorem near_value {b : ℝ}
    (h : ∀ i j : ℤ, hat i x ≠ 0 → hat j y ≠ 0 → band i j = b) :
    near x y = b := by
  have hh (i j : ℤ) : hat i x * hat j y * band i j = hat i x * hat j y * b := by
    by_cases hi : hat i x = 0
    · simp [hi]
    by_cases hj : hat j y = 0
    · simp [hj]
    rw [h i j hi hj]
  rw [near,patch_sum]
  simp only [hh,← Finset.sum_mul,← Finset.mul_sum,hat_sum,one_mul]

theorem near_one (h : |x-y| ≤ 1) : near x y = 1 := by
  apply near_value
  intro i j hi hj
  obtain ⟨ha,hb⟩ := abs_lt.mp (support hi)
  obtain ⟨hc,hd⟩ := abs_lt.mp (support hj)
  obtain ⟨he,hf⟩ := abs_le.mp h
  have hg : |(i:ℝ)-j| < 3 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hg' : |i-j| < 3 := by exact_mod_cast hg
  exact if_pos (by omega)

theorem near_zero (h : 4 ≤ |x-y|) : near x y = 0 := by
  apply near_value
  intro i j hi hj
  obtain ⟨ha,hb⟩ := abs_lt.mp (support hi)
  obtain ⟨hc,hd⟩ := abs_lt.mp (support hj)
  apply if_neg
  intro he
  have hf : |(i:ℝ)-j| ≤ 2 := by exact_mod_cast he
  obtain ⟨hf,hg⟩ := abs_le.mp hf
  exact h.not_gt (abs_lt.mpr ⟨by linarith,by linarith⟩)

theorem near_swap (x y : ℝ) : near x y = near y x := by
  have he : (fun j i => band i j) = band := by
    funext i j
    simp only [band,abs_sub_comm j i]
  rw [near,patch_swap,he,near]
#print axioms convex_bound
#print axioms near_bounds
#print axioms near_value
#print axioms near_one
#print axioms near_zero
#print axioms near_swap

end Mesh

end ADM.Slice
