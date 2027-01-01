import SliceSiteGridBase

/-! # Continuous partition of each time between adjacent integer nodes -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
variable {x y : ℝ} {i j : ℤ} {n : ℕ}

/-- Linear interpolation on the two adjacent integers. -/
def blend (x : ℝ) (f : ℤ → ℝ) :=
  (1 - (x - ⌊x⌋)) * f ⌊x⌋ + (x - ⌊x⌋) * f (⌊x⌋+1)

def hat (i : ℤ) (x : ℝ) := max (1 - |x-i|) 0

def nodes (x : ℝ) : Finset ℤ := {⌊x⌋,⌊x⌋+1}

theorem hat_nonneg (i : ℤ) (x : ℝ) : 0 ≤ hat i x := le_max_right _ _

theorem hat_le (i : ℤ) (x : ℝ) : hat i x ≤ 1 :=
  max_le (sub_le_self _ (abs_nonneg _)) zero_le_one

theorem hat_cont (i : ℤ) : Continuous (hat i) := by unfold hat; fun_prop

theorem support (h : hat i x ≠ 0) : |x - i| < 1 := by
  by_contra! h'
  exact h (max_eq_right (sub_nonpos.mpr h'))

theorem nodes_mem (h : hat i x ≠ 0) : i ∈ nodes x := by
  obtain ⟨ha,hb⟩ := abs_lt.mp (support h)
  have h₁ : (⌊x⌋:ℝ) < (i:ℝ)+1 := by linarith [Int.floor_le x]
  have h₂ : (i:ℝ) < (⌊x⌋:ℝ)+2 := by linarith [Int.lt_floor_add_one x]
  have h₁' : ⌊x⌋ < i+1 := by exact_mod_cast h₁
  have h₂' : i < ⌊x⌋ + 2 := by exact_mod_cast h₂
  simp only [nodes,Finset.mem_insert,Finset.mem_singleton]
  omega

theorem blend_sum (x : ℝ) (f : ℤ → ℝ) :
    blend x f = ∑ i ∈ nodes x, hat i x * f i := by
  have hh : (⌊x⌋:ℝ) ≤ x := Int.floor_le _
  have ht := Int.lt_floor_add_one x
  have h₁ : hat ⌊x⌋ x = 1-(x-⌊x⌋) := by
    rw [hat,abs_of_nonneg (sub_nonneg.mpr hh),max_eq_left (by linarith)]
  have h₂ : hat (⌊x⌋+1) x = x-⌊x⌋ := by
    rw [hat,Int.cast_add,Int.cast_one,abs_of_nonpos (by linarith),max_eq_left (by linarith)]
    ring
  rw [nodes,Finset.sum_insert (by simp),Finset.sum_singleton,h₁,h₂]
  rfl

theorem hat_sum (x : ℝ) : ∑ i ∈ nodes x, hat i x = 1 := by
  simpa [blend] using (blend_sum x (fun _ => 1)).symm
#print axioms hat_nonneg
#print axioms hat_le
#print axioms hat_cont
#print axioms support
#print axioms nodes_mem
#print axioms blend_sum
#print axioms hat_sum

end Mesh

end ADM.Slice
