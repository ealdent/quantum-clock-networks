import SliceTileDetail

/-! # One bounded time window covers a contributing pair -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
variable {x y : ℝ} {i j : ℤ} {n : ℕ}

/-- Width of a fine cell, clock in grid coordinates and its two linear weights. -/
def size (n : ℕ) : ℝ := (1/2:ℝ)^n
def pos (n : ℕ) (t : ℝ) := t / size n
def weight (n : ℕ) (i : ℤ) (t : ℝ) := hat i (pos n t)
def anchor (n : ℕ) (i j : ℤ) := ((↑(min i j):ℝ)-1)*size n

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

theorem size_le (n : ℕ) : size n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem size_succ (n : ℕ) : size (n+1) = size n/2 := by rw [size,pow_succ,size]; ring

theorem pos_half (n : ℕ) (t : ℝ) : pos (n+1) t / 2 = pos n t := by
  unfold pos
  rw [size_succ]
  ring

theorem weight_cont (n : ℕ) (i : ℤ) : Continuous (weight n i) :=
  (hat_cont i).comp (continuous_id.div_const (size n))

theorem weight_loc (h : weight n i x ≠ 0) :
    ((i:ℝ)-1)*size n < x ∧ x < ((i:ℝ)+1)*size n := by
  obtain ⟨ha,hb⟩ := abs_lt.mp (support h)
  unfold pos at ha hb
  exact ⟨(lt_div_iff₀ (size_pos n)).mp (by linarith),
    (div_lt_iff₀ (size_pos n)).mp (by linarith)⟩

theorem pair_sep (hd : detail i j ≠ 0) (hi : weight n i x ≠ 0)
    (hj : weight n j y ≠ 0) : size n < |x-y| := by
  have hb := (detail_support hd).1
  have hb' : 3 ≤ |(i:ℝ)-j| := by exact_mod_cast hb
  obtain ⟨ha,hc⟩ := weight_loc hi
  obtain ⟨he,hf⟩ := weight_loc hj
  rcases le_abs.mp hb' with h|h
  · exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_right h (size_pos n).le]) (le_abs_self _)
  · exact lt_of_lt_of_le (by linarith [mul_le_mul_of_nonneg_right h (size_pos n).le]) (neg_le_abs _)

theorem anchor_swap (n : ℕ) (i j : ℤ) : anchor n i j = anchor n j i := by
  simp only [anchor,min_comm]

theorem within_tile (hd : detail i j ≠ 0) (hi : weight (n+1) i x ≠ 0) :
    x ∈ Icc (anchor (n+1) i j) (anchor (n+1) i j + 4*size n) := by
  have hb := abs_le.mp (detail_support hd).2
  have ha : (min i j:ℤ) ≤ i := min_le_left _ _
  have hc : i ≤ min i j + 6 := by omega
  have ha' : (↑(min i j):ℝ) ≤ i := by exact_mod_cast ha
  have hc' : (i:ℝ) ≤ ↑(min i j) + 6 := by exact_mod_cast hc
  obtain ⟨he,hf⟩ := weight_loc hi
  rw [mem_Icc]
  unfold anchor
  have hp := (size_pos (n+1)).le
  have hs := size_succ n
  constructor
  · linarith [mul_le_mul_of_nonneg_right ha' hp]
  · linarith [mul_le_mul_of_nonneg_right hc' hp]
#print axioms size_pos
#print axioms size_le
#print axioms size_succ
#print axioms pos_half
#print axioms weight_cont
#print axioms weight_loc
#print axioms pair_sep
#print axioms anchor_swap
#print axioms within_tile

end Mesh

end ADM.Slice
