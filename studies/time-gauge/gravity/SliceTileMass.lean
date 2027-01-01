import SliceTileWindow

/-! # Weights of all cell pairs sum to an exact difference between scales -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Mesh
variable {x y : ℝ} {i j : ℤ} {n : ℕ}

/-- The ordered pair and its transpose carry half each. -/
def share (n : ℕ) (p : ℤ × ℤ) (x y : ℝ) :=
  (weight (n+1) p.1 x * weight (n+1) p.2 y +
   weight (n+1) p.2 x * weight (n+1) p.1 y) * (detail p.1 p.2 / 2)

def flat (n : ℕ) (x y : ℝ) := near (pos n x) (pos n y)

def mass (n : ℕ) (x y : ℝ) := flat n x y - flat (n+1) x y

theorem share_nonneg (n : ℕ) (p : ℤ × ℤ) (x y : ℝ) : 0 ≤ share n p x y := by
  have hp := (detail_bounds p.1 p.2).1
  unfold share weight
  have h := fun i t => hat_nonneg i t
  exact mul_nonneg (add_nonneg (mul_nonneg (h _ _) (h _ _))
    (mul_nonneg (h _ _) (h _ _))) (by positivity)

theorem share_sep {p : ℤ × ℤ} (h : share n p x y ≠ 0) : size (n+1) < |x-y| := by
  by_contra hh
  have hk : detail p.1 p.2 ≠ 0 := fun he => h (by simp [share,he])
  have he (i j : ℤ) (hd : detail i j ≠ 0) :
      weight (n+1) i x * weight (n+1) j y = 0 := by
    by_contra hp
    exact hh (pair_sep hd (left_ne_zero_of_mul hp) (right_ne_zero_of_mul hp))
  exact h (by rw [share,he _ _ hk,he _ _ ((detail_swap _ _).trans_ne hk),add_zero,zero_mul])

def block (n : ℕ) (x y : ℝ) (p : ℤ × ℤ) :=
  weight (n+1) p.1 x * weight (n+1) p.2 y * detail p.1 p.2

theorem block_sum (n : ℕ) (x y : ℝ) : HasSum (block n x y) (mass n x y) := by
  let A := nodes (pos (n+1) x) ×ˢ nodes (pos (n+1) y)
  have hv (p : ℤ × ℤ) (hp : p ∉ A) : block n x y p = 0 := by
    by_contra h
    unfold block at h
    have h' := left_ne_zero_of_mul h
    exact hp (Finset.mem_product.mpr
      ⟨nodes_mem (left_ne_zero_of_mul h'),nodes_mem (right_ne_zero_of_mul h')⟩)
  have he : mass n x y = ∑ p ∈ A, block n x y p := by
    rw [mass,flat,flat,← pos_half n x,← pos_half n y,level_diff]
    unfold A
    rw [Finset.sum_product]
    rfl
  rw [he]
  exact hasSum_sum_of_ne_finset_zero hv

theorem share_sum (n : ℕ) (x y : ℝ) : HasSum (fun p => share n p x y) (mass n x y) := by
  have he : mass n y x = mass n x y := by
    unfold mass flat
    rw [near_swap _ (pos n x),near_swap _ (pos (n+1) x)]
  have ht := ((block_sum n x y).add (block_sum n y x)).mul_left (1/2)
  rw [he,show (1/2:ℝ)*(mass n x y+mass n x y) = mass n x y by ring] at ht
  convert ht using 1
  funext p
  dsimp [share,block]
  ring
#print axioms share_nonneg
#print axioms share_sep
#print axioms block_sum
#print axioms share_sum

end Mesh

end ADM.Slice
