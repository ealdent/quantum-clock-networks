import GowdyVolumeGraphMeshBase

/-! # Transport of the centered momentum estimate across many field steps -/
noncomputable section
namespace ADM.Gowdy.VolumeGraph
open VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 3000

variable {N m : ℕ} [NeZero N] [NeZero m] (δ η hbar b : ℝ)
local notation "A" => lattice N m δ η hbar

def move (i : ZMod N) (r : ℕ) : History.Op (Space N m) :=
  pull (Equiv.addRight (hop i r))

theorem move_apply (i : ZMod N) (r : ℕ) (x : Space N m) (c : Config N m) :
    move i r x c = x (c + hop i r) := rfl

theorem move_succ (i : ZMod N) (r : ℕ) (x : Space N m) :
    move i (r+1) x = move i r (move i 1 x) := by
  ext c
  rw [move_apply,move_apply,move_apply]
  rw [hop,hop,hop,add_nsmul,add_assoc]

theorem move_norm (i : ZMod N) (r : ℕ) (x : Space N m) :
    ‖move i r x - x‖ ≤ (r:ℝ)*‖move i 1 x - x‖ := by
  induction r with
  | zero =>
    have h : move i 0 x = x := by ext c; rw [move_apply,hop,zero_nsmul,add_zero]
    simp [h]
  | succ r hr =>
    have hh := norm_sub_le (move i (r+1) x - move i r x) (x - move i r x)
    rw [sub_sub_sub_cancel_right,move_succ,← map_sub,LinearIsometryEquiv.norm_map,
      norm_sub_rev x (move i r x)] at hh
    rw [move_succ,Nat.cast_succ]
    linarith only [hh,hr]

theorem momentum_move (i : ZMod N) (x : Space N m) :
    (hbar/(2*δ))^2 * ‖move i 1 x - x‖^2 = spacing N ^ 2 * ‖(A).p i x‖^2 := by
  let u : Config N m := oneKick i
  have hs : (∑ c, ‖(A).p i x (c+u)‖^2) = ‖(A).p i x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (Equiv.addRight u) (fun c => ‖(A).p i x c‖^2)
  rw [EuclideanSpace.norm_sq_eq,← hs,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [PiLp.sub_apply,move_apply,hop,one_smul,← add_assoc]
  exact momentum_edge δ η hbar i x c

theorem momentum_hops {r : ℕ} (hr : 0 < r) (i : ZMod N) (x : Space N m) :
    gap ((r:ℝ)*δ) hbar b * ‖move i r x - x‖^2 ≤ spacing N ^ 2 * ‖(A).p i x‖^2 := by
  have he : (hbar/(2*((r:ℝ)*δ)))^2 * ((r:ℝ)*‖move i 1 x - x‖)^2 =
      (hbar/(2*δ))^2 * ‖move i 1 x - x‖^2 := by
    have hn : (r:ℝ) ≠ 0 := by positivity
    rw [show 2*((r:ℝ)*δ) = (2*δ)*(r:ℝ) by ring,← div_div,← mul_pow,
      ← mul_assoc,div_mul_cancel₀ _ hn,mul_pow]
  rw [← momentum_move δ η hbar i x,← he]
  exact mul_le_mul (min_le_left _ _)
    (pow_le_pow_left₀ (norm_nonneg _) (move_norm i r x) 2) (sq_nonneg _) (sq_nonneg _)

#print axioms move
#print axioms move_apply
#print axioms move_succ
#print axioms move_norm
#print axioms momentum_move
#print axioms momentum_hops

end ADM.Gowdy.VolumeGraph
