import ClockFlow.GroundPointer

/-! A branch can exchange charge with the apparatus. Each
definite transfer still preserves stationarity under conditioning. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {W G : Obs J} {H : Obs K}

def definiteShift (G : Obs J) (H : Obs K) (A : Matrix K J ℂ) (q : ℝ) :=
  H * A = A * (G + (q:ℂ) • 1)

theorem shifted {A : Matrix K J ℂ} {q : ℝ} (g : G.IsHermitian) (h : H.IsHermitian)
    (a : definiteShift G H A q) (c : G*W=W*G) :
    H * (A*W*Aᴴ) = A*W*Aᴴ * H := by
  have n : (G + (q:ℂ) • 1).IsHermitian := by simp [IsHermitian,g.eq]
  have e : (G + (q:ℂ) • 1)*W = W*(G + (q:ℂ) • 1) := by
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,c]
  unfold definiteShift at a
  have b : (G + (q:ℂ) • 1) * Aᴴ = Aᴴ*H := by
    simpa only [conjTranspose_mul,n.eq,h.eq] using congrArg Matrix.conjTranspose a.symm
  simpa only [conjTranspose_conjTranspose] using pullback h n b e

theorem selected_stationary [Fintype L] (g : G.IsHermitian) (h : H.IsHermitian)
    (A : L → Matrix K J ℂ) (q : L → ℝ) (a : ∀ l, definiteShift G H (A l) (q l))
    (c : G*W=W*G) (r : ℝ) :
    H * (r • ∑ l, A l*W*(A l)ᴴ) = (r • ∑ l, A l*W*(A l)ᴴ) * H := by
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  exact congrArg _ (sum_congr rfl (fun l _ => shifted g h (a l) c))

theorem side_balance (h : Images X Y) (c : plane X Y * W = W * plane X Y) :
    avg W (side X) = avg W (side Y) := by
  rw [← cross_side,← cross_side,cross,cross,indistinguishable h c]

theorem no_blank (h : Images X Y) (c : plane X Y * W = W * plane X Y) (d : density W) :
    avg W (side X) ≤ 1/2 := by
  have a := avg_le d (both_ok h)
  rw [avg_add,← side_balance h c] at a
  linarith

theorem any_outcome [Fintype L] (h : Images X Y) (c : plane X Y * W = W * plane X Y)
    (A : L → Obs J) (q : L → ℝ)
    (a : ∀ l, definiteShift (plane X Y) (plane X Y) (A l) (q l)) (r : ℝ)
    (d : density (r • ∑ l, A l*W*(A l)ᴴ)) :
    avg (r • ∑ l, A l*W*(A l)ᴴ) (side X) ≤ 1/2 :=
  no_blank h (selected_stationary (plane_herm _ _) (plane_herm _ _) A q a c r) d

end ClockFlow.GroundRelation
