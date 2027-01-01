import ClockFlow.LateRecords

/-! Passing from a self-adjoint contraction to its real rotation
dilation gives the reflection problem with precisely the right degrees. -/
noncomputable section
namespace ClockFlow.Prediction
open Module
variable {E Y ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

structure Lift (E Y ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  U : E ≃ₗᵢ[ℝ] E
  J : E →ₗᵢ[ℝ] E
  T : End ℝ Y
  L : E →L[ℝ] Y
  v : ι → E
  fixed : ∀ i, J (v i) = v i
  sym : ∀ y, J (J y) = y
  reverse : ∀ y, J (U y) = U⁻¹ (J y)
  project : ∀ y, L (J y) = L y
  orbit : ∀ y, L (U y)+L (U⁻¹ y) = (2:ℝ) • T (L y)
  norm : ∀ y, ‖L y‖ ≤ ‖y‖

namespace Lift
variable (P : Lift E Y ι)

def shift (n : ℤ) := P.U ^ n

theorem add (m n : ℤ) (x : E) : P.shift m (P.shift n x) = P.shift (m+n) x := by
  rw [shift,shift,shift,zpow_add]; rfl

theorem zero (x : E) : P.shift 0 x = x := by rw [shift,zpow_zero]; rfl
theorem one (x : E) : P.shift 1 x = P.U x := by rw [shift,zpow_one]
theorem left (x : E) : P.shift (-1) x = P.U⁻¹ x := by rw [shift,zpow_neg,zpow_one]

theorem invert (n : ℕ) (x : E) : P.J (P.shift n x) = P.shift (-(n:ℤ)) (P.J x) := by
  induction n with
  | zero => simp only [Nat.cast_zero,neg_zero,P.zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_comm,← P.add,P.one,P.reverse,ih,← P.left,P.add,neg_add]

def mirror {q : ℝ} (p : 0 < q) (h : q < 1) : Mirror E ι q where
  pos := p
  small := h
  v i j := P.shift j (P.v i)
  R n := (P.shift (↑(2*n:ℕ))).toLinearIsometry.comp P.J
  twice n u := by
    change P.shift (↑(2*n:ℕ)) (P.J (P.shift (↑(2*n:ℕ)) (P.J u))) = u
    rw [P.invert,P.sym,P.add,add_neg_cancel,P.zero]
  flip i n j k := by
    change P.shift (↑(2*n:ℕ)) (P.J (P.shift j (P.v i))) =
      P.shift (↑(2*n-j:ℕ)) (P.v i)
    rw [P.invert,P.fixed,P.add,Int.ofNat_sub k,sub_eq_add_neg]

theorem read (i : ι) (n : ℕ) :
    P.L (P.shift n (P.v i)) = Distance.act P.T n (P.L (P.v i)) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [Nat.cast_zero,P.zero,Distance.act]
  | one =>
    have h := P.invert 1 (P.v i)
    rw [Nat.cast_one,P.one,P.left,P.fixed] at h
    have t := P.orbit (P.v i)
    rw [← h,P.project,← two_smul ℝ] at t
    rw [Nat.cast_one,P.one,Distance.act]
    exact smul_right_injective Y (show (2:ℝ) ≠ 0 by norm_num) t
  | more n a b =>
    have t := P.orbit (P.shift (↑(n+1:ℕ)) (P.v i))
    rw [← P.one,← P.left,P.add,P.add,show 1+((n+1:ℕ):ℤ)=↑(n+2:ℕ) by omega,
      show -1+((n+1:ℕ):ℤ)=(n:ℤ) by omega,b,a] at t
    rw [Distance.act,← t,add_sub_cancel_right]

end Lift
end ClockFlow.Prediction
