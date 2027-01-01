import ClockFlow.LagError
import ClockFlow.Odds

/-! A confidence bound from finitely many unrelated distances.
All inequalities are deterministic. No independence is used. -/
noncomputable section
namespace ClockFlow.Persistent
open Rotation Prediction Module Backward Sustained Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {q : ℝ} {H : Band Y q} {C : Source H} {k l : ℕ}

namespace Lag
variable (A : Lag C l k)

theorem error (x : Y) :
    |inner ℝ A.y (C.residual x k)| ≤
      A.distance x*(‖H.Q A.y‖+‖C.e A.z‖)+2*q^(l-k)*‖C.e x‖*‖C.e A.z‖ := by
  let d := inner ℝ (C.mirror.v x 0) (C.mirror.v A.z l)
  have b : |d| ≤ ‖C.e x‖*‖C.e A.z‖ := by
    unfold d
    simpa only [C.stable] using abs_real_inner_le_norm (C.mirror.v x 0) (C.mirror.v A.z l)
  have u : |inner ℝ A.y (C.v x)| ≤ ‖C.e x‖*‖C.e A.z‖ := by
    rw [← A.dot]
    simpa only [C.stable] using abs_real_inner_le_norm (C.mirror.v x 0) (C.mirror.v A.z 0)
  have t : |q^l * inner ℝ A.y (C.v x)-d| ≤ 2*(‖C.e x‖*‖C.e A.z‖) := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (pow_pos A.pos l)]
    linarith [mul_le_of_le_one_left (abs_nonneg (inner ℝ A.y (C.v x)))
      (pow_le_one₀ A.pos.le A.small.le (n := l))]
  have v : inner ℝ A.y (C.residual x k) =
      -inner ℝ (C.mirror.v x 0) (A.forward 0) +
      coeff q l (l-k) * (q^l*inner ℝ A.y (C.v x)-d) := by
    rw [Source.residual,inner_sub_right,real_inner_smul_right,forward,zero_add,zero_add,
      inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      A.dot,A.shifted]
    unfold d
    linear_combination -inner ℝ A.y (C.v x) * A.toWindow.left_eq
  rw [v]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_of_nonneg (A.toWindow.bounds _).1]
  apply add_le_add (A.incident x)
  apply (mul_le_mul (A.toWindow.bounds _).2 t (abs_nonneg _) (pow_pos A.pos _).le).trans
  exact le_of_eq (by ring)

theorem loss (x : Y) :
    A.distance x ^2 = ‖C.e x‖^2 - A.family.energy (l-1) x := by
  have u := A.family.fit_first (l-1) x
  change inner ℝ _ (C.mirror.v x 0) = _ at u
  rw [distance,norm_sub_sq_real,real_inner_comm,u,C.stable]
  unfold Family.energy
  ring

theorem certify (x : Y) {f : ℕ → ℕ} (h : StrictMono f) (a : l ≤ 2*f 0)
    {N : ℕ} {t : ℝ} (g : ∀ j < N,
      t ≤ C.offer x (f j)) :
    (N:ℝ)*(1-q)^2*(t-‖C.e x‖^2+A.distance x^2) ≤ 3*‖C.e x‖^2 := by
  have w := A.length
  have m : ∀ j < N, t ≤ A.family.score (f j) x := by
    intro j l
    have u := h.monotone (Nat.zero_le j)
    exact (g j l).trans (A.offered x (by omega))
  have b := (A.stable x).finite_tests h (show l-1+1 ≤ 2*f 0 by omega) N m
  rw [A.loss]
  change _ ≤ 3*‖C.mirror.v x 0‖^2 at b
  rw [C.stable] at b
  linarith only [b]

end Lag
end ClockFlow.Persistent
