import ClockFlow.FiniteLag

/-! A single input, N separated tests, a quantitative observability
condition, and no infinite limit. -/
noncomputable section
namespace ClockFlow.Persistent
open Rotation Prediction Module Backward Sustained Filter Topology
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {q : ℝ} {H : Band Y q} {C : Source H} {k l : ℕ}

namespace Source

def coverage (C : Source H) (b : ℝ) := ∀ y, ∃ z, C.g z = H.P y ∧ ‖C.e z‖ ≤ b*‖y‖

def allowance (q t w : ℝ) (N : ℕ) :=
  Real.sqrt (w^2-t+3*w^2/((N:ℝ)*(1-q)^2))

theorem certify {x : Y} {b t : ℝ} (hb : 0 ≤ b) (cov : C.coverage b)
    {f : ℕ → ℕ} (h : StrictMono f) (a : l ≤ 2*f 0) (l0 : 0 < l)
    {N : ℕ} (p : 0 < N)
    (g : ∀ j < N, t ≤ C.offer x (f j))
    {U : End ℝ Y} (d : C.Cut k U) (r : 2*k ≤ l) :
    ‖U (C.residual x k)‖ ≤
      allowance q t ‖C.e x‖ N * (1+b) + 2*q^(l-k)*‖C.e x‖*b := by
  let y := U (C.residual x k)
  obtain ⟨z,hz,s⟩ := cov y
  let A : Lag C l k :=
    { pos := H.pos, small := H.small, length := l0, room := r, y := y, z := z
      match0 := hz
      apart := fun n j hj => by
        have w := d.far (n-k) j (by omega) (C.residual x k)
        rw [Nat.add_sub_of_le (show k ≤ n by omega)] at w
        exact w }
  have m := A.certify x h a g
  have c : 0 < (N:ℝ)*(1-q)^2 :=
    mul_pos (by exact_mod_cast p) (pow_pos (sub_pos.mpr H.small) _)
  have u : A.distance x ≤ allowance q t ‖C.e x‖ N := by
    apply Real.le_sqrt_of_sq_le
    rw [← sub_le_iff_le_add',le_div_iff₀ c]
    linarith only [m]
  have o := A.error x
  have i : inner ℝ A.y (C.residual x k) = ‖y‖^2 := by
    rw [real_inner_comm]
    exact d.proj _
  rw [i,abs_of_nonneg (sq_nonneg _)] at o
  have e : ‖H.Q A.y‖+‖C.e A.z‖ ≤ (1+b)*‖y‖ := by
    rw [add_mul,one_mul]
    exact add_le_add (H.Q_norm y) s
  have w := add_le_add (mul_le_mul u e (by positivity) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left s (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pow_pos H.pos (l-k)).le) (norm_nonneg (C.e x))))
  by_cases h0 : 0 < ‖y‖
  · apply le_of_mul_le_mul_right _ h0
    change ‖y‖ * ‖y‖ ≤ _
    linarith only [o,w]
  have r0 : ‖y‖ = 0 := le_antisymm (le_of_not_gt h0) (norm_nonneg _)
  change ‖y‖ ≤ _
  rw [r0]
  have v := H.pos
  unfold allowance
  positivity

end Source
end ClockFlow.Persistent
