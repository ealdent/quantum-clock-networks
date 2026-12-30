import ModularTime.Observed

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

/-- Products are equal on each possible value of the sum.
Positive basis weights have been divided out on both legs. -/
def fixed (N : ℕ) (f : ℕ → ℂ) :=
  ∀ i j k l, i ≤ N → j ≤ N → k ≤ N → l ≤ N → i+j = k+l → f i*f j = f k*f l

variable {N : ℕ} {f : ℕ → ℂ}

theorem last_only (u : fixed N f) (a : f 0 = 0) {i : ℕ} (h : i < N) :
    f i = 0 := by
  induction i with
  | zero => exact a
  | succ i ih =>
    have e := u (i+1) (i+1) i (i+2) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [ih (by omega),zero_mul] at e
    exact mul_self_eq_zero.mp e

theorem proportions (u : fixed N f) (a : f 0 ≠ 0) {i : ℕ} (h : i ≤ N) :
    f i = f 0 * (f 1/f 0)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have v := u 0 (i+1) i 1 (by omega) h (by omega) (by omega) (by omega)
    apply mul_left_cancel₀ a
    rw [v,ih (by omega),pow_succ]
    field_simp

theorem power_ray (N : ℕ) (z A : ℂ) :
    fixed N (fun i => A*z^i) := by
  intro i j k l _ _ _ _ h
  rw [mul_mul_mul_comm,mul_mul_mul_comm A (z^k),← pow_add,← pow_add,h]

theorem finite_pass (N : ℕ) (f : ℕ → ℂ) :
    fixed N f ↔ (∀ i < N, f i = 0) ∨ (∃ z : ℂ, ∀ i ≤ N, f i = f 0*z^i) := by
  constructor
  · intro u
    by_cases k : f 0 = 0
    · exact Or.inl (fun _ h => last_only u k h)
    exact Or.inr ⟨_,fun _ h => proportions u k h⟩
  rintro (h|⟨z,h⟩) i j k l a b c d w
  · by_cases q : i+j = N+N
    · rw [show i=N by omega,show j=N by omega,show k=N by omega,show l=N by omega]
    have r : f i * f j = 0 := by
      rcases (show i < N ∨ j < N by omega) with v|v
      · rw [h i v,zero_mul]
      rw [h j v,mul_zero]
    rw [r]
    rcases (show k < N ∨ l < N by omega) with v|v
    · rw [h k v,zero_mul]
    rw [h l v,mul_zero]
  rw [h i a,h j b,h k c,h l d]
  exact power_ray N z (f 0) _ _ _ _ a b c d w

end ModularTime.RayModel
end
