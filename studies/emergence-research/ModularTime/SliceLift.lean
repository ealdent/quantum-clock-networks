import ModularTime.SliceAngle

namespace ModularTime.Slices
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
variable {d r : ℝ} {N : ℕ} {u : ℕ → ℝ}

theorem small_turn (h : |r| ≤ π) (e : ‖phase r-1‖ ≤ 2*d) : |r| ≤ π*d :=
  (arc h).trans ((mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ π/2)).trans_eq (by ring))

theorem no_turns (hd : d ≤ 1/4) (h : u 0 = 0)
    (step : ∀ i, i < N → |u (i+1)-u i| ≤ π/8)
    (tests : ∀ i j, sampled N i j → ‖phase (u i + u j - u (i+j))-1‖ ≤ 2*d) :
    ∀ i j, sampled N i j → |u i + u j - u (i+j)| ≤ π*d := by
  have lim : π*d ≤ π/4 := by linarith [mul_le_mul_of_nonneg_left hd pi_pos.le]
  have diag (i : ℕ) (a : i+i ≤ N) : |u i+u i-u (i+i)| ≤ π*d := by
    apply small_turn _ (tests i i (.inl ⟨rfl,a⟩))
    induction i with
    | zero => simpa [h] using pi_pos.le
    | succ i ih =>
      have q := small_turn (ih (by omega))
        (tests i i (.inl ⟨rfl,by omega⟩))
      have p := abs_le.mp (step i (by omega))
      have l := abs_le.mp (step (i+i) (by omega))
      have w := abs_le.mp (step (i+i+1) (by omega))
      rw [show i+1+(i+1) = i+i+1+1 by omega]
      apply abs_le.mpr; constructor <;> linarith [abs_le.mp q,pi_pos]
  have ends (i : ℕ) (a : i ≤ N) : |u i+u (N-i)-u N| ≤ π*d := by
    have z := tests i (N-i) (.inr (by omega))
    rw [Nat.add_sub_of_le a] at z
    apply small_turn _ z
    clear z
    induction i with
    | zero => simpa [h] using pi_pos.le
    | succ i ih =>
      have b : i ≤ N := by omega
      have p := tests i (N-i) (.inr (by omega))
      rw [Nat.add_sub_of_le b] at p
      have q := small_turn (ih b) p
      have l := abs_le.mp (step i a)
      have w := abs_le.mp (step (N-(i+1)) (by omega))
      rw [show N-(i+1)+1 = N-i by omega] at w
      apply abs_le.mpr; constructor <;> linarith [abs_le.mp q,pi_pos]
  intro i j a
  rcases a with ⟨rfl,a⟩|a
  · exact diag i a
  rw [a]
  simpa only [show N-i = j by omega] using ends i (by omega)

theorem straighten (n : 0 < N) (d₀ : 0 ≤ d) (d₁ : d ≤ 1/4) (h : u 0 = 0)
    (step : ∀ i, i < N → |u (i+1)-u i| ≤ π/8)
    (tests : ∀ i j, sampled N i j → ‖phase (u i + u j - u (i+j))-1‖ ≤ 2*d) :
    ∀ i, i ≤ N → |u i - i * (u N/N)| ≤ 3*(π*d) := by
  have q := no_turns d₁ h step tests
  apply phase_contraction (fun i => u i - i*(u N/N)) _ (by positivity)
  · intro i j t
    push_cast
    convert q i j t using 2
    ring
  have e : (N:ℝ) ≠ 0 := by positivity
  field_simp
  ring
end
end ModularTime.Slices
