import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
/-! A regular, nondegenerate static cost. The gap d pairs the two
halves of each block of 2d consecutive eigenvalues. -/
namespace ClockFlow.Rungs
variable {d j N : ℕ}

def low (d j : ℕ) := j % (2*d) < d

instance (d j : ℕ) : Decidable (low d j) := inferInstanceAs (Decidable (j % (2*d) < d))

def partner (d j : ℕ) := if low d j then j+d else j-d

theorem add_d (p : 0 < d) (j : ℕ) : low d (j+d) ↔ ¬ low d j := by
  have h := Nat.mod_lt j (by omega : 0 < 2*d)
  unfold low
  rw [← Nat.mod_add_mod j (2*d) d]
  by_cases a : j % (2*d) < d
  · rw [Nat.mod_eq_of_lt (by omega : j % (2*d) + d < 2*d)]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : j % (2*d) + d ≥ 2*d),
    Nat.mod_eq_of_lt (by omega : j % (2*d) + d - 2*d < 2*d)]
  omega

theorem first (q : j < d) : low d j := by
  rw [low,Nat.mod_eq_of_lt (by omega : j < 2*d)]
  exact q

theorem reverse (p : 0 < d) (j : ℕ) : partner d (partner d j) = j := by
  by_cases h : low d j
  · simp [partner,h,add_d p]
  have u : j-d+d=j := Nat.sub_add_cancel (le_of_not_gt fun w => h (first w))
  have v := (add_d p (j-d)).not.mp (by rw [u]; exact h)
  simp [partner,h,not_not.mp v,u]

theorem fits (p : 0 < d) (div : 2*d ∣ N) (h : low d j) (jN : j < N) : j+d < N := by
  obtain ⟨m, rfl⟩ := div
  have g : j/(2*d) < m := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2*d),mul_comm]
    exact jN
  have u := Nat.mul_le_mul_left (2*d) (show j/(2*d)+1 ≤ m from g)
  rw [mul_add,mul_one] at u
  have r := Nat.mod_add_div j (2*d)
  unfold low at h
  omega

theorem complete (p : 0 < d) (up : ∀ j < N, low d j → j+d < N) : 2*d ∣ N := by
  let r := N % (2*d)
  let k := (2*d)*(N/(2*d))
  have h : r+k=N := Nat.mod_add_div N (2*d)
  have bound : r < 2*d := Nat.mod_lt N (by omega)
  have step (x : ℕ) (x₀ : x < d) (x₁ : x < r) : x+k+d < N := by
    apply up _ (by omega)
    unfold low k
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : x < 2*d)]
    exact x₀
  apply Nat.dvd_of_mod_eq_zero
  change r=0
  by_contra z
  by_cases w : r ≤ d
  · have := step 0 p (by omega); omega
  have := step (r-d) (by omega) (by omega); omega

theorem bit_divisors {n : ℕ} : 2*d ∣ 2^n ↔ ∃ k < n, d = 2^k := by
  rw [Nat.dvd_prime_pow Nat.prime_two]
  constructor
  · rintro ⟨_|k,b,e⟩
    · simp only [pow_zero] at e
      omega
    exact ⟨k,b,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (by simpa [pow_succ', Nat.mul_comm] using e)⟩
  · rintro ⟨k,b,rfl⟩
    exact ⟨k+1,b,(pow_succ' (2:ℕ) k).symm⟩

end ClockFlow.Rungs
