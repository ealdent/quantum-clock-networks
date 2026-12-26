import Formal.ClockArithmeticSeparate

/-!
Keep all the residue calculations at low degree. One step maps a
reduced expression through the prime-power ring homomorphism.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {R : Type} [CommRing R]
def power (p : ℕ) (x : R) (n : ℕ) := x^(p^n)

theorem initial (p : ℕ) (x : R) : power p x 0 = x := by simp [power]
theorem single (p : ℕ) (x : R) : power p x 1 = x^p := by simp [power]
theorem advance (p : ℕ) [ExpChar R p] (x : R) (n : ℕ) :
    power p x (n+1) = frobenius R p (power p x n) := by rw [power,pow_succ,pow_mul];rfl

theorem again {p r : ℕ} {x : R} (h : power p x r = x) (n : ℕ) :
    power p x (r+n) = power p x n := by
  unfold power at *
  rw [pow_add,pow_mul,h]

theorem repeat_power {p r : ℕ} {x : R} (h : power p x r = x) (m : ℕ) :
    power p x (r*m) = x := by
  induction m with
  | zero => simp [initial]
  | succ m ih => rw [Nat.mul_succ,add_comm,again h,ih]

theorem loop (p : ℕ) {k m : ℕ} {x : R} (h : power p x k = x) (q : k ∣ m) :
    x^(p^m) = x := by
  obtain ⟨n,rfl⟩ := q
  exact repeat_power h n

end ClockNetwork.Arithmetic
