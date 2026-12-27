import Formal.ClockArithmeticFrobenius

/-!
Iterate the same automorphism on every root. Reduction after k
steps agrees with raising the residue to the p^k power.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Arithmetic
open Polynomial

variable {S R : Type} [CommRing S] [CommRing R]
def step (σ : S →+* S) : ℕ → S →+* S
  | 0 => RingHom.id _
  | n+1 => σ.comp (step σ n)

variable (σ : S →+* S) (f : S →+* R) {p : ℕ} (h : ∀ x, f (σ x) = f x ^ p)
theorem combine (m n : ℕ) (x : S) :
    step σ m (step σ n x) = step σ (m+n) x := by
  induction m with
  | zero => simp [step]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [step,RingHom.comp_apply,ih]

include h in
theorem reduce (n : ℕ) (x : S) :
    f (step σ n x) = f x ^ (p^n) := by
  induction n with
  | zero => simp [step]
  | succ n ih => rw [step,RingHom.comp_apply,h,ih,pow_succ,pow_mul]

variable {d : ℕ}
def blend (y : Fin d → S) (c : Fin d → ℤ) := ∑ i, y i * (c i:S)
theorem blend_map (g : S →+* R) (y : Fin d → S) (c : Fin d → ℤ) :
    g (blend y c) = blend (g ∘ y) c := by simp [blend]

theorem blend_same (g : S →+* S) {y : Fin d → S} (c : Fin d → ℤ)
    (w : ∀ i, g (y i) = y i) : g (blend y c) = blend y c := by
  rw [blend_map,show g ∘ y = y from funext w]

end ClockNetwork.Arithmetic
