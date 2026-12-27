import Formal.ClockGridLawNodes

/-!
Adjacent three-date cycles determine the first n harmonics up to one common linear phase. Only the first n−1 harmonics need to be nonzero when n is at least two.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.GridLaw
open Readout Resonance Register Offset Apparatus Grouped

open ToneRead (spin)
open OddLag (wave center)
open scoped Real ComplexConjugate
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f : X → ℝ} {q g : Y → ℝ} {t : ℝ} {n k : ℕ}
variable {Z : X → ℂ} {W : Y → ℂ} {u v : ℂ}

def cycle (A : ℕ → ℂ) (k : ℕ) := A 1 * A k * conj (A (k+1))

variable {A B : ℕ → ℂ}

theorem advance (u : ℂ) (r : u * conj u = 1)
    (h : B 1 = u * A 1) (j : B k = u^k * A k) (a : A 1 ≠ 0) (b : A k ≠ 0)
    (e : cycle A k = cycle B k) : B (k+1) = u^(k+1) * A (k+1) := by
  have s : conj (A (k+1)) = u^(k+1) * conj (B (k+1)) := by
    apply mul_left_cancel₀ (mul_ne_zero a b)
    rw [cycle,cycle,h,j] at e
    rw [e,pow_succ]
    ring
  rw [← starRingEnd_self_apply (R:=ℂ) (A (k+1)),s,map_mul,map_pow,starRingEnd_self_apply,
    ← mul_assoc,← mul_pow,r,one_pow,one_mul]

theorem propagate (b : 0 < n) (z : A 1 ≠ 0) (a : ∀ j < n, A j ≠ 0)
    (s : A 0 = 1) (r : B 0 = 1) (h : ∀ k < n, cycle A k = cycle B k) :
    ∃ u, u * conj u = 1 ∧ ∀ j ≤ n, B j = u^j * A j := by
  have e := h 0 b
  simp only [cycle,s,r,mul_one,Nat.zero_add] at e
  let u := B 1 / A 1
  have v : u * conj u = 1 := by
    unfold u
    rw [map_div₀,div_mul_div_comm,← e,div_self (mul_ne_zero z (by simpa using z))]
  have w : B 1 = u * A 1 := (div_mul_cancel₀ _ z).symm
  refine ⟨u,v,?_⟩
  intro j l
  induction j with
  | zero => simp [s,r]
  | succ j ih =>
    exact advance u v w (ih (by omega)) z (a _ (by omega)) (h j l)

end ClockNetwork.GridLaw
