import Init

/-!
Scalar recurrence consequences only. The physical variance identity, its
positivity and the reduction to these hypotheses are outside this file.
-/
namespace StationaryAxes

variable {α : Type} {u : Nat → α}

theorem longitudinal_constant (step : ∀ n, u (n + 1) = u n) (n : Nat) :
    u n = u 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (step n).trans ih

variable [Neg α] (inv : ∀ x : α, -(-x) = x)
  (flip : ∀ n, u (n + 1) = -(u n))

include inv flip in
theorem even_shift (n k : Nat) : u (n + 2 * k) = u n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, show n + 2 * k + 2 = (n + 2 * k + 1) + 1 from rfl,
        flip, flip, inv, ih]

include inv flip in
theorem odd_vanish [Zero α] (fixed : ∀ x : α, x = -x → x = 0)
    {N : Nat} (odd : ∃ k, N = 2 * k + 1) (close : u N = u 0) (n : Nat) :
    u n = 0 := by
  obtain ⟨k, rfl⟩ := odd
  have self : u 0 = -(u 0) := by
    calc
      u 0 = u (2 * k + 1) := close.symm
      _ = u ((0 + 2 * k) + 1) := by rw [Nat.zero_add]
      _ = -(u 0) := by rw [flip, even_shift inv flip]
  have base : u n = u 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [flip, ih, ← self]
  exact base.trans (fixed _ self)

def alternating (a : α) : Nat → α
  | 0 => a
  | n + 1 => -(alternating a n)

include inv in
theorem even_permits_any_start {N : Nat} (even : ∃ k, N = 2 * k) (a : α) :
    ∃ v : Nat → α, v 0 = a ∧ (∀ n, v (n + 1) = -(v n)) ∧
      (∀ n, v (n + N) = v n) := by
  refine ⟨alternating a, rfl, fun _ => rfl, ?_⟩
  intro n
  obtain ⟨k, rfl⟩ := even
  exact even_shift (u := alternating a) inv (fun _ => rfl) n k

#print axioms longitudinal_constant
#print axioms even_shift
#print axioms odd_vanish
#print axioms even_permits_any_start

end StationaryAxes
