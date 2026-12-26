import Formal.ClockSignal

/-!
Causal sensitivity of the ground state to changing a Hamiltonian
does not license signalling on the prepared state. A finite-channel
proof on the full product basis. The Kraus matrices need only preserve
the receiver's two outcome subspaces.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

namespace Intervention
variable {A : Type} [Fintype A]

structure LocalChannel (A : Type) [Fintype A] (P : X → Prop) where
  op : A → X → X → ℂ
  total : ∀ y z, (∑ x, ∑ a, op a x y * conj (op a x z)) = if y = z then 1 else 0
  leaves : ∀ a x y, ¬ (P x ↔ P y) → op a x y = 0

variable {P : X → Prop} (K : LocalChannel A P)

def act (ψ : X → ℂ) (a : A) (x : X) := ∑ y, K.op a x y * ψ y

def hit (P : X → Prop) (ψ : X → ℂ) : ℝ :=
  ∑ x, if P x then Complex.normSq (ψ x) else 0

def blockOf (P : X → Prop) (ψ : X → ℂ) (x : X) := if P x then ψ x else 0

theorem restricted (ψ : X → ℂ) (a : A) (x : X) :
    blockOf P (act K ψ a) x = act K (blockOf P ψ) a x := by
  by_cases h : P x
  · rw [blockOf,if_pos h,act,act]
    refine sum_congr rfl fun y _ => ?_
    by_cases b : P y
    · rw [blockOf,if_pos b]
    rw [K.leaves a x y (by tauto),zero_mul,zero_mul]
  rw [blockOf,if_neg h,act]
  symm
  apply sum_eq_zero
  intro y _
  by_cases b : P y
  · rw [K.leaves a x y (by tauto),zero_mul]
  rw [blockOf,if_neg b,mul_zero]

theorem normalized (ψ : X → ℂ) :
    (∑ a, weight (act K ψ a)) = weight ψ := by
  apply Complex.ofReal_injective
  simp only [weight,Complex.ofReal_sum,← Complex.mul_conj,act,map_sum,map_mul,sum_mul,mul_sum]
  have rearrange (a : A) (x : X) (y z : X) :
      K.op a x y * ψ y * (conj (K.op a x z) * conj (ψ z)) =
      (K.op a x y * conj (K.op a x z)) * (ψ y * conj (ψ z)) := by ring
  simp only [rearrange]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext x; rw [sum_comm]
    arg 2; ext y; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp only [← sum_mul,K.total]
  simp

theorem projected (P : X → Prop) (ψ : X → ℂ) : hit P ψ = weight (blockOf P ψ) := by
  simp [weight,hit,blockOf,apply_ite Complex.normSq]

theorem unchanged (ψ : X → ℂ) :
    (∑ a, hit P (act K ψ a)) = hit P ψ := by
  simp only [projected]
  have e (a : A) : blockOf P (act K ψ a) = act K (blockOf P ψ) a := funext (restricted K ψ a)
  simp only [e,normalized K]

omit [Fintype X] [Fintype A] in
theorem as_hit {V B : Type} [DecidableEq V] [Fintype V] [Fintype B] {G : SimpleGraph V}
    (f : Policy G B) (Q : Token.State G B → Prop) :
    hit Q (Token.ground f) = Token.chance f Q := rfl

omit [Fintype X] in
theorem separation {V B : Type} [DecidableEq V] [Fintype V] [Fintype B] {G : SimpleGraph V}
    (f g : Policy G B) (Q : Token.State G B → Prop) (K : LocalChannel A Q)
    {d : ℝ} (h : d ≤ Token.chance g Q - Token.chance f Q) :
    d ≤ Token.chance g Q - ∑ a, hit Q (act K (Token.ground f) a) := by
  rw [unchanged,as_hit]; exact h

def Separated {V B : Type} [DecidableEq V] [Fintype V] [Fintype B] {G : SimpleGraph V}
    (f g : Policy G B) (Q : Token.State G B → Prop) (d : ℝ) : Prop :=
  ∀ (A : Type) [Fintype A] (K : LocalChannel A Q),
    d ≤ Token.chance g Q - ∑ a, hit Q (act K (Token.ground f) a)

omit [Fintype X] [Fintype A] in
theorem separated {V B : Type} [DecidableEq V] [Fintype V] [Fintype B] {G : SimpleGraph V}
    (f g : Policy G B) (Q : Token.State G B → Prop) {d : ℝ}
    (h : d ≤ Token.chance g Q - Token.chance f Q) : Separated f g Q d :=
  fun _ _ K => separation f g Q K h

omit [Fintype X] [Fintype A] in
theorem not_a_local_write {n : ℕ} [NeZero n] [Fact (2 < n)] {i j : ZMod n} (e : i ≠ j) :
    Separated (Circle.relay (Circle.graph n) i false) (Circle.relay (Circle.graph n) i true)
      (Circle.outputs j) (1/14) :=
  separated _ _ _ (Circle.persistent_signal e)

end Intervention

end ClockNetwork
