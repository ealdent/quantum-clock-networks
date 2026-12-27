import Formal.ClockFidelity
import Formal.ClockField

/-!
Two copies of a field register. Exchanging a set of coordinates is an
involution. The cost of exchanging all coordinates at once is bounded by
the sum of the one-coordinate costs. This avoids dividing by amplitudes
of a program, which are allowed to vanish.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Program
open Token

variable {V : Type} [DecidableEq V]

abbrev Pair (V : Type) := (V → Bool) × (V → Bool)

def exchange (s : Finset V) (x : Pair V) : Pair V :=
  (fun i => if i ∈ s then x.2 i else x.1 i,fun i => if i ∈ s then x.1 i else x.2 i)

theorem twice (s : Finset V) (x : Pair V) : exchange s (exchange s x) = x := by
  apply Prod.ext <;> funext j <;> by_cases h : j ∈ s <;> simp [exchange,h]

def swap (s : Finset V) : Equiv.Perm (Pair V) :=
  ⟨exchange s,exchange s,twice s,twice s⟩

theorem expand {s : Finset V} {i : V} (h : i ∉ s) (x : Pair V) :
    exchange (insert i s) x = exchange {i} (exchange s x) ∧
    exchange (insert i s) x = exchange s (exchange {i} x) := by
  constructor <;> apply Prod.ext <;> funext j <;> by_cases e : j = i
    <;> simp [exchange,e,h]

theorem single (i : V) (x : Pair V) :
    exchange {i} x = (Function.update x.1 i (x.2 i),Function.update x.2 i (x.1 i)) := by
  apply Prod.ext <;> funext j <;> by_cases e : j = i
    <;> first | subst j; simp [exchange] | simp [exchange,e,Function.update_of_ne]

theorem face (a b c d : ℂ) :
    Complex.normSq (a-d) + Complex.normSq (b-c) ≤
    Complex.normSq (a-b) + Complex.normSq (c-d) + Complex.normSq (a-c) + Complex.normSq (b-d) := by
  have k := Complex.normSq_nonneg (a - b - c + d)
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im] at k ⊢
  linarith

variable [Fintype V] (u : Pair V → ℂ)

def distance (s : Finset V) (x : Pair V) := Complex.normSq (u x - u (exchange s x))

def change (s : Finset V) := ∑ x, distance u s x

theorem sum_swap (s t : Finset V) : ∑ x, distance u s (exchange t x) = change u s :=
  Equiv.sum_comp (swap t) _

theorem insertion {s : Finset V} {i : V} (h : i ∉ s) :
    change u (insert i s) ≤ change u s + change u {i} := by
  have p (x : Pair V) :
      distance u (insert i s) x + distance u (insert i s) (exchange s x) ≤
      distance u s x + distance u s (exchange {i} x) +
      distance u {i} x + distance u {i} (exchange s x) := by
    unfold distance
    rw [(expand h (exchange s x)).1,twice,← (expand h x).2,← (expand h x).1]
    exact face ..
  have a := sum_le_sum (s := univ) (fun x _ => p x)
  simp only [sum_add_distrib,sum_swap] at a
  change change u (insert i s) + change u (insert i s) ≤
    change u s + change u s + change u {i} + change u {i} at a
  linarith

theorem many (s : Finset V) :
    change u s ≤ ∑ i ∈ s, change u {i} := by
  induction s using Finset.induction_on with
  | empty => simp [change,distance,exchange]
  | @insert i s h ih =>
    rw [sum_insert h,add_comm]
    exact (insertion u h).trans (add_le_add_right ih _)

end ClockNetwork.Program
