import Formal.ClockCounter

/-!
A local change of spin frame. Construct the undo operation directly
from the conjugate transposes. It is allowed to depend only on the
value displayed at the corresponding hand.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands

variable {A D : Type} [Fintype A] [Fintype D]

open scoped ComplexConjugate

def idle (A : Type) [Fintype A] : Gate A where
  entry i j := if j = i then 1 else 0
  unit j k := by
    simp [apply_ite,eq_comm (a:=k)]

variable (l : Gate A) (r : Gate D)

omit [Fintype D] in
theorem idle_apply (u : A → ℂ) : (idle A).apply u = u := by
  funext i
  simp [Gate.apply,idle,ite_mul]

theorem still (a b : ℕ) (w : Spin A D) : evolve (idle A) (idle D) a b w = w := by
  have p : first (idle A) w = w := funext fun i =>
    congrFun (idle_apply (fun j => w (j,i.2))) i.1
  have q : second (idle D) w = w := funext fun i =>
    congrFun (idle_apply (fun j => w (i.1,j))) i.2
  rw [evolve,Function.iterate_fixed q,Function.iterate_fixed p]

def adj (l : Gate A) (w : A → ℂ) (j : A) := ∑ i, w i * conj (l.entry i j)

omit [Fintype D] in
theorem invert (w : A → ℂ) : adj l (l.apply w) = w := by
  funext j
  simp only [adj,Gate.apply,sum_mul]
  rw [sum_comm]
  have p (i k) : l.entry i k * w k * conj (l.entry i j) =
      l.entry i k * conj (l.entry i j) * w k := mul_right_comm ..
  simp only [p,← sum_mul,l.unit]
  simp [ite_mul]

def back1 (l : Gate A) (u : Spin A D) (i : A × D) :=
  adj l (fun j => u (j,i.2)) i.1

def back2 (r : Gate D) (u : Spin A D) (i : A × D) :=
  adj r (fun j => u (i.1,j)) i.2

def undo (a b : ℕ) (u : Spin A D) := (back2 r)^[b] ((back1 l)^[a] u)

theorem undo_evolve (a b : ℕ) (w : Spin A D) : undo l r a b (evolve l r a b w) = w := by
  have p : Function.LeftInverse (back1 l) (first l : Spin A D → _) :=
    fun u => funext fun i => congrFun (invert l (fun j => u (j,i.2))) i.1
  have q : Function.LeftInverse (back2 r) (second r : Spin A D → _) :=
    fun u => funext fun i => congrFun (invert r (fun j => u (i.1,j))) i.2
  rw [undo,evolve,p.iterate a _,q.iterate b _]

end ClockNetwork.Hands
