import ClockFlow.PairBlock
import ClockFlow.PairRoot

/-! Products built from edge swaps and controlled single-site
unitaries. An edge is allowed in both directions in an undirected lab. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Finset Rungs Cells
variable {n : ℕ}

def pull (e : Word n → Word n) : Table n :=
  Matrix.of fun s t => if e s=t then 1 else 0

theorem pull_row (e : Word n → Word n) (v : Word n → ℂ) (s : Word n) :
    (pull e *ᵥ v) s = v (e s) := by
  simp [mulVec,dotProduct,pull,ite_mul]

theorem pull_comp (e f : Word n → Word n) :
    pull e * pull f = pull (fun x => f (e x)) := by
  apply Matrix.ext
  intro i j
  exact pull_row e (fun s => pull f s j) i

theorem pull_id : pull (n := n) id = 1 := by
  apply Matrix.ext
  intro i j
  simp [pull,one_apply]

theorem pull_star {e : Word n → Word n} (h : Function.Involutive e) :
    (pull e)ᴴ = pull e := by
  apply Matrix.ext
  intro i j
  have a : e j=i ↔ e i=j := by constructor <;> rintro rfl <;> exact h _
  simp [pull,a]

theorem pull_rev {e : Word n → Word n} (h : Function.Involutive e) :
    Reversible (pull e) := by
  rw [Reversible,pull_star h,pull_comp,show (fun x => e (e x)) = id from funext h,pull_id]
  exact ⟨rfl,rfl⟩

def exchange (i j : Fin n) (s : Word n) : Word n := fun k => s (Equiv.swap i j k)

theorem exchange_inv (i j : Fin n) : Function.Involutive (exchange i j) := by
  intro s; funext k; simp [exchange]

def readAt (i : Fin n) (s : Word n) := s i

theorem read_away {i j : Fin n} (h : i≠j) : Omits j (readAt i) :=
  fun s b => away s b h

abbrev Links (n : ℕ) := Fin n → Fin n → Prop

def Connected (E : Links n) := ∀ i j, Relation.ReflTransGen E i j

inductive Joint (E : Links n) : Table n → Prop
  | one : Joint E 1
  | swap (i j : Fin n) (a : E i j) : Joint E (pull (exchange i j))
  | controlled (i j : Fin n) (a : E i j) (h : i≠j) (U : Qubit) (r : Reversible U) :
      Joint E (gate j (readAt i) U)
  | mul {U V : Table n} (u : Joint E U) (v : Joint E V) : Joint E (U*V)

variable {E : Links n}

theorem Joint.unit {U : Table n} (u : Joint E U) : Reversible U := by
  induction u with
  | one => exact rev_one
  | swap i j _ => exact pull_rev (exchange_inv i j)
  | controlled i j _ h _ r => exact gate_rev (read_away h) r
  | mul _ _ a b => exact rev_mul a b

theorem Joint.adjoint {U : Table n} (u : Joint E U) : Joint E Uᴴ := by
  induction u with
  | one => rw [conjTranspose_one]; exact Joint.one
  | swap i j a => rw [pull_star (exchange_inv i j)]; exact Joint.swap _ _ a
  | controlled i j a h V r =>
    rw [gate_star (read_away h)]
    exact Joint.controlled _ _ a h _ (rev_adjoint r)
  | mul _ _ a b => rw [conjTranspose_mul]; exact Joint.mul b a

theorem exchange_three (i j k : Fin n) (a : i≠j) (b : i≠k) (c : j≠k) :
    pull (exchange i j) * pull (exchange j k) * pull (exchange i j) =
      pull (exchange i k) := by
  rw [pull_comp,pull_comp]
  congr 1
  funext s x
  unfold exchange
  by_cases w : x=i
  · subst x
    simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm b) (Ne.symm c)]
  by_cases h : x=j
  · subst x
    simp [Equiv.swap_apply_of_ne_of_ne a b,Equiv.swap_apply_of_ne_of_ne (Ne.symm a) c]
  by_cases g : x=k
  · subst x
    simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm b) (Ne.symm c)]
  simp [Equiv.swap_apply_of_ne_of_ne w h,Equiv.swap_apply_of_ne_of_ne h g,
    Equiv.swap_apply_of_ne_of_ne w g]

theorem route {i j : Fin n} (path : Relation.ReflTransGen E i j) :
    Joint E (pull (exchange i j)) := by
  induction path with
  | refl =>
    have a : exchange i i = id := by funext s k; simp [exchange]
    rw [a,pull_id]
    exact Joint.one
  | @tail x y _ e ih =>
    by_cases v : i=y
    · subst y
      have g : exchange i i = id := by funext s k; simp [exchange]
      rw [g,pull_id]
      exact Joint.one
    by_cases w : i=x
    · subst x; exact Joint.swap _ _ e
    by_cases d : x=y
    · subst y; exact ih
    rw [← exchange_three i x y w v d]
    exact (ih.mul (Joint.swap _ _ e)).mul ih

end ClockFlow.TwoSite
