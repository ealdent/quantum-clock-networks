import Formal.ClockSelectorBasis

/-!
A constraint contributes T†T to a static Hamiltonian. Adjoint
composition in reverse order keeps both the quadratic form
and the conservation claim valid on the full space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

structure Test (Y : Type) [Fintype Y] where
  act : Operator Y
  back : Operator Y
  adj : ∀ u v, dot u (act v) = dot (back u) v

namespace Test
open scoped ComplexConjugate
variable (A B : Test Y) (G : Operator Y)

def square := A.back * A.act
def cost (u : Y → ℂ) := weight (A.act u)
def Conserves := Commute A.act G ∧ Commute A.back G

def first : Test Y where
  act := B.act * A.act
  back := A.back * B.back
  adj u v := (B.adj u (A.act v)).trans (A.adj _ _)

def plain (F : Operator Y) (p : SymmetricOp F) : Test Y where
  act := F
  back := F
  adj := p

def pass (Y : Type) [Fintype Y] := plain (1 : Operator Y) (fun _ _ => rfl)
def none (Y : Type) [Fintype Y] := plain (0 : Operator Y) (by
  intro u v; simp [dot])

theorem other (u v : Y → ℂ) : dot u (A.back v) = dot (A.act u) v := by
  rw [← dual _ u,← A.adj,dual]

theorem first_act (v : Y → ℂ) : (A.first B).act v = B.act (A.act v) := rfl
theorem first_back (v : Y → ℂ) : (A.first B).back v = A.back (B.back v) := rfl

theorem keeps (p : A.Conserves G) (q : B.Conserves G) : (A.first B).Conserves G :=
  ⟨q.1.mul_left p.1,p.2.mul_left q.2⟩

theorem compatible (p : A.Conserves G) : Commute A.square G := p.2.mul_left p.1

theorem form (u v : Y → ℂ) : dot u (A.square v) = dot (A.act u) (A.act v) :=
  A.other u (A.act v)

theorem symmetric : SymmetricOp A.square := by
  intro u v
  rw [A.form,← dual v (A.square _),A.form,dual]

theorem diagonal (v : Y → ℂ) : dot v (A.square v) = (A.cost v:ℂ) := by
  rw [A.form,dot_self]; rfl

theorem nonneg (v : Y → ℂ) : 0 ≤ A.cost v := weight_nn _

theorem zero (v : Y → ℂ) : A.cost v = 0 ↔ A.act v = 0 := weight_zero _

end Test

variable (F : Operator Y) (h : SymmetricOp F) (i : Fin m)

def atCell := Test.plain (onSite F i) (onSite_sym F h i)
theorem cell_keeps (G : Operator Y) (p : Commute F G) :
    (atCell F h i).Conserves (copies G (Fin m)) :=
  ⟨conserves G F i p,conserves G F i p⟩

end ClockNetwork.Selection
