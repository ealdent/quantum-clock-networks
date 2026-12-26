import Formal.ClockInterveneFrontierSource

/-! Recombine the clock indices from one matrix index with the meter indices from the other. On contributing entries of a stationary product each such recombination is injective. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
abbrev Joint (A B : Type) := Duo (A × B)
def mix (u v : Joint A B) : Joint A B :=
  ((u.1.1,v.1.2),(u.2.1,v.2.2))

def sameShell (G : X → ℝ) (u v : Duo X) :=
   G u.1 = G u.2 ∧ G v.1 = G v.2 ∧ G u.1 = G v.1

theorem symmetric {G : X → ℝ} {u v : Duo X} (e : sameShell G u v) : sameShell G v u :=
  ⟨e.2.1,e.1,e.2.2.symm⟩

def supported (G : X → ℝ) (E : Table (Duo X)) := ∀ u v, ¬ sameShell G u v → E u v = 0

def compatible (h : A → ℝ) (k : B → ℝ) (u v : Joint A B) :=
   sameShell (sumLaw h k) u v ∧ h u.1.1 + h u.2.1 = h v.1.1 + h v.2.1

variable {h : A → ℝ} {k : B → ℝ} {u v x y : Joint A B}
theorem reverse (e : compatible h k u v) : compatible h k v u :=
  ⟨symmetric e.1,e.2.symm⟩

theorem energy_at (e : compatible h k u v) :
    first (sumLaw h k) (mix u v) = 2 * sumLaw h k u.1 := by
  rcases e with ⟨⟨a,b,c⟩,p⟩
  simp only [first,sumLaw,mix] at *
  linarith

theorem recover (p : Function.Injective h) (q : Function.Injective k)
    (a : compatible h k u v) (b : compatible h k x y) (z : mix u v = mix x y) :
    u = x ∧ v = y := by
  have r := energy_at a
  rw [z,energy_at b] at r
  have i : u.1.1 = x.1.1 := congrArg (fun t => t.1.1) z
  have j : u.2.1 = x.2.1 := congrArg (fun t => t.2.1) z
  have l : v.1.2 = y.1.2 := congrArg (fun t => t.1.2) z
  have m : v.2.2 = y.2.2 := congrArg (fun t => t.2.2) z
  rcases a with ⟨⟨a,b₁,c⟩,_⟩
  rcases b with ⟨⟨d,e,f⟩,_⟩
  simp only [sumLaw,i,j,l,m] at a b₁ c d e f r
  exact ⟨Prod.ext (Prod.ext i (q (by linarith))) (Prod.ext j (q (by linarith))),
    Prod.ext (Prod.ext (p (by linarith)) l) (Prod.ext (p (by linarith)) m)⟩

def crossed (R : Table (Joint A B)) :=
  ∀ u v, 2 * ‖R u v‖ ≤ (R (mix u v) (mix u v)).re + (R (mix v u) (mix v u)).re

theorem transpose {T : Table X} (s : Positive T) : Positive (fun i j => T j i) := by
  obtain ⟨D,d,v,p⟩ := s
  refine ⟨D,d,fun i j => conj (v i j),?_⟩
  intro i j
  simp only [p,starRingEnd_self_apply]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem product_bound [Fintype A] [Fintype B] {R : Table (Joint A B)}
    (i : Menu.separateInputs R) : crossed R := by
  obtain ⟨ρ,τ,r,s,rfl⟩ := i
  have t := times_pos (lift_pos r.gram (fun p : Joint A B => (order p).1))
    (lift_pos (transpose s.gram) (fun p : Joint A B => (order p).2))
  intro u v
  exact entry_bound t (mix u v) (mix v u)
end Frontier

end ClockNetwork.Intervene.Visibility
