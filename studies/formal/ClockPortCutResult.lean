import Formal.ClockPortCutBuild

/-!
An exact test for both unrestricted strict success and a uniform advantage on any prescribed short grid. The decision only needs the ordered list of side changes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortCut
open Readout Resonance Register Offset Apparatus Grouped

open PortPoly (Witness skew overlap quadratic)
open PortRead (Joint Reads Margin JointMargin SignTest)
open scoped Real
open Polynomial
variable {P : ℝ[X]} {m n : ℕ} {S : Set ℝ} {x y t : ℝ} {s : Finset ℝ}
variable {l : List ℝ}

def candidates (l : List ℝ) : Set ℝ := {p | p ∈ l}

theorem sign_count (d : Ordered (x::l)) (n : ℕ) :
    SignTest (candidates (x::l)) n ↔ 2*changes x l+3 ≤ n := by
  constructor
  · rintro ⟨P,w,g⟩
    exact required w d g
  intro r
  obtain ⟨P,w,g,_⟩ := build d
  exact ⟨P,w.raise r,g⟩

theorem count (d : Ordered (x::l)) (h : t ∈ Set.Ioo (0:ℝ) π) (n : ℕ) :
    (Reads (candidates (x::l)) n ↔ 2*changes x l+3 ≤ n) ∧
    (JointMargin (candidates (x::l)) t n ↔ 2*changes x l+3 ≤ n) := by
  have e : (candidates (x::l)).Nonempty := ⟨x,by simp [candidates]⟩
  have s : candidates (x::l) ⊆ Set.Icc (0:ℝ) 1 := fun u p => inside (d.1 u p)
  have c : closure (candidates (x::l)) = candidates (x::l) := by
    rw [show candidates (x::l) = ↑(x::l).toFinset by ext;simp [candidates]]
    exact (x::l).toFinset.finite_toSet.isClosed.closure_eq
  have v := (PortRead.uniform s e h n).2
  rw [c] at v
  exact ⟨(PortRead.criterion s e h n).1.trans (sign_count d n),v.symm.trans (sign_count d n)⟩

theorem quartet (h : t ∈ Set.Ioo (0:ℝ) π) (n : ℕ) :
    (Reads (candidates [1/10,4/5,3/10,3/5]) n ↔ 9 ≤ n) ∧
    (JointMargin (candidates [1/10,4/5,3/10,3/5]) t n ↔ 9 ≤ n) := by
  have d : Ordered [1/10,4/5,3/10,3/5] := by
    norm_num [Ordered,Active,minor,min_def,List.pairwise_cons]
  have q := count d h n
  norm_num [changes,side] at q
  exact q

end ClockNetwork.PortCut
