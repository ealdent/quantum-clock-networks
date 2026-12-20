import Formal.ClockPortSetBuild

/-!
A counting rule for any nonempty family, with the same lower bound for arbitrary joint effects and the same upper bound for a single conserved reader on three prescribed dates.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortSet
open Readout Resonance Register Offset Apparatus Grouped

open PortPoly (Witness skew overlap quadratic)
open PortRead (Joint Reads Margin JointMargin SignTest)
open scoped Real
open Polynomial
variable {P : ℝ[X]} {m n : ℕ} {S : Set ℝ} {x y t : ℝ} {s : Finset ℝ}
variable {l : List ℝ}
open PortCut (minor side Active Ordered changes candidates)
variable {T : Set ℝ} {k : ℕ} {z : ℝ}

def Feasible (S : Set ℝ) (n : ℕ) :=
  Separated S ∧ 3 ≤ n ∧ Bound S ((n-3)/2)

theorem polynomial (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty) (n : ℕ) :
    SignTest S n ↔ Feasible S n := by
  constructor
  · intro r
    refine ⟨necessary s r,PortRead.minimum e r,?_⟩
    obtain ⟨P,w,g⟩ := r
    intro x l u v
    have d := PortCut.required w u (fun y h => g _ (v h))
    omega
  rintro ⟨d,p,c⟩
  obtain ⟨P,w,g,_⟩ := build d e c
  exact ⟨P,w.raise (by omega),g⟩

theorem strict (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (h : t ∈ Set.Ioo (0:ℝ) π) (n : ℕ) :
    (Reads S n ↔ Feasible S n) ∧ (Joint S t n ↔ Feasible S n) := by
  obtain ⟨a,b⟩ := PortRead.criterion s e h n
  exact ⟨a.trans (polynomial s e n),b.symm.trans (polynomial s e n)⟩

theorem uniform (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (h : t ∈ Set.Ioo (0:ℝ) π) (n : ℕ) :
    (Margin S n ↔ Feasible (closure S) n) ∧ (JointMargin S t n ↔ Feasible (closure S) n) := by
  obtain ⟨a,b⟩ := PortRead.uniform s e h n
  have f := polynomial (closure_minimal s isClosed_Icc) (e.mono subset_closure) n
  exact ⟨a.trans f,b.symm.trans f⟩

theorem finite_budget (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (h : t ∈ Set.Ioo (0:ℝ) π) :
    (∃ n, Reads S n) ↔ Separated S ∧ ∃ k, Bound S k := by
  constructor
  · rintro ⟨n,r⟩
    obtain ⟨a,_,b⟩ := (strict s e h n).1.mp r
    exact ⟨a,_,b⟩
  rintro ⟨a,k,b⟩
  exact ⟨2*k+3,(strict s e h _).1.mpr ⟨a,by omega,by rw [show (2*k+3-3)/2=k by omega];exact b⟩⟩

end ClockNetwork.PortSet
