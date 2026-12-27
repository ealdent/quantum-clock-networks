import Formal.ClockLagShapeClassify

/-!
Adding ports can never hurt the optimal exponent. Once the cap can realize every monomial up to that lag degree, extra fixed ports cannot improve the exponent.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagShape
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open ShellSign (Allowed)
open OddFlip (clock qubit)
open PortPoly (Lab Witness skew overlap)
open PortCut (Ordered changes candidates)
open LotFrame (Game Ticket Bank)
open LagMoment (Terms Scheme)
open UnitaryClock (total)
open scoped Matrix ComplexConjugate Real Matrix.Norms.Frobenius
variable {I J : Type} [Fintype I] [Fintype J] {L : J → BlindStep.Pattern}
variable {G : Game} {W : Mat Lab} {R : Bank G.pattern}
variable {i j a e m n k N : ℕ} {p t x y u b δ τ : ℝ}
variable {S T : Set ℝ} {l : List ℝ} {f g : ℝ → ℝ → ℝ}
open Polynomial
variable {d : I → Fin 3} {P : ℝ[X]}
open LagPower (Short curve score Guarantee)
variable {U : Set ℝ}

def Best (S U : Set ℝ) (m : ℕ) :=
  (∃ n, Test S U n m) ∧ ∀ k < m, ¬ ∃ n, Test S U n k

theorem compact_test (h : Test S U n m) : Test S U (2*m+3) m := by
  obtain ⟨f,g,y⟩ := h
  have r : Level (2*m+3) m f := by
    clear y
    induction g with
    | one c a v _ z => exact .one c a v (by omega) z
    | add _ _ x y => exact x.add y
  exact ⟨_,r,y⟩

theorem raise (h : Test S U n m) (q : n ≤ N) : Test S U N m := by
  obtain ⟨f,e,r⟩ := h
  exact ⟨_,e.raise q le_rfl,r⟩

theorem monotone (h : Least S U n m) (r : Least S U N k) (b : n ≤ N) : k ≤ m :=
  le_of_not_gt (fun i => r.2 m i (raise h.1 b))

theorem stable (h : Best S U m) (b : 2*m+3 ≤ n) : Least S U n m := by
  obtain ⟨⟨N,v⟩,y⟩ := h
  exact ⟨raise (compact_test v) b,fun k a w => y k a ⟨n,w⟩⟩

theorem detect (h : Least S U n m) (b : 2*(m-1)+3 ≤ n) : Best S U m := by
  refine ⟨⟨n,h.1⟩,?_⟩
  rintro j v ⟨N,z⟩
  exact h.2 j v (raise (compact_test z) (by omega))

theorem saturate (d : Domain S U) (v : Test S U n k) :
    ∃ m ≤ k, Best S U m ∧ ∀ N, 2*m+3 ≤ N → Rate S U N (2*m+3) := by
  have g : ∃ m, ∃ n, Test S U n m := ⟨k,n,v⟩
  have h : Best S U (Nat.find g) := ⟨Nat.find_spec g,fun _ => Nat.find_min g⟩
  exact ⟨_,Nat.find_min' g ⟨n,v⟩,h,fun _ b => sharp d (stable h b)⟩

theorem port_bound (d : Domain S U) (s : Short t) (r : Rate S U n k) :
    LotFrame.Physical S (steps U t) k := by
  obtain ⟨m,_,h,rfl⟩ := (classify d n k).mp r
  exact physical d s (compact_test h.1)

end ClockNetwork.LagShape
