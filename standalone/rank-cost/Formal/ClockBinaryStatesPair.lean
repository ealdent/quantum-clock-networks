import Formal.ClockBinaryStatesRate

/-!
The statement packages physical inputs, perfect separation by
the desired sharp effect, and operational agreement with the
ticket test for every allowed strategy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryStates
open Readout Resonance Register Offset Apparatus Grouped

open Challenge Storage
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

theorem ideal (q : Sharp P) (a : Law (prior L)) (b : Bool) :
    probability P (pooled L b) = if b then 1 else 0 := by
  rw [probability,supported L q]
  cases b
  · simp
  simp [(density L (a.pos true)).normalized]

structure Exam : Prop where
  tickets : Fintype.card (Ticket n) = 4*n
  distribution : Law (prior L)
  states : ∀ b, State (pooled L b)
  support : ∀ b, LinearMap.toMatrix' P * pooled L b = if b then pooled L b else 0
  orthogonal : pooled L false * pooled L true = 0
  separates : ∀ b, probability P (pooled L b) = if b then 1 else 0
  one : ∀ (Y : Type) [Fintype Y] (D : Reader H Y),
    risk (prior L) (pooled L) (probability (induced D)) = D.error L
  all : ∀ (I : Type) [Fintype I] (A : Plan H I), loss L A (prior L) = A.error L
  bound : ∀ (I : Type) [Fintype I] (A : Plan H I),
    charge L ≤ A.capacity * (Real.sqrt (loss L A (prior L)))^n

theorem exam (s : SymmetricOp H) (q : Sharp P) (p : 0 < n)
    (g : Storage.independent L) : Exam L := by
  have a := original L s q p g
  exact ⟨Challenge.number,a,fun b => density L (a.pos b),supported L q,disjoint L q,
    ideal L q a,fun _ _ D => single L a.pos D,fun _ _ A => identical L a.pos A,
    fun _ _ A => expected L A s q g p⟩

theorem every_rank (s : SymmetricOp H) (q : Sharp P) (p : 0 < RankCost.rank H P) :
    ∃ L : Fin (RankCost.rank H P) → Link H P, Storage.independent L ∧ Exam L ∧
      Rate L (fun x => (Real.sqrt x)^(RankCost.rank H P)) := by
  obtain ⟨L,g⟩ := RankCost.links s P
  exact ⟨L,g,exam L s q p g,rate L s q p g rfl⟩

end ClockNetwork.BinaryStates
