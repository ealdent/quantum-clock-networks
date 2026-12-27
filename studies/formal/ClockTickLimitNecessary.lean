import Formal.ClockTickLimitPacking

/-!
A calibrated label reader is any POVM with the Kronecker delta as its full confusion matrix. Even unrestricted effects require pairwise orthogonality.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TickLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open BinarySign (mat op)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {ρ σ : Mat Z} {U : I → Mat Z}
variable {A B : Mat Z} {H F : Z → ℝ} {s t : ℝ} {m d r : ℕ} {i j : I} {x y : Z}
variable {T : Operator Z} {M : I → Operator Z}


def Reads (M : I → Operator Z) (U : I → Mat Z) :=
  Reservoir.POVM M ∧ ∀ i j, probability (M i) (U j) = if i = j then 1 else 0

theorem separates (a : State A) (b : State B) (g : Effect T)
    (p : probability T A = 1) (q : probability T B = 0) :
    A * B = 0 := by
  have h := (Batch.kills a.positive (Abstain.complement g)).mp
    (by rw [Epoch.other a,p,sub_self])
  have k := (Batch.kills b.positive g).mp q
  ext x y : 1
  let u := fun i => A i x
  let v := fun i => B i y
  have w : T u = u := by
    have f : u - T u = 0 := h x
    exact (sub_eq_zero.mp f).symm
  have l : T v = 0 := k y
  have e := g.herm u v
  rw [w,l] at e
  have d : dot u v = 0 := e.symm.trans (by simp [dot])
  rw [Matrix.mul_apply,Matrix.zero_apply,← d]
  unfold dot
  exact sum_congr rfl fun j _ => by
    rw [show conj (u j) = A x j from a.positive.isHermitian.apply x j]

theorem apart (h : Readings ρ U) (q : Reads M U) : Apart U := by
  intro i j n
  exact separates (h.state i) (h.state j) (q.1.1 i)
    ((q.2 i i).trans (if_pos rfl)) ((q.2 i j).trans (if_neg n))

theorem necessary (p : 0 < Fintype.card I) (h : Readings ρ U) (q : Reads M U) :
    (Fintype.card I:ℝ)*diagonalMass ρ ≤ purity ρ :=
  packing p h (apart h q)

end ClockNetwork.TickLimit
