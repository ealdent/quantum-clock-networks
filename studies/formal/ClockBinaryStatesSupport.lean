import Formal.ClockBinaryStatesPool

/-!
The two matrices are supported in complementary eigenspaces
of the same projector. Their product vanishes. The ideal test
would therefore discriminate them perfectly.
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

theorem supported (q : Sharp P) (b : Bool) :
    LinearMap.toMatrix' P * pooled L b = if b then pooled L b else 0 := by
  have aux (t : Ticket n) :
      LinearMap.toMatrix' P * (given L b t • ray (vector L t)) =
        if b then given L b t • ray (vector L t) else 0 := by
    by_cases g : given L b t = 0
    · simp [g]
    rw [Matrix.mul_smul,ray,Matrix.mul_vecMulVec,LinearMap.toMatrix'_mulVec,label L q,
      (active L g).1]
    cases b
    · simp
    rfl
  rw [pooled,Matrix.mul_sum]
  simp_rw [aux]
  cases b <;> simp

theorem exclude (q : Sharp P) (i j : Ticket n) (d : i.2.2 = false) (e : j.2.2 = true) :
    dot (vector L i) (vector L j) = 0 := by
  have a := q.herm (vector L i) (vector L j)
  rw [label L q,label L q,d,e] at a
  simpa [dot] using a

theorem disjoint (q : Sharp P) : pooled L false * pooled L true = 0 := by
  rw [pooled,pooled,Matrix.sum_mul]
  apply sum_eq_zero
  intro i _
  rw [Matrix.mul_sum]
  apply sum_eq_zero
  intro j _
  by_cases h : given L false i = 0
  · simp [h]
  by_cases g : given L true j = 0
  · simp [g]
  rw [Matrix.smul_mul,Matrix.mul_smul,orthogonal (exclude L q i j (active L h).1
    (active L g).1),smul_zero,smul_zero]

end ClockNetwork.BinaryStates
