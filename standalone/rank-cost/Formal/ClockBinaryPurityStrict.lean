import Formal.ClockBinaryPurityTrace

/-!
Bound every term by its probability, then use strictness at
one pair. The strict bound certifies genuine mixedness in the
full input space independently of any chosen decomposition.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BinaryPurity
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Challenge Storage Selection
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {H P : Operator X} {n : ℕ}
variable (L : Fin n → Link H P)

variable {b : Bool}

theorem strict (p : 0 < prior L b) {i j : Ticket n}
    (u : 0 < given L b i) (v : 0 < given L b j)
    (h : dot (vector L i) (vector L j) = 0) :
    purity (pooled L b) < 1 := by
  let Z (k l : Ticket n) := given L b k * given L b l
  let f (k l : Ticket n) := Z k l * Complex.normSq (dot (vector L l) (vector L k))
  have total : ∑ k, ∑ l, Z k l = 1 := by simp [Z,← mul_sum,BinaryStates.normalized L p]
  have e (k l : Ticket n) : f k l ≤ Z k l := by
    by_cases a : given L b k = 0
    · simp [f,Z,a]
    by_cases d : given L b l = 0
    · simp [f,Z,d]
    apply mul_le_of_le_one_right (mul_nonneg (given_nn L b k) (given_nn L b l))
    have o := Readout.cauchy (vector L l) (vector L k)
    rwa [legal L l (BinaryStates.active L d).2,legal L k (BinaryStates.active L a).2,one_mul] at o
  have y : f j i < Z j i := by
    simpa only [f,h,map_zero,mul_zero] using (mul_pos v u)
  rw [expansion]
  refine lt_of_lt_of_eq (sum_lt_sum (f:=fun k => ∑ l, f k l)
    (fun k _ => sum_le_sum fun l _ => e k l) ?_) total
  exact ⟨j,mem_univ _,sum_lt_sum (fun l _ => e _ l) ⟨i,mem_univ _,y⟩⟩

theorem not_ray (t : purity (pooled L b) < 1) {z : X → ℂ} (w : weight z = 1) :
    pooled L b ≠ ray z := by
  intro h
  rw [h,ray_purity z w] at t
  exact lt_irrefl _ t

end ClockNetwork.BinaryPurity
