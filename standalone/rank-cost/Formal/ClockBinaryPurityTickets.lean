import Formal.ClockBinaryPurityStrict

/-!
Use the second endpoint from two visible transitions. When
they are orthogonal both before and after projection, they
certify strict mixedness for both labels in one exam.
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

def apart (U V : Link H P) := dot U.v V.v = 0 ∧ dot (P U.v) (P V.v) = 0

theorem orthogonal (q : Sharp P) (i j : Fin n) (e : apart (L i) (L j)) (b : Bool) :
    dot (vector L (i,false,b)) (vector L (j,false,b)) = 0 := by
  have h : dot ((L i).v) (P (L j).v) = 0 := by rw [← q.twice,q.herm,e.2]
  simp only [vector,endAt,Challenge.unit,Bool.false_eq_true,if_false,dot_scale_l,
    dot_scale_r]
  cases b
  · simp only [Challenge.piece,Bool.false_eq_true,if_false,dot_sub_l,dot_sub_r,e.1,e.2,
      ← q.herm (L i).v (L j).v,h,sub_zero,mul_zero]
  simp [Challenge.piece,e.2]

theorem live (s : SymmetricOp H) (p : 0 < n) (g : Storage.independent L)
    (i : Fin n) (b : Bool) : 0 < given L b (i,false,b) := by
  have h : (L i).gap ≠ 0 := by
    intro t
    have z := g (fun j => if j=i then 1 else 0) (by simp [ite_mul,t]) i
    simp at z
  refine div_pos ?_ (BinaryStates.prior_pos L s p g b)
  rw [allocation,if_pos rfl,Challenge.draw,Challenge.chance]
  exact div_pos (div_pos (div_pos (split_positive s (L i) h b)
    (weight_pos (L i) false)) (by norm_num)) (Nat.cast_pos.mpr p)

theorem both (s : SymmetricOp H) (q : Sharp P) (p : 0 < n) (g : Storage.independent L)
    (i j : Fin n) (e : apart (L i) (L j)) (b : Bool) :
    purity (pooled L b) < 1 :=
  strict L (BinaryStates.prior_pos L s p g b) (live L s p g i b)
    (live L s p g j b) (orthogonal L q i j e b)

end ClockNetwork.BinaryPurity
