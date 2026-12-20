import Formal.ClockBatchReadEffect

/-!
For any compact frame action, the fixed signed mean has no greater Helstrom bias than the best worst-frame bias. A sign measurement on the fixed mean already commutes with every frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ParityRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {A B C D U : Mat X} {K L M N V : Mat Y}
variable {E P : Operator X} {Q : Operator Y} {T : Operator (X × Y)}
variable {G : Set (Mat X)} {H : Set (Mat Y)} {a b : ℝ}

def Ceiling (G : Set (Mat X)) (D : Mat X) (a : ℝ) :=
  ∀ T : Operator X, Effect T → ∃ U ∈ G, probability T (changeBasis U D) ≤ a

theorem hermitian (h : D.IsHermitian) (m : A ∈ mixes G D) : A.IsHermitian := by
  let S := {R : Mat X | Rᴴ = R}
  have c : IsClosed S := isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  change A ∈ S
  apply closure_minimal _ c m
  apply convexHull_min
  · rintro _ ⟨U,_,rfl⟩
    change (changeBasis U D)ᴴ = changeBasis U D
    rw [changeBasis,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,h.eq,mul_assoc]
  intro R p B q u v _ _ _
  change (_ + _ : Mat X)ᴴ = _
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,
    star_trivial,star_trivial,show Rᴴ = R from p,show Bᴴ = B from q]

theorem traceless (g : Actions G) (z : D.trace = 0) (m : A ∈ mixes G D) : A.trace = 0 := by
  have q : Fixed G (1 : Mat X) := fun _ _ => Commute.one_right _
  simpa only [one_mul,z] using UnitaryAverage.pairing q g m

theorem bounded (g : Actions G) (h : D.IsHermitian) (m : A ∈ mixes G D)
    (v : Fixed G A) (c : Ceiling G D a) :
    BinarySign.positive (hermitian h m) ≤ a := by
  have u := hermitian h m
  have k : Fixed G (mat (BinarySign.choice u)) :=
    fun W p => BinarySign.commutes_matrix u (v W p)
  obtain ⟨r,e,_⟩ := BinarySign.optimal u
  obtain ⟨W,p,b⟩ := c _ r
  unfold mat at k
  rw [← e,probability,UnitaryAverage.pairing k g m]
  rwa [probability,UnitaryAverage.unchanged k g p] at b

end ClockNetwork.ParityRead
