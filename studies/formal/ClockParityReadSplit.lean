import Formal.ClockParityReadMean

/-!
Split a traceless Hermitian difference into equal-mass positive parts. The spectral sign rule bounds the common mass without assuming a nonzero signal.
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

def Split (D : Mat X) (a : ℝ) :=
  ∃ P N : Mat X, P.PosSemidef ∧ N.PosSemidef ∧ D = P-N ∧
    P.trace = N.trace ∧ P.trace.re ≤ a

theorem parts (h : D.IsHermitian) (z : D.trace = 0) (c : BinarySign.positive h ≤ a) :
    Split D a := by
  let R := Reservoir.energyBasis (BinarySign.symmetric h)
  let P := ∑ i, max (R.energy i) 0 • ray (R.vec i)
  let N := ∑ i, max (-R.energy i) 0 • ray (R.vec i)
  have w : D = P-N := by
    have u := BinarySign.spectral R
    rw [BinarySign.matrix] at u
    rw [u]
    unfold P N
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sub_smul,show max (R.energy i) 0 - max (-R.energy i) 0 = R.energy i by
      cases le_total (R.energy i) 0 with
      | inl q => rw [max_eq_right q,max_eq_left (by linarith)];ring
      | inr q => rw [max_eq_left q,max_eq_right (by linarith)];ring]
  have j : P.trace = N.trace := by
    rw [w,Matrix.trace_sub] at z
    exact sub_eq_zero.mp z
  have r : P.trace.re = BinarySign.positive h := by
    simp only [P,Matrix.trace_sum,Matrix.trace_smul,trace_ray,BinarySign.norm_one,
      Complex.ofReal_one,Complex.real_smul,mul_one,Complex.re_sum,Complex.ofReal_re]
    rfl
  refine ⟨P,N,?_,?_,w,j,r.trans_le c⟩
  · exact Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun i _ =>
      ((ray_psd _).smul (le_max_right (R.energy i) 0)).nonneg)
  exact Matrix.nonneg_iff_posSemidef.mp (sum_nonneg fun i _ =>
    ((ray_psd _).smul (le_max_right (-R.energy i) 0)).nonneg)

theorem mixture (g : Actions G) (h : D.IsHermitian) (z : D.trace = 0) (c : Ceiling G D a) :
    ∃ A ∈ mixes G D, Split A a := by
  obtain ⟨A,m,f⟩ := UnitaryAverage.exists_fixed g D
  exact ⟨A,m,parts (hermitian h m) (traceless g z m) (bounded g h m f c)⟩

end ClockNetwork.ParityRead
