import Formal.ClockUnitaryAverageFixed

/-!
Every guarantee for each basis separately also holds after averaging. Pairings with fixed matrices identify the average uniquely.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}

theorem guarantee (m : B ∈ mixes G A) (T : Operator Z) {c : ℝ}
    (h : ∀ U ∈ G, c ≤ probability T (changeBasis U A)) : c ≤ probability T B := by
  let S := {D : Mat Z | c ≤ probability T D}
  have a : Continuous (fun D : Mat Z => probability T D) :=
    Complex.continuous_re.comp
      (((continuous_const (y:=mat T)).mul continuous_id).matrix_trace)
  have b : IsClosed S := isClosed_le continuous_const a
  apply closure_minimal _ b m
  apply convexHull_min
  · rintro _ ⟨U,p,rfl⟩
    exact h U p
  intro D d E e x y i j r
  have k := add_le_add (mul_le_mul_of_nonneg_left (show c ≤ probability T D from d) i)
    (mul_le_mul_of_nonneg_left (show c ≤ probability T E from e) j)
  rw [← add_mul,r,one_mul] at k
  change c ≤ probability T _
  rwa [probability,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_smul,Complex.add_re,Complex.real_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]

theorem adjoint (g : Actions G) (q : Fixed G C) : Fixed G C.conjTranspose := by
  intro U p
  have a := congrArg Matrix.conjTranspose (q U p).eq
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at a
  have k := Matrix.mul_eq_one_comm.mp (g.preserves U p)
  have b := congrArg (fun M => U * M * U) a
  dsimp only at b
  rw [mul_assoc U (C.conjTranspose*U.conjTranspose),mul_assoc C.conjTranspose,
    g.preserves U p,mul_one,← mul_assoc U U.conjTranspose,k,one_mul] at b
  exact b

theorem identify (g : Actions G) (q : Fixed G C)
    (h : ∀ R, Fixed G R → (R*C).trace = (R*A).trace) : C ∈ mixes G A := by
  obtain ⟨B,b,t⟩ := exists_fixed g A
  have z : Fixed G (C-B) := fun U p => (q U p).sub_right (t U p)
  have k := adjoint g z
  have d : C-B=0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by rw [mul_sub,Matrix.trace_sub,h _ k,pairing k g b,sub_self])
  rwa [sub_eq_zero.mp d]

end ClockNetwork.UnitaryAverage
