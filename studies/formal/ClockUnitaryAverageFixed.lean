import Formal.ClockUnitaryAverageOrbit

/-!
A smallest-norm mixture commutes with every allowed transformation. This gives an adversarial average without a choice of distribution on the unitary group.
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

def Fixed (G : Set (Mat Z)) (A : Mat Z) := ∀ U ∈ G, Commute U A

theorem exists_fixed (g : Actions G) (A : Mat Z) :
    ∃ B ∈ mixes G A, Fixed G B := by
  obtain ⟨B,b,m⟩ := (compact g A).exists_isMinOn ⟨A,entry g A⟩ continuous_norm.continuousOn
  refine ⟨B,b,fun U p => ?_⟩
  have q := stays g p b
  have d := (convex G A) b q (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  have t := strict (iso (g.preserves U p) B) (m d)
  change U * B = B * U
  conv_rhs => lhs;rw [t]
  rw [changeBasis,mul_assoc (U*B),g.preserves U p,mul_one]

theorem unchanged (q : Fixed G C) (g : Actions G) (p : U ∈ G) (A : Mat Z) :
    (C * changeBasis U A).trace = (C * A).trace := by
  rw [changeBasis,← mul_assoc,← mul_assoc,← (q U p).eq,mul_assoc U C,
    Matrix.trace_mul_cycle,g.preserves U p,one_mul]

theorem pairing (q : Fixed G C) (g : Actions G) (m : B ∈ mixes G A) :
    (C * B).trace = (C * A).trace := by
  let S := {D : Mat Z | (C * D).trace = (C * A).trace}
  have c : IsClosed S := isClosed_eq (continuous_const.mul continuous_id).matrix_trace
    continuous_const
  apply closure_minimal _ c m
  apply convexHull_min
  · rintro _ ⟨U,p,rfl⟩
    exact unchanged q g p A
  intro D d E e x y _ _ r
  change (C * D).trace = _ at d
  change (C * E).trace = _ at e
  change (C * _).trace = _
  rw [mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_smul,d,e,← add_smul,r,one_smul]

end ClockNetwork.UnitaryAverage
