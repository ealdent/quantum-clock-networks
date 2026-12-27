import Formal.ClockUnitaryAverageActions

/-!
Compactness turns a bound on a closed mixture into a bound at a single physical choice of basis.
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
open scoped Kronecker
variable {Y : Type} [Fintype Y]

theorem bases (Z : Type) [Fintype Z] : IsCompact {U : Mat Z | BasisChange U} := by
  have e : IsClosed {U : Mat Z | BasisChange U} :=
    isClosed_eq ((continuous_id.matrix_conjTranspose).mul continuous_id) continuous_const
  apply (isCompact_closedBall (0 : Mat Z) ‖(1:Mat Z)‖).of_isClosed_subset e
  intro U h
  have q : ‖U‖^2 = ‖(1:Mat Z)‖^2 := by
    rw [← trace_norm,← trace_norm,show U.conjTranspose*U = 1 from h,
      Matrix.conjTranspose_one,one_mul]
  rw [Metric.mem_closedBall,dist_zero_right]
  nlinarith [norm_nonneg (1:Mat Z)]

omit [Fintype Z] [Fintype Y] in
theorem kron {X : Type} [TopologicalSpace X] {f : X → Mat Z} {g : X → Mat Y}
    (a : Continuous f) (b : Continuous g) :
    Continuous (fun x => f x ⊗ₖ g x) :=
  continuous_matrix fun i j => (a.matrix_elem i.1 j.1).mul (b.matrix_elem i.2 j.2)

theorem actual (m : B ∈ mixes G A) (k : IsCompact G) (h : Actions G) (T : Operator Z) :
    ∃ U ∈ G, probability T (changeBasis U A) ≤ probability T B := by
  have c : Continuous (fun U => probability T (changeBasis U A)) :=
    Complex.continuous_re.comp (((continuous_const (y:=mat T)).mul
      ((continuous_id.mul continuous_const).mul continuous_id.matrix_conjTranspose)).matrix_trace)
  obtain ⟨U,p,t⟩ := k.exists_isMinOn ⟨1,h.id⟩ c.continuousOn
  exact ⟨U,p,guarantee m T fun _ v => t v⟩

theorem pair_compact (Z : Type) [Fintype Z] : IsCompact (pairs Z) := by
  have k : pairs Z = (fun U => U ⊗ₖ U) '' {U : Mat Z | BasisChange U} := by
    ext R
    simp [pairs,eq_comm]
  rw [k]
  exact (bases Z).image (kron continuous_id continuous_id)

end ClockNetwork.UnitaryAverage
