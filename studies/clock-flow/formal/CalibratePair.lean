import ClockFlow.CalibrateBlocks

/-! Two stationary inputs suffice for every stationary prediction.
If energy belongs to the candidate algebra this is the exact boundary. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}
open scoped MatrixOrder
variable {P : Type*} {f g : P → Operator I}
open GroundRelation
variable {e : I → ℝ} {x : I → ℂ} {i j : I}

def probes (e : I → ℝ) : Bool → Operator I
  | false => energy separated
  | true => connectedState e

theorem probes_valid [Nonempty I] (e : I → ℝ) (b : Bool) :
    density (probes e b) ∧ Commute (energy e) (probes e b) := by
  cases b
  · refine ⟨separated_density I,energy_test.mpr ?_⟩
    intro i j h
    by_cases n : i=j
    · rw [n]
    exact (h (diagonal_apply_ne _ n)).elim
  exact ⟨connected_density e,energy_test.mpr fun _ _ h => connected_support.mp h⟩

theorem probe_labels [Nonempty I] (e : I → ℝ) : distinguishes (probes e) :=
  fun _ _ n => ⟨false,occupations separated,rfl,separated_injective.ne n⟩

theorem probe_suffices [Nonempty I] (s : Commute (energy e) A) :
    predictable D H (probes e) A := by
  intro Z z
  have m := (residual.mp z).2
  have k := diagonal_form (probe_labels e) m
  have w := graph_symmetry.mp (k ▸ m)
  rw [k]
  exact (diagonal_test.mpr fun i j p =>
    w i j (.edge true (connected_support.mpr (energy_test.mp s i j p)))).symm

theorem probe_limit [Nonempty I] {g : Bool → Operator I} (h : energy e ∈ options D H)
    (t : table D H (probes e) g U) :
    (forecasts D H (probes e) g A).Countable ↔ Commute (energy e) A := by
  rw [forecast_count t]
  exact ⟨stationary_limit (energy_herm e) h (fun b => (probes_valid e b).2),probe_suffices⟩

end ClockFlow.Conserving
