import SplitEnergyNormal
import SplitEnergyExact
import SplitEnergyStable

/-! # Two fixed differential polynomials with divergent divided commutator -/
noncomputable section
namespace ADM.Split.W
open SplitLimit SplitWick TorusSpace Filter SplitADM
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

/-- Infinitesimal simultaneous phase rotation, as a fixed expression. -/
def rotation {κ : Type} [DecidableEq κ] [Fintype κ] (e : Form κ) : Form κ :=
  e.bracket (probeNumber κ)

variable {κ : Type} [DecidableEq κ] [Fintype κ]

theorem rotation_quantum (e : Form κ) (j : ℕ) :
    quantum j (.fork (.leaf e) (.leaf (probeNumber κ))) = action (rotation e) j := by
  rw [(number_safe e).eqn,model_action]
  rfl

def rotatedPair (f : R) : SplitLimit.Tree Slot :=
  .fork (C f) (.leaf (rotation (normal f)))

theorem rotated_quantum (f : R) (j : ℕ) :
    quantum j (rotatedPair f) = quantum j (numberTree f) := by
  change (-Complex.I) • (action (normal f) j * action (rotation (normal f)) j -
    action (rotation (normal f)) j * action (normal f) j) = _
  rw [←rotation_quantum]
  rfl

variable {f : R}
theorem pair_failure (hf : f ≠ 0) :
    Tendsto (fun j => (Grid.gram 1 (quantum j (rotatedPair f) 1)).re) atTop atTop ∧
    (∀ n, Grid.gram 1 ((model n (rotatedPair f)).wick (system n Slot) 1) = 0) ∧
    (∀ j, Grid.gram 1 (action (rotatedPair f).expansion j 1) = 0) ∧
    form (rotatedPair f).expansion 1 1 = 0 := by
  simp only [rotated_quantum]
  exact ⟨(number_failure hf).1,fun n => normal_model_vacuum n f _,
    fun j => normal_target_vacuum f _ j,normal_form_vacuum f _⟩

theorem pair_no_limit (hf : f ≠ 0) (B : Wave.Form Wave.Cube.Frequency Slot) :
    ¬ Wave.Converges (fun j => quantum j (rotatedPair f)) B := by
  simp only [rotated_quantum]
  exact number_no_limit hf B

/-- An exact mixed bracket, followed by a failed mixed bracket. -/
theorem pair_separation (hf : f ≠ 0) :
    Safe (.fork (C f) (.leaf (probeNumber Slot))) ∧
    Wave.Converges (action (normal f)) (form (normal f)) ∧
    Wave.Converges (action (rotation (normal f))) (form (rotation (normal f))) ∧
    ¬ Safe (rotatedPair f) :=
  ⟨number_safe _,converges _,converges _,fun h => pair_no_limit hf _ h.inside⟩

#print axioms rotation
#print axioms rotation_quantum
#print axioms rotatedPair
#print axioms rotated_quantum
#print axioms pair_failure
#print axioms pair_no_limit
#print axioms pair_separation
end ADM.Split.W
