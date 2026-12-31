import TorusCanonicalAutonomousStack
/-! # A single constraint and a readout blind to the phase register -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {φ ι κ τ : Type} [Fintype φ] [Fintype ι] [Fintype κ]
  {A : ι → Type} [∀ i, Fintype (A i)]
variable (m : φ → Program A κ) (label : ∀ j, A j → τ)

abbrev Panel (φ : Type) {ι : Type} (A : ι → Type) := Deck φ (Book A)

def machine : Panel φ A →L[ℂ] Panel φ A := stack (fun i => constraint (m i))

def screen (φ : Type) [Fintype φ] (label : ∀ j, A j → τ) (o : τ) : Panel φ A →L[ℂ] Panel φ A :=
  stack fun _ => mask label o

def record (o : τ) : Panel φ A →L[ℂ] Panel φ A :=
  stack fun i => physical (m i) label o

theorem machine_self : IsSelfAdjoint (machine m) := stack_self fun _ => constraint_self _

theorem machine_positive (x : Panel φ A) : 0 ≤ (⟪x,machine m x⟫_ℂ).re :=
  stack_positive (fun i => constraint_pos (m i)) x

theorem machine_stationary (x : Panel φ A) :
    machine m x = 0 ↔ ∀ i, constraint (m i) (x i) = 0 := stack_zero _ _

theorem record_commute (o : τ) : Commute (record m label o) (machine m) :=
  stack_commute fun i => physical_commute (m i) label o

theorem record_self (o : τ) : IsSelfAdjoint (record m label o) :=
  stack_self fun i => physical_self (m i) label o

theorem record_positive (o : τ) (x : Panel φ A) : 0 ≤ (⟪x,record m label o x⟫_ℂ).re :=
  stack_positive (fun i => physical_positive (m i) label o) x

theorem record_total [Fintype τ] (x : Panel φ A) (hx : machine m x = 0) :
    (∑ o, record m label o) x = x := by
  unfold record
  rw [stack_sum (fun i => physical (m i) label)]
  exact PiLp.ext fun i => (DFunLike.congr_fun (physical_total (m i) label) (x i)).trans
    (sector_fix (m i) ((machine_stationary m x).mp hx i))

/-- The physical observable and an ordinary projective readout
ignoring the phase register agree on all stationary inputs. -/
theorem record_screen (o : τ) (x : Panel φ A) (hx : machine m x = 0) :
    (⟪x,record m label o x⟫_ℂ).re = (⟪x,screen φ label o x⟫_ℂ).re := by
  rw [record,screen,stack_inner,stack_inner]
  exact Finset.sum_congr rfl fun i _ =>
    physical_born (m i) label o ((machine_stationary m x).mp hx i)

#print axioms machine_self
#print axioms machine_positive
#print axioms machine_stationary
#print axioms record_commute
#print axioms record_self
#print axioms record_positive
#print axioms record_total
#print axioms record_screen

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
