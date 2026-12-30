import TorusClipLimit

/-! # A continuous Hamiltonian family on the clock interval with constant continuation -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

variable (ha : Window u a)

def time (s a r : ℝ) := max (s-a) (min (s+a) r)

theorem time_cont (s a : ℝ) : Continuous (time s a) := by unfold time; fun_prop

theorem time_mem (ha : 0 < a) (s r : ℝ) : |time s a r - s| ≤ a := by
  rw [time,abs_le]
  have h := le_max_left (s-a) (min (s+a) r)
  have k : max (s-a) (min (s+a) r) ≤ s+a :=
    max_le (by linarith) (min_le_left _ _)
  constructor <;> linarith

theorem time_eq {r : ℝ} (hr : |r-s| ≤ a) : time s a r = r := by
  obtain ⟨h,k⟩ := abs_le.mp hr
  rw [time,min_eq_right (by linarith),max_eq_right (by linarith)]

def energy (ha : Window u a) (r : ℝ) := op b ρ ha (time_mem ha.pos s r)

def finite (ha : Window u a) (S : Finset Site) (r : ℝ) :=
  sectionOp b ρ ha S (time_mem ha.pos s r)

theorem energy_eq {r : ℝ} (hr : |r-s| ≤ a) : energy b ρ ha r = op b ρ ha hr := by
  unfold energy
  congr 1
  exact time_eq hr

theorem energy_limit :
    ∀ ε > 0, ∀ᶠ S in atTop, ∀ (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (r : ℝ),
      ‖finite b ρ ha S r - energy b ρ ha r‖ < ε := by
  intro ε hε
  filter_upwards [op_limit ha ε hε] with S hS b ρ r
  exact hS _ _ _ (time_mem ha.pos s r)

#print axioms energy_eq
#print axioms energy_limit

end ADM.Quantum.TorusAtlas.Clip
