import TorusClipInvariant
import TorusClipSectionMap
import TorusAntiWickLimits

/-! # Self-adjoint locally exact Hamiltonians on the full charge-zero Hilbert space -/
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

open AntiWick.Infinite (End physical physical_norm physical_distance)
variable (ha : Window u a)

def Window.major (ha : Window u a) := Classical.choose ha.bounded

theorem Window.estimate (ha : Window u a) (hd : d ∈ domain s a) :
    |u.H d| ≤ ha.major := Classical.choose_spec ha.bounded _ hd

variable {r : ℝ}

theorem global_bound (hr : |r-s| ≤ a) (m : ℝ) (z : Labels) :
    |symbol b ρ ha m r z| ≤ ha.major :=
  ha.estimate (data_mem b ρ ha.pos hr m z)

theorem section_bound (hr : |r-s| ≤ a) (S : Finset Site) (m : ℝ) (z : Labels) :
    |part b ρ ha S m r z| ≤ ha.major :=
  ha.estimate (cutoff_mem S (data_mem b ρ ha.pos hr m z))

def op (ha : Window u a) (hr : |r-s| ≤ a) : End :=
  physical (symbol b ρ ha b.unit r) (symbol_measurable b ρ ha hr b.unit)
    (global_bound b ρ ha hr b.unit) (invariant b ρ ha hr)

def sectionOp (ha : Window u a) (S : Finset Site) (hr : |r-s| ≤ a) : End :=
  physical (part b ρ ha S b.unit r) (section_measurable b ρ ha hr S b.unit)
    (section_bound b ρ ha hr S b.unit) (section_invariant b ρ ha hr S)

theorem selfAdjoint (hr : |r-s| ≤ a) : IsSelfAdjoint (op b ρ ha hr) :=
  AntiWick.Infinite.physical_selfAdjoint _ _ _ _

theorem section_selfAdjoint (S : Finset Site) (hr : |r-s| ≤ a) :
    IsSelfAdjoint (sectionOp b ρ ha S hr) :=
  AntiWick.Infinite.physical_selfAdjoint _ _ _ _

theorem op_norm (hr : |r-s| ≤ a) : ‖op b ρ ha hr‖ ≤ ha.major :=
  physical_norm _ _ _ _

#print axioms selfAdjoint
#print axioms section_selfAdjoint
#print axioms op_norm

end ADM.Quantum.TorusAtlas.Clip
