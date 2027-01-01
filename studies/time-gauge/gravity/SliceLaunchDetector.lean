import SliceLaunchAll
import SliceBranchEvery

/-! # The finite physical detector can close only on a single normal field -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Ensemble
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (vacuum vacuum_unit)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Branch (meter hermitian contraction strict)
variable {s c a h δ : ℝ} {u : Atlas s c} {n : ℕ} {F : Fin (n+1) → Frame}
  {i₀ : Fin (n+1)} {K : Quantum.AntiWick.Infinite.End}

/-- The smooth finite clock detector has strictly overlapping bins for
every number of repetitions, even when the two chosen bins are far apart. -/
theorem bins (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (hs : Branch.Faithful.Strict K)
    (i j : Fin (n+1)) :
    Sample.measurement K n i * Sample.measurement K n j ≠ 0 := by
  have hv : vacuum ≠ 0 := norm_ne_zero_iff.mp (by rw [vacuum_unit]; exact one_ne_zero)
  have hj := Branch.Faithful.apply_ne (Branch.Faithful.bin_pos ha hc hs n j hv)
  have hi := Branch.Faithful.apply_ne (Branch.Faithful.bin_pos ha hc hs n i hj)
  intro he
  exact hi (congrArg (fun A : Quantum.AntiWick.Infinite.End => A vacuum) he)

/-- Even a repeated or degenerate list closes only when all the selected
normal fields are identical on the common patch. -/
theorem detector_iff (hh : h ≠ 0) (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hs : Branch.Faithful.Strict K) :
    Exact F i₀ (Sample.measurement K n) h ↔ ∀ i j, Cone.Label F i = Cone.Label F j := by
  have hm := Sample.povm ha hc n
  rw [Cone.exact_iff hm.selfadjoint hm.positive hm.total hh]
  exact ⟨fun ho i j => ho i j (bins ha hc hs i j),fun he i j _ => he i j⟩

theorem fails (hh : h ≠ 0) (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1)
    (hs : Branch.Faithful.Strict K) {q : Fin (n+1) → Entry u a} (b : Gauge u)
    (i₀ : Fin (n+1)) {i j : Fin (n+1)}
    (hd : (q i).j ≠ (q j).j ∨ (q i).p ≠ (q j).p) :
    ∃ k, ¬ Pulse (frames q b) i₀ (Sample.measurement K n) h k := by
  have hm := Sample.povm ha hc n
  by_contra! he
  exact bins ha hc hs i j (orthogonal hm.selfadjoint hm.positive hm.total hh he hd)
#print axioms bins
#print axioms detector_iff
#print axioms fails

end Ensemble

end ADM.Slice
