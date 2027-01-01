import SliceConeRigid
import SliceConeSuffices
import SliceLaunchSpot

/-! # Exact classification of fixed finite operator weights in the embedding representation -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cone
open Pair Ensemble
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P : ι → Op E} {F : ι → Frame} {i j i₀ : ι} {z : Jet} {h : ℝ}
  {l : Cov}

/-- The field evaluated over the common patch, including its orientation.
No assertion is made outside that patch. -/
def Label (F : ι → Frame) (i : ι) : ↥(Multi.common F) → V :=
  fun z => (F i).n z.val

def Compatible (F : ι → Frame) (P : ι → Op E) : Prop :=
  ∀ i j, P i * P j ≠ 0 → Label F i = Label F j

omit [CompleteSpace E] in
theorem Compatible.exact (ho : Compatible F P) (ht : ∑ i, P i = 1) (i₀ : ι) (h : ℝ) :
    Exact F i₀ P h :=
  suffices_of_overlap ht (fun i j hn z hz => congrFun (ho i j hn) ⟨z,hz⟩) i₀ h

theorem pulses_iff (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0) :
    (∀ k, Pulse F i₀ P h k) ↔ Compatible F P := by
  constructor
  · intro he i j hn
    funext z
    exact (overlap ha hp ht hh z.property he hn).1
  · exact fun ho => Exact.pulse (ho.exact ht i₀ h)

theorem exact_iff (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0) :
    Exact F i₀ P h ↔ Compatible F P :=
  ⟨fun he => (pulses_iff ha hp ht hh).mp he.pulse,fun ho => ho.exact ht i₀ h⟩

theorem three_tests (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0) :
    Exact F i₀ P h ↔ ∀ k, Pulse F i₀ P h k :=
  (exact_iff ha hp ht hh).trans (pulses_iff ha hp ht hh).symm

theorem geometry (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0) (he : Exact F i₀ P h)
    (hn : P i * P j ≠ 0) (hz : z ∈ Multi.common F) :
    (F i).n z = (F j).n z ∧ (F i).g z.1 = (F j).g z.1 :=
  overlap ha hp ht hh hz he.pulse hn

theorem sharp_iff [DecidableEq ι] (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0)
    (hd : Function.Injective (Label F)) :
    Exact F i₀ P h ↔ ∀ i j, P i * P j = if i = j then P i else 0 := by
  refine ⟨fun he => LaunchJensen.sharp_of_orthogonal ht ?_,fun e => projective e F i₀ h⟩
  intro i j hij
  by_contra hn
  exact hij (hd ((exact_iff ha hp ht hh).mp he i j hn))
#print axioms Compatible.exact
#print axioms pulses_iff
#print axioms exact_iff
#print axioms three_tests
#print axioms geometry
#print axioms sharp_iff

end Cone

end ADM.Slice
