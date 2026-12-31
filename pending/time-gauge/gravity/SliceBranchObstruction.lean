import SliceBranchClosure

/-! # A uniform obstruction at every finite bin count for the full-range meter -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Branch
open Quantum Quantum.Osgood.Pair
open Quantum.AntiWick.Infinite (End neutral)
open Quantum.Motion
open Quantum.AntiWick.Infinite.Packet (Localized)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.Osgood (UniformZero packetState)
variable {s c a p₁ p₂ T₁ T₂ ε₁ ε₂ η δ D t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}
  (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
open Sample.Binary (weights site)
variable {h : ℝ} {n : ℕ} (b : Gauge u) (ρ : TorusQuantum.Width)
/-- This is a norm bound on the coefficient of the bracket defect.
The geometric differential factor and h² are separate. -/
theorem obstruction (w : Window u a) (hs : Distinct.Separated q₁ q₂)
    (hh : 0 < h) (hn : 0 < n) :
    let F := Multi.vacuum q₁ q₂ b
    let K := meter a ρ j p₁ p₂ h
    let E := Vote.effect K n
    let P := Sharp.projection a ρ j p₁ p₂ h
    Closes F P h ∧ Commute P E ∧ ¬ Closes F E h ∧
      3/16 ≤ ‖E-E^2‖ ∧ (∀ R : End, IsStarProjection R → 1/4 ≤ ‖E-R‖) ∧
      (Odd n → ‖E-E^2‖ = 1/4 ∧ ∀ R : End, IsStarProjection R → 1/2 ≤ ‖E-R‖) := by
  intro F K E P
  have hz := Dark.approximate_zero ρ j w.pos (Distinct.kicks_ne hs) hh
  have ha : IsSelfAdjoint K := hermitian _ _ _ _ _ _
  have hc : ‖K‖ ≤ 1 := contraction _ _ _ _ _ _
  have he : 3/16 ≤ ‖E-E^2‖ := Vote.defect ha hc hz hn
  refine ⟨ideal ρ _ _ _ _ _ _,Vote.commutes ha n,?_,he,fun _ hR =>
    Vote.distance ha hz hR hn,fun ho =>
    ⟨Vote.defect_odd ha hc hz ho,fun _ hR => Vote.distance_odd ha hz hR ho⟩⟩
  intro hclose
  have hz' : ‖(0 : End)‖ ≤ (0:ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ le_rfl
    intro x
    simp
  rw [sq,(closes_iff q₁ q₂ b hs hh.ne').mp hclose,sub_self] at he
  exact (by norm_num : ¬ (3:ℝ)/16 ≤ 0) (he.trans hz')
#print axioms obstruction

end Branch

end ADM.Slice
