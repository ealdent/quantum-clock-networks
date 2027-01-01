import SliceMultiPhysical
import SliceHorizontal
import SliceSignalRead
import SliceDistinct

/-! # Two independent Einstein launches on a common family of horizontal slices -/
noncomputable section
namespace ADM.Slice.Multi
open Filter Set Pair
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.Motion (Launch)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {s c a p₁ T₁ ε₁ p₂ T₂ ε₂ r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ₁ γ₂ : ℝ → Quantum.TorusAtlas.State}
  (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂) (b : Gauge u)

/-- The two metrics are those of the unshifted solutions themselves. -/
def vacuum : Bool → Frame
  | false => Einstein.segmentFrame b (Signal.segment q₁)
  | true => Einstein.segmentFrame b (Signal.segment q₂)

theorem horizontal_mem (ht : |t| ≤ min T₁ T₂) (x : X) :
    jet (horizontal t) x ∈ common (vacuum q₁ q₂ b) := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  rintro (_|_)
  · exact Einstein.segment_jet b (Signal.segment q₁) h₁ x
  · exact Einstein.segment_jet b (Signal.segment q₂) h₂ x

theorem horizontal_good (i₀ : Bool) (ht : |t| ≤ min T₁ T₂) (S : Finset X) :
    Good (chart (vacuum q₁ q₂ b) i₀) S (horizontal t) :=
  fun _ _ => Eventually.of_forall fun x =>
    ⟨(horizontal_smooth t).contDiffAt,horizontal_mem q₁ q₂ b ht x⟩

theorem horizontal_connected (i₀ : Bool) (hr : |r| ≤ min T₁ T₂) (ht : |t| ≤ min T₁ T₂)
    (S : Finset X) :
    Connected (chart (vacuum q₁ q₂ b) i₀) S (horizontal r) (horizontal t) := by
  apply Relation.EqvGen.rel
  refine ⟨horizontal,r,t,rfl,rfl,?_⟩
  intro z hz
  have hm : z ∈ Icc (-(min T₁ T₂)) (min T₁ T₂) :=
    uIcc_subset_Icc (abs_le.mp hr) (abs_le.mp ht) hz
  exact ⟨Einstein.horizontal_plot S z,horizontal_good q₁ q₂ b i₀ (abs_le.mpr hm) S⟩

theorem horizontal_evaluate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : Bool → Op E} {h : ℝ} (i₀ : Bool) (S : Finset X) (hh : h ≠ 0)
    (hp : ∀ i k, P i * P k = if i = k then P i else 0) (hs : ∑ i, P i = 1)
    (hr : |r| ≤ min T₁ T₂) (ht : |t| ≤ min T₁ T₂) :
    evaluate (vacuum q₁ q₂ b) i₀ P S h (horizontal r) =
      evaluate (vacuum q₁ q₂ b) i₀ P S h (horizontal t) :=
  evaluate_same hh hp hs (horizontal_connected q₁ q₂ b i₀ hr ht S)

/-- The spacetime Ricci equation is inherited on each branch independently.
No equation is imposed on an average of the metrics. -/
theorem vacuum_ricci (ht : |t| ≤ min T₁ T₂) (x : X) (v w : V) :
    Quantum.TorusAtlas.Spacetime.Geometry.ricci b γ₁ t x v w =
      (3*c^2/16) * (vacuum q₁ q₂ b false).g (t,x) v w ∧
    Quantum.TorusAtlas.Spacetime.Geometry.ricci b γ₂ t x v w =
      (3*c^2/16) * (vacuum q₁ q₂ b true).g (t,x) v w := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht
  exact ⟨Einstein.segment_einstein b (Signal.segment q₁) (Signal.charge q₁)
      ((Signal.segment q₁).in_time h₁) x v w,
    Einstein.segment_einstein b (Signal.segment q₂) (Signal.charge q₂)
      ((Signal.segment q₂).in_time h₂) x v w⟩

/-- Equality at the initial slice concerns the spatial block. -/
theorem same_initial (x : X) (i k : I) :
    (vacuum q₁ q₂ b false).g (0,x) (tiltAxis (some i)) (tiltAxis (some k)) =
    (vacuum q₁ q₂ b true).g (0,x) (tiltAxis (some i)) (tiltAxis (some k)) := by
  have he (γ : ℝ → Quantum.TorusAtlas.State) :
      Einstein.ambient b γ (0,x) (tiltAxis (some i)) (tiltAxis (some k)) =
      TorusSpace.eval x (u.q (γ 0) i k) := by
    simpa only [Fiber.covSignal,Fiber.clipped_eq (by simp : |(0:ℝ)| ≤ 1)] using
      Signal.spatial b γ 1 x i k 0
  change Einstein.ambient b γ₁ _ _ _ = Einstein.ambient b γ₂ _ _ _
  rw [he,he,Distinct.same_metric q₁ q₂]

#print axioms horizontal_mem
#print axioms horizontal_connected
#print axioms horizontal_evaluate
#print axioms vacuum_ricci
#print axioms same_initial
end ADM.Slice.Multi
