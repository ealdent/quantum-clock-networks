import SliceEventsReachJets
import SliceAdmissibleEmbed

/-! # Spacelike interpolation at independent times near a horizontal slice -/
noncomputable section
namespace ADM.Slice.LocalAction.Torus
open Endpoint.TwoSite ContinuousMeter Filter Set
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1000000

variable {Ω : Type} {F : Ω → Frame} {δ : Deck} {A B : Surface}

open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Clip (Window)
open EinsteinBand

variable {s c a t : ℝ} {u : Atlas s c} {x y : X}

/-- The two time offsets and two entire tangent maps can vary independently,
all with one common radius for this spatial pair. -/
theorem EU.horizontal_radius [TopologicalSpace Ω] (H : SmoothFamily F)
    (hper : Periodic F spatial) (ha : horizontal t ∈ EU F spatial)
    (hxy : SlopeSeparated x y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r s : ℝ, |r-t| < ε → |s-t| < ε →
      ∀ L M : J, ‖L - fderiv ℝ (horizontal t) x‖ < ε →
        ‖M - fderiv ℝ (horizontal t) y‖ < ε →
        ∃ B ∈ EU F spatial, jet B x = ((r,x),L) ∧ jet B y = ((s,y),M) := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (EU.reach H hper ha hxy)
  refine ⟨ε,hε,fun r s hr hs L M hL hM => @h (((r,x),L),((s,y),M)) ?_⟩
  simp only [jet,horizontal_apply,Prod.dist_eq,Real.dist_eq,dist_self,max_lt_iff]
  exact ⟨⟨⟨hr,hε⟩,by rwa [dist_eq_norm]⟩,⟨⟨hs,hε⟩,by rwa [dist_eq_norm]⟩⟩

theorem EU.horizontal_reach [TopologicalSpace Ω] (H : SmoothFamily F)
    (hper : Periodic F spatial) (ha : horizontal t ∈ EU F spatial)
    (hxy : SlopeSeparated x y) :
    ∀ᶠ rs in 𝓝 (t,t), ∀ᶠ LM in 𝓝 (fderiv ℝ (horizontal t) x,fderiv ℝ (horizontal t) y),
      ∃ B ∈ EU F spatial, jet B x = ((rs.1,x),LM.1) ∧ jet B y = ((rs.2,y),LM.2) := by
  obtain ⟨ε,hε,h⟩ := EU.horizontal_radius H hper ha hxy
  refine Metric.eventually_nhds_iff.mpr ⟨ε,hε,fun rs h₁ => ?_⟩
  refine Metric.eventually_nhds_iff.mpr ⟨ε,hε,fun LM h₂ => ?_⟩
  simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq] at h₁
  rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_eq_norm] at h₂
  exact h _ _ h₁.1 h₁.2 _ _ h₂.1 h₂.2

/-- No additional geometric hypotheses are needed in the interior of the
homogeneous Einstein band. -/
theorem EU.band_reach (w : Window u a) (b : Gauge u) (ht : |t| < a)
    (hxy : SlopeSeparated x y) :
    ∀ᶠ rs in 𝓝 (t,t), ∀ᶠ LM in 𝓝 (fderiv ℝ (horizontal t) x,fderiv ℝ (horizontal t) y),
      ∃ B ∈ EU (frames w b) spatial,
        jet B x = ((rs.1,x),LM.1) ∧ jet B y = ((rs.2,y),LM.2) :=
  EU.horizontal_reach (family w b) (band_periodic w b) (EU.band_horizontal w b ht) hxy

#print axioms EU.horizontal_radius
#print axioms EU.horizontal_reach
#print axioms EU.band_reach
end ADM.Slice.LocalAction.Torus
