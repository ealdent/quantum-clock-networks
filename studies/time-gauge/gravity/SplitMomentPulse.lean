import SplitMomentGraph
import SplitRecoveryPulse

/-! # No fixed-time unitary or projective limit of the gravitational pulses -/
noncomputable section
namespace ADM.Split.Moment
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Cost
open SplitWick.Wave.Cube (Frequency side)
variable {n : ℕ}
open Grid (gram)
attribute [local irreducible] kinetic potential cell A
open Recovery MeasureTheory
open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : CellPoly → H} {f : R} {e : ℕ → ℝ} {U : ℕ → ℝ → Slice.Pair.Op H}
    {v : H}

theorem no_return_limit (hf : f ≠ 0) (hJ : Realizes J)
    (hu : Generates J (W.action (normal f)) e U) (hv : ‖v‖ = 1)
    {G : ℝ → Slice.Pair.Op H} (hg : Slice.GroupLaw G) {T : ℝ} (hT : 0 < T) :
    ¬ (∀ᵐ t : ℝ, t ∈ Set.Ioo 0 T → Tendsto (fun j => ‖⟪v,U j t v⟫_ℂ‖^2) atTop
        (𝓝 (‖⟪v,G t v⟫_ℂ‖^2))) :=
  hu.no_survival_limit hJ (W.converges _) (normalized_moments hf) speed_top hv hg hT

theorem no_ray_limit (hf : f ≠ 0) (hJ : Realizes J)
    (hu : Generates J (W.action (normal f)) e U) {x : ℕ → H} (hx : ∀ j, ‖x j‖ = 1)
    {a b : ℝ} (hab : a < b) {L : ℝ → H} (hn : ∀ t ∈ Set.Ioo a b, ‖L t‖ = 1)
    (hc : ContinuousOn L (Set.Ioo a b)) :
    ¬ (∀ᵐ t : ℝ, t ∈ Set.Ioo a b → Tendsto (fun j => ‖⟪L t,U j t (x j)⟫_ℂ‖^2) atTop
        (𝓝 1)) :=
  hu.no_projective_limit hJ (W.converges _) (normalized_moments hf) speed_top hx hab hn hc

theorem early_loss (hf : f ≠ 0) (hJ : Realizes J)
    (hu : Generates J (W.action (normal f)) e U) (hv : ‖v‖ = 1) :
    ∃ δ > 0, ∃ D > 0, ∀ᶠ j in atTop, ∃ t ∈ Set.Ioo 0 (D/speed j),
      ‖⟪v,U j t v⟫_ℂ‖^2 ≤ 1 - δ :=
  hu.fast_survival_loss hJ (W.converges _) (normalized_moments hf) speed_top hv

#print axioms no_return_limit
#print axioms no_ray_limit
#print axioms early_loss

end ADM.Split.Moment
