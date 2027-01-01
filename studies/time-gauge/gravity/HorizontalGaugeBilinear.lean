import HorizontalGaugeExperiment

/-! # Single Hamiltonian obstruction on a common form domain

H need not preserve its domain. Products of two H factors, closure,
self-adjoint extension, and symmetry of a second H are all unnecessary.
The bounded insertion A can be any self-adjoint operator preserving
the domain at just the selected vector. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded

open Slice.Pair
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Experiment

theorem no_form (e : Experiment μ)
    {D : Submodule ℂ (State μ)} (H : D →ₗ[ℂ] State μ)
    (hH : ∀ x y : D, ⟪H x,y.val⟫_ℂ = ⟪x.val,H y⟫_ℂ)
    (A : Op (State μ)) (ha : IsSelfAdjoint A)
    (x ax : D) (hx : x.val ≠ 0) (had : ax.val = A x.val) :
    ¬ ∀ k P, ∃ y : D, ActsOn x.val y.val (e.trial k P) ∧
      2 * ((⟪H x,A y.val⟫_ℂ).re - (⟪A x.val,H y⟫_ℂ).re) =
        -2 * (∫ z, e.response k P z * ‖x.val z‖^2 ∂μ) := by
  intro he
  let L := H ax - A (H x)
  have hn : 0 ≤ᵐ[μ] overlap x.val x.val := by
    rw [overlap_self]
    exact Eventually.of_forall fun _ => sq_nonneg _
  apply e.no_polynomial (overlap_integrable L x.val) (overlap_integrable x.val x.val) hn
    (overlap_nonzero _ hx)
  intro k P
  obtain ⟨y,hy,h⟩ := he k P
  have eq : ⟪A (H x),y.val⟫_ℂ = ⟪H x,A y.val⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun f : Op (State μ) => ⟪H x,f y.val⟫_ℂ) ha
  rw [(hy.equals L).2,overlap_self]
  dsimp only [L]
  rw [inner_sub_left,Complex.sub_re,eq,hH,had]
  linarith

end Experiment
#print axioms Experiment.no_form
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
