import HorizontalGaugeStencil
import HorizontalGaugeLocal

/-! # The compensated single-lapse polynomial test

Only those smooth profiles with centers on the chosen stencil have
to see the identity Nη = 1. The meter η is fixed at all resolutions.
-/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory Angular Tail
namespace Kinetic
namespace Bounded
open Quantum Quantum.Forced TorusSpace Wheeler Quantum.HJ
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 2048

namespace Patch

variable {s : Smoothing} {ρ : ℕ → V → R}
  {x v : V} {r : ℕ} {N η : R}

def Localized (ρ : ℕ → V → R) (x v : V) (r : ℕ) (N η : R) : Prop :=
  ∀ k, ∀ y ∈ Stencil r x v, ρ k y * (N * η) = ρ k y

theorem Localized.waves (h : Localized ρ x v r N η) (hr : Realizes s ρ)
    (z : Q) (i : I) (k : ℕ) (u : Interaction) (Λ : ℝ) (P : Expr) (ψ : Wave) :
    let G := P.action i (ρ k ∘ select r x v)
    (G ψ).val z = (P.value (narrow r x v (s.measure k (vol z) (F z i))):ℂ) * ψ.val z ∧
    (br (operator u Λ i N η) G ψ).val z =
      (-2:ℂ) * (P.rate (narrow r x v (s.measure k (vol z) (F z i)))
        (narrow r x v (s.velocity k (vol z) (F z i))):ℂ) * ψ.val z := by
  have hc : Covers N η (ρ k ∘ select r x v) := fun y => h k _ (select_mem _ _ _ _)
  dsimp only
  rw [hc.same,hr.marks z i k,hr.rates z i k]
  exact ⟨P.measurement i _ z ψ,P.double u Λ i _ z ψ⟩

#print axioms Localized.waves
#print axioms no_stencil
end Patch
end Bounded
end Kinetic
end ADM.MovingGauge.Horizontal
