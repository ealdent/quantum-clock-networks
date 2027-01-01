import SliceBranchObservable
import SliceMultiReadingExact
import SliceBranchSymbolTrack

/-! # The anti-Wick inverse metric from a rescaled commutator -/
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
open Dressed
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.TorusUnitary (Path)
open Multi (vacuum chart)
attribute [local instance] Quantum.TorusUnitary.Path.realE
variable (β : ScaleTT.Frame) (w : Window u a) (S : Finset X) (x : X)
open Quantum.Osgood (clockU atPlanck)
open Multi.Transport (rotate)
open Multi.Reading (measured predicted upper extract)
open Geometry (Calibrated Kind)
/-- Recover a matrix element of the inverse from the action of the
commutator on a displaced section. The division by h² is exact. -/
theorem constraint_value (hh : 0 < h) (i k : I) (ht : |t| ≤ min T₁ T₂)
    {Ψ : ↥(sections q₁ q₂ b ρ β w site x h)} (hs : valid q₁ q₂ b ρ β w site x Ψ) :
    let F := vacuum q₁ q₂ b
    let P := Sharp.projection a ρ j p₁ p₂ h
    measured F P h (path β ρ w h) (event x) t i k Ψ =
      clockU (atPlanck β h) ρ w t (predicted F P t i k (Ψ.val (horizontal 0))) := by
  have ht₀ : |(0:ℝ)| ≤ min T₁ T₂ := by
    rw [abs_zero]
    exact (abs_nonneg t).trans ht
  have hu : Dressed.Solves Ψ := (valid_iff q₁ q₂ b ρ β w site x hh Ψ).mp @hs
  have he := hu.transport hh.ne' (Multi.horizontal_connected q₁ q₂ b false ht₀ ht site)
  change Ψ.val (horizontal t) = (path β ρ w h).U h⁻¹ 0 t (Ψ.val (horizontal 0)) at he
  dsimp only
  rw [extract _ _ _ _ _ _ _ _ (Sharp.is_projection _ _ _ _ _ _).isIdempotentElem hh.ne'
    (Multi.horizontal_good q₁ q₂ b false ht site),he,show event x (horizontal t) = t from rfl,
    Multi.Transport.rotate_on]
  exact U_eq_packet β ρ w hh (fun _ => predicted (vacuum q₁ q₂ b)
    (Sharp.projection a ρ j p₁ p₂ h) t i k (Ψ.val (horizontal 0))) t

/-- Compare on the same solution, independently of the mark and gauge. -/
theorem inverse_from_bracket (H : Calibrated q₁ q₂ D) (hb : WaveBounds u a)
    (ψ χ : ℝ → ↥neutral) (hψ : Localized (label β ρ γ₁ 0) ψ)
    (hχ : Localized (label β ρ γ₂ 0) χ) (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (i k : I) (z v : ℂ) (t : ℝ), |t| ≤ D →
    ∀ (b : Gauge u) (x : X) (Ψ : ↥(sections q₁ q₂ b ρ β w site x h)),
      valid q₁ q₂ b ρ β w site x Ψ → Ψ.val (horizontal 0) = prepare ψ χ z v h →
      ‖(Kind.inverse.reading u 0 i k).quant w ρ (Geometry.common q₁ q₂ ρ) h
          (Ψ.val (horizontal t)) -
        measured (vacuum q₁ q₂ b) (Sharp.projection a ρ j p₁ p₂ h) h
          (path β ρ w h) (event x) t i k Ψ‖ < δ := by
  filter_upwards [self_mem_nhdsWithin,H.track w hb β ρ ψ χ hψ hχ δ hδ]
    with h hh he i k z v t ht b x Ψ hs h₀
  have ht' := ht.trans H.inside
  rw [constraint_value q₁ q₂ b ρ β w x hh i k ht' hs,
    (propagate_all q₁ q₂ b ρ β w site x hh (prepare ψ χ z v)).2 Ψ hs h₀ t ht',h₀]
  exact he .inverse i k z v t ht b b 0 0
#print axioms constraint_value
#print axioms inverse_from_bracket

end Branch

end ADM.Slice
