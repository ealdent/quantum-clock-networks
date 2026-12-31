import TorusCanonicalShearGateResidual

/-! # Nonlinear comparison on both moving Einstein backgrounds -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}


open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}


variable (q₁ : Launch u a j p₁ T₁ ε₁ γ₁) (q₂ : Launch u a j p₂ T₂ ε₂ γ₂)
  (w : Window u a) (hb : WaveBounds u a) (β : ScaleTT.Frame)
  (ρ : TorusQuantum.Width) (i : Site)


include q₁ q₂ hb in
/-- Uniform in both input amplitudes, every bounded range of detector
sensitivities and every readout TT mode, for the full common time window. -/
theorem uniform {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ min T₁ T₂ →
      ∀ ν : ℝ, |ν| ≤ K → ∀ x y : ℂ, ‖x‖^2 + ‖y‖^2 = 1 → ∀ k : Site, ∀ b : Fin 2,
      ‖echo (run w β ρ j i p₁ p₂ h t) (pulseAt k a ρ j h ν) b (input i x y) -
        predict i ν (Readout.pointer u a γ₁ j t) (Readout.pointer u a γ₂ j t) x y b‖ < δ := by
  let η := δ / (2*(K+1))
  have hη : 0 < η := by unfold η; positivity
  have h₁ := Readout.strong q₁.segment w hb (even_launch i q₁ w.pos β ρ p₂) j
  have h₂ := Readout.strong q₂.segment w hb (odd_launch i q₂ w.pos β ρ p₁) j
  filter_upwards [h₁ η hη,h₂ η hη] with h hu hv t ht ν hν x y hxy k b
  obtain ⟨hu',hv'⟩ := le_min_iff.mp ht
  refine lt_of_le_of_lt (deviation i k a ρ j h ν _ _ _ hxy b) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add (le_of_abs_le (hu t hu').le) (le_of_abs_le (hv t hv').le)) (abs_nonneg ν)) ?_
  have hh : 2*(K+1)*η = δ := mul_div_cancel₀ _ (by positivity)
  linarith only [hη,hh,mul_le_mul_of_nonneg_right hν hη.le]

#print axioms uniform
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
