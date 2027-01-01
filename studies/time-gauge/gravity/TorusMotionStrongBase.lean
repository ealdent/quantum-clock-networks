import TorusMotionAbsorbBase

/-! # Uniform hypotheses for strong momentum recovery and first differences -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter TorusSpace
open scoped Topology
open TorusAtlas (Atlas)
open TorusLapse (Cap)

variable {s c : ℝ}

/-- Local estimates on a common chart. The source and divergence differences
require only the position wave to agree. The free momentum is fixed later,
when applying the flat complementary estimate. -/
structure StrongData (u : Atlas s c) (K : ℝ) : Prop where
  absorbed : ∀ᶠ d in 𝓝 (center s), Absorbed u d K
  source : ∀ᶠ d in 𝓝 (center s), L (scalarSource u d) ≤ K * H2 (waveQ d)
  coeff : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in 𝓝 (center s), ∀ x, Cap x (scalarTest u d - delta) ε
  div : ∀ᶠ d in 𝓝 (center s), W (divT chart (waveP u d)) ≤ K * G (waveQ d)
  source_diff : ∀ᶠ p in 𝓝 (center s, center s), waveQ p.1 = waveQ p.2 →
    L (scalarSource u p.1 - scalarSource u p.2) ≤ K * ‖p.1 - p.2‖ * H2 (waveQ p.2)
  coeff_diff : ∀ᶠ p in 𝓝 (center s, center s), ∀ x,
    Cap x (scalarTest u p.1 - scalarTest u p.2) (K * ‖p.1 - p.2‖)
  div_diff : ∀ᶠ p in 𝓝 (center s, center s), waveQ p.1 = waveQ p.2 →
    W (divT chart (waveP u p.1 - waveP u p.2)) ≤ K * ‖p.1 - p.2‖ * G (waveQ p.2)

#print axioms StrongData
end ADM.Quantum.Motion
