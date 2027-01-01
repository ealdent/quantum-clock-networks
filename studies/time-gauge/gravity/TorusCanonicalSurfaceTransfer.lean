import TorusCanonicalSurfacePort

/-! # Both output amplitudes converge at every common clock reading -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

variable {P : Apparatus ρ w D} {N : ℝ → ℕ} {b : Trial}

structure Calibrated (P : Apparatus ρ w D) (N : ℝ → ℕ) (b : Trial) : Prop where
  test : Fires P N b.detector
  reference : Fires P N b.standard

private theorem join_bound {X Y X' Y' : ↥neutral} (bit : Bool)
    (hx : ‖X - X'‖ < ε) (hy : ‖Y - Y'‖ < ε) :
    ‖(1/2:ℂ) • (X - arm bit • Y) - (1/2:ℂ) • (X' - arm bit • Y')‖ < ε := by
  have hz : ‖arm bit‖ = 1 := by cases bit <;> simp [arm]
  rw [← smul_sub,show X - arm bit • Y - (X' - arm bit • Y') =
    (X - X') - arm bit • (Y - Y') by rw [smul_sub]; abel,
    norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num))
  rw [norm_smul,hz,one_mul]
  linarith

theorem Calibrated.ports (hc : Calibrated P N b)
    (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ r : ℝ, |r| ≤ C → ∀ bit : Bool,
      ‖port P b (N h) h r bit (compareAt P h β t x) -
        compareAt P h β t (b.target r bit x)‖ < ε := by
  let M := max C |b.strength|
  filter_upwards [hc.test.two hc.reference M hK he,hc.reference.two hc.test M hK he]
    with h hh hk β hm t x hx r hr bit
  have hr' : |r| ≤ M := hr.trans (le_max_left _ _)
  have hs : |b.strength| ≤ M := le_max_right _ _
  rw [port_eq,b.target_eq]
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply]
  rw [← Complex.coe_smul (1/2:ℝ),Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,map_smul,map_sub,map_smul]
  exact join_bound bit (hh β hm t x hx r b.strength hr' hs) (hk β hm t x hx b.strength r hs hr')

/-- Actual nonlinear propagation on the input side. The sole free time conversion
on the comparison side is the common forward orbit and its inverse in compareAt. -/
theorem Calibrated.outputs (hc : Calibrated P N b)
    (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ r : ℝ, |r| ≤ C → ∀ bit : Bool,
      ‖port P b (N h) h r bit (P.launched h β t x) -
        compareAt P h β t (b.target r bit (Fock.flow (elapsed s c t) x))‖ < ε := by
  obtain ⟨Y,hY,hy⟩ := sweep s c a hK
  filter_upwards [hc.ports C hY he] with h hh β hm t x hx r hr bit
  have hk := hh β hm t _ (hy x hx t).1 r hr bit
  rw [compare_input] at hk
  exact hk

#print axioms Calibrated.ports
#print axioms Calibrated.outputs
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
