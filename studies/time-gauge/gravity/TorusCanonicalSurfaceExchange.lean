import TorusCanonicalSurfaceMenu
import TorusCanonicalCausalControl

/-! # The exchange phase appears between the orders of the physical pulses -/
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

/-- A prediction for the exchange experiment. Neither generator uses it. -/
def Trial.phase (b : Trial) (r : ℝ) : ℂ :=
  Complex.exp ((-2*r*TorusSpace.avg (ADM.Slice.GraphFlux.dot b.test.F
    (ADM.Slice.GraphFlux.wave b.test.T b.index)) : ℝ) * Complex.I)

theorem Trial.phase_norm (b : Trial) (r : ℝ) : ‖b.phase r‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem Trial.exchange (b : Trial) (r : ℝ) :
    b.detector.ideal r * b.standard.ideal b.strength =
      b.phase r • (b.standard.ideal b.strength * b.detector.ideal r) :=
  ADM.Slice.GraphFlux.quadrature_pulse b.test.space b.admissible b.test.F b.index r

theorem Calibrated.report (hc : Calibrated P N b)
    (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ r : ℝ, |r| ≤ C →
      Causal.Report (fire P b.detector (N h) h r).val
        (fire P b.standard (N h) h b.strength).val
        (b.phase r) (P.launched h β t x) ε := by
  let M := max C |b.strength|
  obtain ⟨Y,hY,hy⟩ := sweep s c a hK
  filter_upwards [hc.test.two hc.reference M hY (half_pos he),
    hc.reference.two hc.test M hY (half_pos he)] with h hh hk β hm t x hx r hr
  have hr' : |r| ≤ M := hr.trans (le_max_left _ _)
  have hs : |b.strength| ≤ M := le_max_right _ _
  have h₁ := hh β hm t _ (hy x hx t).1 r b.strength hr' hs
  have h₂ := hk β hm t _ (hy x hx t).1 b.strength r hs hr'
  rw [compare_input,b.exchange,ContinuousLinearMap.smul_apply,map_smul] at h₁
  rw [compare_input] at h₂
  refine ⟨fire_unitary P _ _ _ _,fire_unitary P _ _ _ _,b.phase_norm r,?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (b.phase r • compareAt P h β t ((b.standard.ideal b.strength * b.detector.ideal r)
      (Fock.flow (elapsed s c t) x))) _).trans_lt ?_
  rw [← smul_sub,norm_smul,b.phase_norm,one_mul,norm_sub_rev (compareAt P h β t _)]
  exact (add_lt_add h₁ h₂).trans_eq (add_halves _)

#print axioms Trial.exchange
#print axioms Calibrated.report
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
