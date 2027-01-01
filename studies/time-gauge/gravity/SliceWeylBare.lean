import SliceWeylBareDetector

/-! # Nonlinear separation, uniform over all six-carrier frequencies -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bare
open Set Filter ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.LatticeCharge (Site)
open ADM.Quantum.Osgood (siteFreq siteFreq_pos clockU atPlanck)
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.Osgood.Pair.Sample (Hilbert)
open ADM.Quantum.Osgood.Pair.Escape (few bounded project project_le project_apply
  project_inner project_idem project_mono mass_sum source source_mass sparse_test)
open ADM.Quantum.AntiWick.Infinite (AllMode AllOcc)
open ADM.Quantum.AntiWick.Infinite.Occupation (ParticleCap ModeBound TotalBound)
open scoped Topology InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
variable {x y : Hilbert} {s c a h t δ ε B M b r : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {n N L R : ℕ} {i : Site} {S : Finset Site}

open ADM.Slice.WaveSharp
variable {ξ η : Space} {p : Lift.Scheme}

/-- The comparison may even change the reserve frequency on readout, and
replace the target Hamiltonian by an arbitrary real occupation multiplier. -/
theorem six_any (w : Window u a) (ρ : TorusQuantum.Width)
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ R S : ℕ, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a →
      ∀ (ω : Occ → ℝ) (τ : ℝ) (z : ℂ), ‖z‖ = 1 →
        |‖clockU (atPlanck β h) ρ w t (six.physical R ξ) -
          z • six.physical S (Lift.move ω τ η)‖ - Real.sqrt 2| < ε := by
  obtain ⟨k,hk,hg⟩ := seats w ρ hξ hη hd he
  filter_upwards [hg,volume_limit.eventually (eventually_ge_atTop (6/k))]
    with h hc hl R S β hm t ht ha
  have he₆ (L : ℕ) : (sixPlan.extra L : ℝ) ≤ k * Real.log (1/h)^3 := by
    simpa only [sixPlan,Nat.cast_ofNat] using (div_le_iff₀' hk).mp hl
  exact hc β hm t ht ha _ _ six six R S (he₆ R) (he₆ S)

/-- No growth rate of the six carrier momenta restores the free trajectory
under the actual nonlinear evolution with the matched launch. -/
theorem six_distance (w : Window u a) (ρ : TorusQuantum.Width)
    (hξ : ‖ξ‖ = 1) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ R : ℕ, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t : ℝ, δ ≤ |t| → |t| ≤ a → ∀ z : ℂ, ‖z‖ = 1 →
        |‖clockU (atPlanck β h) ρ w t (six.physical R ξ) -
          z • six.physical R (flow (Nonlinear.tau s c t) ξ)‖ - Real.sqrt 2| < ε := by
  filter_upwards [six_any w ρ hξ hξ hd he] with h hc R β hm t ht ha
  exact hc R R β hm t ht ha total (Nonlinear.tau s c t)

/-- There is no regularity assumption on any of the varying parameters. -/
theorem six_limit (w : Window u a) (ρ : TorusQuantum.Width) (hξ : ‖ξ‖ = 1)
    (R : ℝ → ℕ) (Z : ℝ → ℂ) (β : ℝ → ScaleTT.Frame) (T : ℝ → ℝ)
    (hd : 0 < δ) (hm : ∀ᶠ h : ℝ in 𝓝[>] 0, Matched s (β h))
    (ht : ∀ᶠ h : ℝ in 𝓝[>] 0, δ ≤ |T h| ∧ |T h| ≤ a)
    (hz : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖Z h‖ = 1) :
    Tendsto (fun h : ℝ => ‖clockU (atPlanck (β h) h) ρ w (T h) (six.physical (R h) ξ) -
      Z h • six.physical (R h) (flow (Nonlinear.tau s c (T h)) ξ)‖)
        (𝓝[>] 0) (𝓝 (Real.sqrt 2)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [six_distance w ρ hξ hd he,hm,ht,hz] with h ha hm' ht' hz'
  rw [Real.dist_eq]
  exact ha (R h) (β h) hm' (T h) ht'.1 ht'.2 (Z h) hz'

#print axioms six_any
#print axioms six_distance
#print axioms six_limit
end ADM.Slice.Tidal.Fock.Bare
