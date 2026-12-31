import TorusCanonicalSurfaceBackSmall

/-! # Uniform isolation of the exchange phase by post-intervention characteristics -/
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
variable {h : ℝ} {n : ℕ} {r : ℝ} {x : Fock.Space} {y : ↥neutral}

theorem Calibrated.table_report (hc : Calibrated P N b) (C : ℝ) (hK : IsCompact K)
    (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ W : Built P h (N h) b,
      ∀ x ∈ K, ∀ y : ↥neutral, ‖y‖ = 1 → ‖y-P.initial h x‖ ≤ h →
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ r : ℝ, |r| ≤ C →
      Causal.Report (W.U r) W.V (b.phase r) (arrived ρ w h β t y) ε := by
  let L := |C|+|b.strength|+1
  have hl : 0 < 4*L := by unfold L; positivity
  filter_upwards [self_mem_nhdsWithin,hc.report C hK (half_pos he),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos he hl))]
    with h hh hs hδ W x hx y hy hd β hm t r hr
  have hp : 0 < h := hh
  have hg := (lt_div_iff₀ hl).mp (show h < ε/(4*L) from hδ)
  have hv := report_stable (hs β hm t x hx r hr) (W.unitU r) W.unitV
    (arrived_unit ρ w h β t hy) (precise_kick P h (N h) hp W.first r)
    (precise_kick P h (N h) hp W.second b.strength)
  rw [arrived_dist] at hv
  refine ⟨hv.first,hv.second,hv.unit,hv.gap.trans ?_⟩
  unfold L at hg
  linarith only [hg,hd,mul_le_mul_of_nonneg_left (hr.trans (le_abs_self _)) hp.le]

theorem Calibrated.denominators (hc : Calibrated P N b) (hK : IsCompact K) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ W : Built P h (N h) b,
      ∀ x ∈ K, ∀ y : ↥neutral, ‖y‖ = 1 → ‖y-P.initial h x‖ ≤ h →
      ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ t : Reading a, ∀ r : ℝ, |r| ≤ d →
      1/2 < ‖Back.characteristic (W.U r) (arrived ρ w h β t y)‖ := by
  obtain ⟨d,hd,hs⟩ := hc.near_id hK (show (0 : ℝ) < 1/4 by norm_num)
  have hl : 0 < d+2 := by positivity
  refine ⟨d,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,hs,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (div_pos (show (0:ℝ) < 1/4 by norm_num) hl))]
    with h hh hk hδ W x hx y hy hd₀ β hm t r hr
  have hp : 0 < h := hh
  have hg := (lt_div_iff₀ hl).mp (show h < (1/4)/(d+2) from hδ)
  let z := arrived ρ w h β t y
  let Z := P.launched h β t x
  have hz : ‖z‖ = 1 := arrived_unit ρ w h β t hy
  have he : ‖z-Z‖ ≤ h := (arrived_dist P h β t y x).trans_le hd₀
  let U := (fire P b.detector (N h) h r).val
  have hu : ‖W.U r z - U z‖ ≤ h*|r| := (precise_kick P h (N h) hp W.first r z).trans_eq
    (by rw [hz,mul_one])
  have hb : ‖U z - U Z‖ ≤ h := by
    rw [← map_sub,Causal.apply_norm (show U ∈ unitary End from fire_unitary _ _ _ _ _)]
    exact he
  have hm' : ‖U Z-Z‖ < 1/4 := hk β hm t x hx r hr
  refine Back.denominator hz ((norm_sub_le_norm_sub_add_norm_sub _ (U z) _).trans_lt ?_)
  have hh₁ := norm_sub_le_norm_sub_add_norm_sub (U z) (U Z) z
  have hh₂ := norm_sub_le_norm_sub_add_norm_sub (U Z) Z z
  rw [norm_sub_rev Z] at hh₂
  linarith only [hu,hb,hm',he,hh₁,hh₂,hg,mul_le_mul_of_nonneg_left hr hp.le]

#print axioms Calibrated.table_report
#print axioms Calibrated.denominators
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
