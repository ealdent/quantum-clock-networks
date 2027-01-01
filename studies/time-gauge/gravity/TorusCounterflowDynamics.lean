import TorusCounterflowSpread

/-! # No localization on any label after an arbitrary bounded interval of quantum evolution -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace
open Charge (outside wave budget radius)
open Sector (Supported carrier carrier_iff Restricted vacuumSet)
open TorusAtlas.Clip.Defect (Escaped Regular)
open TorusAtlas.Clip.Boundary (particles)
open TorusRead (balanced balanced_unit)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window domain domain_iff)
open Chart (canonical)
variable {s c a r h : ℝ} {u : Atlas s c}

open TorusAtlas.Clip.Defect (Moves Concentrated limitFilter large_sections small_h weak_bound)
variable {B : ScaleTT.Frame} {ρ : TorusQuantum.Width} {z : ℂ} {T : ℝ} {ha : Window u a}
variable {φ : ℝ → ↥neutral}

/-- For every large enough retained set, the same lower bound holds simultaneously
for all candidate values, even ones varying with the regulator and Planck scale. -/
theorem after (hi : Inside B ρ a r) (hr : 0 < r) (hz : ‖z‖ = 1)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), Moves ha T h (pair r z h) (φ h)) :
    ∀ᶠ p in limitFilter, ∀ q : ℝ,
      ¬ Concentrated p.1 0 q (r^2/32) (1/256) p.2 (φ p.2) := by
  obtain ⟨L,hL⟩ := weak_bound ha
  let d := r^2/2
  have hd : 0 < d := by unfold d; positivity
  let ε : ℝ := 1/4
  have he : 0 < ε := by norm_num [ε]
  have hlim : Tendsto (fun R : ℝ => 2*a*L*T*(2/d)/R^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  obtain ⟨R,hR,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hlim.eventually (ge_mem_nhds he))).exists
  have hs := spread ha hi hr hz (δ:=d) (η:=(2*ε)^2)
    (by unfold d; nlinarith) (by norm_num [ε])
  filter_upwards [large_sections.eventually (eventually_ge_atTop (Charge.ball R)),
    small_h.eventually self_mem_nhdsWithin,small_h.eventually hm,hs] with p hS hh hM hP q hQ
  refine hP q (hM.reverse.transfer hh hL hR hS hd he hb ?_)
  rwa [show d*ε/4 = r^2/32 by unfold d ε; ring,show ε^2/16 = 1/256 by norm_num [ε]]

theorem no_label (hi : Inside B ρ a r) (hr : 0 < r) (hz : ‖z‖ = 1)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), Moves ha T h (pair r z h) (φ h)) (α : Labels) :
    ¬ Localized α φ := by
  intro hp
  obtain ⟨S,hS⟩ := (eventually_curry_iff.mp (after hi hr hz hm)).exists
  have he := (hp.outside_limit S 0).eventually
    (Metric.ball_mem_nhds _ (show 0 < r^2/32 by positivity))
  obtain ⟨h,h1,h2⟩ := (hS.and (Charge.eventually_probability.mp he
    (1/256) (by norm_num))).exists
  apply h1 (-drift α S 0)
  intro E hE
  exact h2 E fun μ hμ => by
    rw [Real.dist_eq]
    exact not_lt.mpr (hE μ hμ)

#print axioms after
#print axioms no_label

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
