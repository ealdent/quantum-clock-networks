import TorusCounterflowDynamics
import TorusChargeLaw

/-! # The evolved momentum distribution on all controlled endpoints -/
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

open TorusAtlas.Clip.Defect (Moves)
open Sector (Controlled carrier_compact carrier_bound)
variable {B : ScaleTT.Frame} {ρ : TorusQuantum.Width} {z : ℂ} {T : ℝ} {ha : Window u a}
variable {φ : ℝ → ↥neutral} {K : Set Labels} {t : ℝ}

theorem evolved_law (hi : Inside B ρ a r) (hr : 0 < r) (hz : ‖z‖ = 1)
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), Moves ha T h (pair r z h) (φ h))
    (hc : IsCompact K) (hb : Controlled K t) (hp : Supported K φ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun h => husimi (φ h) h (fun y => g (ChargeLaw.charge t y 0)))
      (𝓝[>] 0) (𝓝 ((g (-(r^2)) + g (r^2))/2)) := by
  let F : C(I → ℝ,ℝ) := ⟨fun v => g (v 0),hg.comp (continuous_apply 0)⟩
  have hA := average hr hz (ChargeLaw.reading u.t F)
  change Tendsto (fun h => husimi (pair r z h) h (fun y => g (ChargeLaw.charge u.t y 0)))
    _ (𝓝 ((g (ChargeLaw.charge u.t (target r true) 0) +
      g (ChargeLaw.charge u.t (target r false) 0))/2)) at hA
  have h1 : ChargeLaw.charge u.t (target r true) 0 = -(r^2) :=
    congrArg Neg.neg (reading B ρ ha (hi true))
  have h2 : ChargeLaw.charge u.t (target r false) 0 = r^2 := by
    rw [ChargeLaw.charge,reading B ρ ha (hi false)]
    simp
  rw [h1,h2] at hA
  have hD := ChargeLaw.transport hm (carrier_compact B ρ a) (carrier_bound B ρ ha)
    (chart_support hi hr hz) hc hb hp (g:=fun v => g (v 0)) F.continuous
  simpa only [sub_sub_cancel,sub_zero] using hA.sub hD

#print axioms evolved_law

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
