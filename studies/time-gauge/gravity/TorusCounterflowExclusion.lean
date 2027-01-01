import TorusCounterflowChart
import TorusCounterflowCaps

/-! # A mean-zero defect without a single charge sector, before and after evolution -/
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

open Sector (carrier_bound carrier_compact meter_iff miss miss_zero miss_nonneg)
open TorusAtlas.Clip.Defect (Moves escaped_chart)
variable {B : ScaleTT.Frame} {ρ : TorusQuantum.Width} {z : ℂ}

/-- Both classical endpoints stay inside the same allowed window. -/
def Inside (B : ScaleTT.Frame) (ρ : TorusQuantum.Width) (a r : ℝ) :=
  ∀ b : Bool, target r b ∈ carrier B ρ a

theorem small (B : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : 0 < a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Inside B ρ a r := by
  filter_upwards [near B ρ ha true,near B ρ ha false] with r ht hf b
  cases b
  · exact hf
  exact ht

theorem chart_support (hi : Inside B ρ a r) (hr : 0 < r) (hz : ‖z‖ = 1) :
    Supported (carrier B ρ a) (pair r z) := by
  apply (supported hr hz).enlarge
  exact insert_subset (hi true) (singleton_subset_iff.mpr (hi false))

theorem meter (ha : Window u a) (hi : Inside B ρ a r) (hr : 0 < r) (hz : ‖z‖ = 1) (q : ℝ) :
    Tendsto ((miss u.t 0 q).eval (pair r z)) (𝓝[>] 0)
      (𝓝 ((min 1 |r^2+q| + min 1 |-(r^2)+q|)/2)) := by
  have ht := average hr hz (miss u.t 0 q)
  simp only [miss,reading B ρ ha (hi true),reading B ρ ha (hi false),
    Bool.false_eq_true,if_true,if_false] at ht
  exact ht

theorem no_center (ha : Window u a) (hi : Inside B ρ a r) (hr : 0 < r) (hz : ‖z‖ = 1) (q : ℝ) :
    ¬ Escaped (pair r z) 0 q := by
  intro hp
  have he := tendsto_nhds_unique (meter ha hi hr hz q) ((meter_iff u.t 0 q
    (carrier_compact B ρ a) (carrier_bound B ρ ha) (chart_support hi hr hz)).mp hp)
  have hn : 0 ≤ min 1 |-(r^2)+q| := le_min zero_le_one (abs_nonneg _)
  by_cases hx : r^2+q = 0
  · have hq : -(r^2)+q ≠ 0 := by nlinarith
    have hy := lt_min zero_lt_one (abs_pos.mpr hq)
    rw [hx,abs_zero,min_eq_right zero_le_one] at he
    linarith
  linarith [lt_min zero_lt_one (abs_pos.mpr hx)]

theorem no_vacuum (ha : Window u a) (hi : Inside B ρ a r) (hr : 0 < r) (hz : ‖z‖ = 1)
    {t : ℝ} (ht : |t-s| ≤ a) : ¬ Supported (vacuumSet B ρ u a t) (pair r z) :=
  fun h => no_center ha hi hr hz 0 (((Sector.vacuum_iff B ρ ha ht).mp h).2 0)

theorem no_collapse {ha : Window u a} (hi : Inside B ρ a r) (hr : 0 < r) (hz : ‖z‖ = 1)
    {T : ℝ} {φ : ℝ → ↥neutral}
    (hm : ∀ᶠ h in 𝓝[>] (0:ℝ), Moves ha T h (pair r z h) (φ h))
    {e : ScaleTT.Frame} {σ : TorusQuantum.Width} {d : TorusAtlas.State}
    (hd : Ball s u.t d) : ¬ Localized (canonical e σ d.2.1 d.2.2) φ :=
  fun hp => no_center ha hi hr hz _ ((escaped_chart hd hp 0).motion
    (hm.mono fun _ hh => hh.reverse))

#print axioms small
#print axioms chart_support
#print axioms meter
#print axioms no_center
#print axioms no_vacuum
#print axioms no_collapse

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
