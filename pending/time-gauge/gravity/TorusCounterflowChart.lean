import TorusCounterflowTranslate

/-! # Exact chart momenta of the oppositely traveling branches -/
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

open Sector (carrier_bound carrier_compact meter_iff miss miss_zero miss_nonneg of_localized)
open SymbolTest (test block)

variable (B : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem near (ha : 0 < a) (b : Bool) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), target r b ∈ carrier B ρ a := by
  let d := fun r : ℝ => ((0:ℝ),position B r,impulse B r b)
  have hc : Continuous d := by
    cases b <;> simp only [d,position,impulse,Bool.false_eq_true,if_true,if_false] <;> fun_prop
  have hx : d 0 = ((0:ℝ),(0:Coord),(0:Coord)) := by cases b <;> simp [d,position,impulse]
  have hm : domain 0 a ∈ 𝓝 (d 0) := by
    rw [hx]; exact Metric.closedBall_mem_nhds _ ha
  filter_upwards [(hc.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto.eventually hm]
    with r hr
  exact (Sector.carrier_iff B ρ ha.le 0).mpr ⟨position B r,impulse B r b,hr,encode_target B ρ r b⟩

theorem reading (ha : Window u a) {b : Bool} (ht : target r b ∈ carrier B ρ a) :
    test u.t 0 (target r b) = if b then r^2 else -(r^2) := by
  have hb (i : Site) : block u.t 0 i (target r b) = paired (target r b) 0 i := by
    obtain ⟨h1,h2⟩ := abs_le.mp (carrier_bound B ρ ha _ ht 0 i)
    rw [block,min_eq_right h2,max_eq_right h1]
  simp only [test,hb]
  rw [tsum_eq_single (axis 0)]
  · cases b <;> simp [paired,target,low,axis,Complex.norm_real,Real.norm_eq_abs]
  intro i hi
  simp [paired,target,low,hi]

theorem branch (ha : Window u a) (hr : 0 < r) {b : Bool}
    (ht : target r b ∈ carrier B ρ a) :
    Escaped (launch r b) 0 (if b then -(r^2) else r^2) := by
  have hp := localized hr b
  rw [meter_iff u.t 0 _ (carrier_compact B ρ a) (carrier_bound B ρ ha) (of_localized ht hp)]
  let F := miss u.t 0 (if b then -(r^2) else r^2)
  have he : F.f (target r b) = 0 := by
    rw [miss_zero,reading B ρ ha ht]
    cases b <;> simp
  have h := hp.husimi_limit F.f F.cont.measurable F.bounded.choose_spec
    F.inv F.cont.continuousAt
  rw [he] at h
  exact h

#print axioms near
#print axioms reading
#print axioms branch

end ADM.Quantum.AntiWick.Infinite.Packet.Counterflow
