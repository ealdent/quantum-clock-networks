import TorusOrbitFlowRay

/-! # The linearized symbol on an arbitrary pair of TT modes -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open AntiWick.Infinite
open LatticeCharge (Site)
open TorusQuantum (Mode)
open TorusAtlas.Clip (time time_mem rawQ_cont rawP_cont check_cont)
variable {R : Finset Site} {B : Detector} {H : Probe (Mode R)} {frame : ScaleTT.Frame}

open TorusAtlas (State shearUnit)
open TorusAtlas.Clip (single single_le identity_on ProfileReduction)
open scoped ContDiff
variable {x p : ℝ → Coord} {g : Fin 5} {t r : ℝ}

open TorusAtlas (wave tone tone_apply)
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
open TorusAtlas.Clip (slots unchanged bound slots_injective encode qr)
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq)
variable {d : TorusAtlas.State}


theorem wave_energy (q : ChartTrack T β ρ w F x p) (ht : |t| ≤ T)
    (i : Site) (b : Bool) (v : ℂ) :
    quadrature 1 (clockK (unitFrame β) ρ w t).toProbe (.inr (i,b)) v (labels β ρ x p t) =
      ((-4/c) * fderiv ℝ u.H (s+t,x t,p t)
        (0,rayX β i b v,rayP β i b v)) / Real.sqrt 2 := by
  let y : TorusAtlas.State := (s+t,x t,p t)
  let d : TorusAtlas.State := (0,rayX β i b v,rayP β i b v)
  have h : HasDerivAt (fun l : ℝ => y + l • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add y
  have hh : HasFDerivAt u.H (fderiv ℝ u.H y) (y + (0:ℝ) • d) := by
    rw [zero_smul,add_zero]
    exact (u.analytic_H (q.inside ht)).differentiableAt.hasFDerivAt
  have hg := chart_energy_germ q ht (rayX β i b v) (rayP β i b v)
  rw [canonical_wave] at hg
  apply real_quadrature
  exact ((hh.comp_hasDerivAt (0:ℝ) h).const_mul (-4/c)).congr_of_eventuallyEq hg

theorem wave_split (β : ScaleTT.Frame) (u : Atlas s c) (d : TorusAtlas.State)
    (i : Site) (b : Bool) (v : ℂ) :
    (-4/c) * fderiv ℝ u.H d (0,rayX β i b v,rayP β i b v) =
        -(v.re / β.width i) * u.force d (wave i 0)
        - (chirality b * v.im / β.width i) * u.force d (wave i 1)
        + (β.width i * v.im) * u.velocity d (wave i 0)
        - (chirality b * β.width i * v.re) * u.velocity d (wave i 1) := by
  have h : ((0,rayX β i b v,rayP β i b v) : TorusAtlas.State) =
      (v.re / β.width i) • ((0,wave i 0,0) : TorusAtlas.State) +
      (chirality b * v.im / β.width i) • ((0,wave i 1,0) : TorusAtlas.State) +
      (β.width i * v.im) • ((0,0,wave i 0) : TorusAtlas.State) +
      (-(chirality b) * β.width i * v.re) • ((0,0,wave i 1) : TorusAtlas.State) := by
    simp [rayX,rayP]
  rw [h]
  simp only [map_add,map_smul,smul_eq_mul,TorusAtlas.Atlas.force,TorusAtlas.Atlas.velocity]
  ring

#print axioms wave_energy
#print axioms wave_split
end ADM.Quantum.Osgood
