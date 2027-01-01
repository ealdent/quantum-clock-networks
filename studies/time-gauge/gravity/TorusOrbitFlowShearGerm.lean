import TorusOrbitFlowShearOffset

/-! # Canonical normalization of the clipped energy's shear derivatives -/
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

open AntiWick.Infinite.Packet.Chart (canonical)
open TorusAtlas.Clip (symbol data rawQ rawP time_eq)

def shearDirection (ρ : TorusQuantum.Width) (g : Fin 5) (v : ℂ) : TorusAtlas.State :=
  (0,shearX ρ v • shearUnit g,shearP ρ v • shearUnit g)

theorem unit_clock_value (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (t : ℝ) (z : Labels) :
    (clockK (unitFrame β) ρ w t).value z =
      (-4/c) * u.H (data β ρ w.pos 1 (time s a (s+t)) z) := rfl

theorem shear_energy_germ (q : ChartTrack T β ρ w F x p) (ht : |t| ≤ T)
    (g : Fin 5) (v : ℂ) :
    (fun l : ℝ => (clockK (unitFrame β) ρ w t).value
      (labels β ρ x p t + l • axis (.inl g) v)) =ᶠ[𝓝 0]
    (fun l => (-4/c) * u.H ((s+t,x t,p t) + l • shearDirection ρ g v)) := by
  filter_upwards [displace_open w.pos (q.smallQ t ht) g (shearX ρ v),
    displace_open w.pos (q.smallP t ht) g (shearP ρ v)] with l hq hp
  dsimp only [labels]
  rw [unit_clock_value, displace_label, time_eq (show |s+t-s| ≤ a by simpa using ht.trans q.interval)]
  unfold data
  rw [Packet.Chart.rawQ_canonical,Packet.Chart.rawP_canonical,hq,hp]
  simp only [shearDirection,Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,displace]

#print axioms shear_energy_germ
end ADM.Quantum.Osgood
