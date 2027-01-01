import TorusOrbitBoundPacket

/-! # The orbit theorem for packets prepared from vacuum data -/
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

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

open TorusAtlas (cutoff weaken)
open TorusAtlas.Clip (data time time_mem)
open TorusQuantum (modeIn)
open AntiWick.Infinite (law operator operator_strong operator_distance)
variable {frame : ScaleTT.Frame} {H : Probe (Mode R)} {M : ℝ}

open Bargmann (phase phase_norm)
open AntiWick.Infinite.Packet (turn_continuous turn_compose turn_commute turn_period)


variable {E : ℝ → Labels → ℝ}
open scoped Real

open TorusSpace (Point axis)
open TorusAtlas (State project includeFinite)
open TorusAtlas.Clip (domain compact compactSet distance_zero turned data_mem mem_compactSet)
open TorusQuantum (action)
open TorusModuli (Input)

open TorusAtlas.Clip (Slots slots rawQ rawP)
open AntiWick.Infinite
variable {x p : ℝ → Coord}

theorem ChartTrack.barrier_track (q : ChartTrack T β ρ w F x p)
    (h : Barrier T D C β ρ w F) :
    Track T F (labels β ρ x p) := by
  refine ⟨q.time,?_,q.initial,q.controls.tube q.smallQ q.smallP
    h.nonneg⟩
  have hc := (readCircular_continuous β ρ).comp_continuousOn
    (q.position.prodMk q.momentum)
  simpa only [Function.comp_def,readCircular_slots,labels] using hc

theorem Barrier.prepare (h : Barrier T D C β ρ w F)
    (q : ChartTrack T β ρ w F x p)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0))) :
    ∃ ψ : ℝ → ↥neutral, Initialized (labels β ρ x p 0) ψ ∧
      Propagates T β ρ w F (labels β ρ x p) ψ := by
  obtain ⟨ψ,hψ⟩ := Packet.Chart.prepare β ρ u q.center hv
  exact ⟨ψ,hψ,h.propagates (q.barrier_track h) hψ.localized⟩

/-- When the canonical displacement is square summable, use the normalized
projection of the coherent state for the unmodified infinite displacement. -/
theorem Barrier.fixed (h : Barrier T D C β ρ w F)
    (q : ChartTrack T β ρ w F x p)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (hs : Packet.SquareSummable (labels β ρ x p 0)) :
    Propagates T β ρ w F (labels β ρ x p) (Packet.Fixed.packet _ hs) :=
  h.propagates (q.barrier_track h) (Packet.Chart.fixed β ρ u q.center hv hs)

#print axioms Barrier.prepare
#print axioms Barrier.fixed
end ADM.Quantum.Osgood
