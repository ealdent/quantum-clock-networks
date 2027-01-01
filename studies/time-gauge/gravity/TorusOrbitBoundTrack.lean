import TorusOrbitBoundChart

/-! # From a single point error to a neutral orbit packet -/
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

/-- A point test controls each clipped coordinate separately. The weights
may deteriorate with frequency. The initial label is the only specified
zero. No equation of motion or orbit regularity is assumed. -/
structure PointPath (T : ℝ) (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (E : ℝ → Labels → ℝ) (x p : ℝ → Coord) : Prop where
  time : 0 ≤ T
  interval : T ≤ a
  smallQ : ∀ t, |t| ≤ T → ‖x t‖ ≤ a/4
  smallP : ∀ t, |t| ≤ T → ‖p t‖ ≤ a/4
  position : ContinuousOn (slots ∘ x) (Icc (-T) T)
  momentum : ContinuousOn (slots ∘ p) (Icc (-T) T)
  initial : E 0 (labels β ρ x p 0) = 0
  nonneg : ∀ t, |t| ≤ T → ∀ z, 0 ≤ E t z
  controls : ∃ K N : Slots, ∀ t, |t| ≤ T → ∀ z,
    SlotError K (slotChange w.pos (rawQ β ρ 1 z) (x t)) (E t z) ∧
    SlotError N (slotChange w.pos (rawP β ρ 1 z) (p t)) (E t z)

theorem PointPath.track (q : PointPath T β ρ w E x p)
    (h : OrbitMinimum T E F) : ChartTrack T β ρ w F x p := by
  refine ⟨q.time,q.interval,q.smallQ,q.smallP,q.position,q.momentum,?_,?_⟩
  · have ht : |(0:ℝ)| ≤ T := by rw [abs_zero]; exact q.time
    have hh := h.lower 0 ht (labels β ρ x p 0) 0
    rw [shiftLabel_zero,q.initial] at hh
    obtain ⟨θ,_,hθ⟩ := h.attains 0 ht (labels β ρ x p 0)
    exact le_antisymm hh ((q.nonneg 0 ht _).trans_eq hθ)
  · obtain ⟨K,N,hc⟩ := q.controls
    refine ⟨K,N,fun t ht z => ?_⟩
    obtain ⟨θ,_,hθ⟩ := h.attains t ht z
    refine ⟨θ,?_⟩
    rw [← hθ]
    exact hc t ht (shiftLabel θ z)

theorem PointPath.prepare (q : PointPath T β ρ w E x p)
    (hd : 0 < D) (hc : 0 ≤ C) (hp : PointTests T D C β ρ w E) (h : Angular T E)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0))) :
    ∃ F, OrbitMinimum T E F ∧ Barrier T D C β ρ w F ∧ ChartTrack T β ρ w F x p ∧
      ∃ ψ : ℝ → ↥neutral, Initialized (labels β ρ x p 0) ψ ∧
        Propagates T β ρ w F (labels β ρ x p) ψ := by
  obtain ⟨F,hF,hB⟩ := hp.barrier hd hc q.nonneg h
  exact ⟨F,hF,hB,q.track hF,hB.prepare (q.track hF) hv⟩

#print axioms PointPath.prepare
end ADM.Quantum.Osgood
