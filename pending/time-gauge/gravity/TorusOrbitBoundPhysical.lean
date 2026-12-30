import TorusOrbitBoundNine

/-! # Coercive physical comparison in the exact Einstein chart -/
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

variable {e : ChartState → ℝ} {K : Set ChartState} {d : ChartState}
open TorusAtlas.Clip (time_eq cutoff_mem)

open TorusAtlas (wave shearUnit tone_apply keep keep_apply cutoff_apply)
open TorusAtlas.Clip (Slots slots slots_injective bound_hom bound_wave rawQ rawP single
  Plane sqLength ProfileReduction factor_smooth sumLabel diffLabel)
open LatticeAtlas (envelope envelope_pos site)
open LatticeCharge (idx)
open AntiWick.Infinite.Packet.Chart (canonical rawQ_canonical rawP_canonical)
open scoped ContDiff

variable {L N : Differential} {i : Site} {J B : ℝ}


open TorusAtlas.Smooth (dominated sum_zero)
open TorusAtlas.Clip (uniform_sections)

open TorusAtlas.Clip (small_identity)
open AntiWick.Infinite
variable {x p : ℝ → Coord}


/-- The error controls each physical coordinate, with arbitrary mode-dependent
loss. Only one zero at the initial time is imposed. No equation, derivative
of the reference path, angular regularity or stabilizer is assumed. -/
structure StrongPath (T : ℝ) (w : Window u a) (e : ChartState → ℝ)
    (x p : ℝ → Coord) : Prop where
  time : 0 ≤ T
  interval : T ≤ a
  smallQ : ∀ t, |t| ≤ T → ‖x t‖ ≤ a/4
  smallP : ∀ t, |t| ≤ T → ‖p t‖ ≤ a/4
  position : ContinuousOn (slots ∘ x) (Icc (-T) T)
  momentum : ContinuousOn (slots ∘ p) (Icc (-T) T)
  initial : e (weaken (s,x 0,p 0)) = 0
  nonneg : ∀ t, |t| ≤ T → ∀ q m : Coord, (s+t,q,m) ∈ domain s a →
    0 ≤ e (weaken (s+t,q,m))
  controls : ∃ K N : Slots, ∀ t, |t| ≤ T → ∀ q m : Coord,
    (s+t,q,m) ∈ domain s a →
    SlotError K (slots q - slots (x t)) (e (weaken (s+t,q,m))) ∧
    SlotError N (slots m - slots (p t)) (e (weaken (s+t,q,m)))

theorem StrongPath.toPoint (q : StrongPath T w e x p)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    PointPath T β ρ w (costAt β ρ w e) x p := by
  refine ⟨q.time,q.interval,q.smallQ,q.smallP,q.position,q.momentum,?_,?_,?_⟩
  · have ht : |(0:ℝ)| ≤ T := by rw [abs_zero]; exact q.time
    rw [costAt,rawState,labels,data,rawQ_canonical,rawP_canonical,add_zero,
      small_identity w.pos (q.smallQ 0 ht),small_identity w.pos (q.smallP 0 ht)]
    exact q.initial
  · intro t ht z
    exact q.nonneg t ht _ _ (raw_inside (β:=β) (ρ:=ρ) w (ht.trans q.interval) z)
  · obtain ⟨K,N,h⟩ := q.controls
    exact ⟨K,N,fun t ht z => h t ht _ _
      (raw_inside (β:=β) (ρ:=ρ) w (ht.trans q.interval) z)⟩

theorem StrongPath.barrier (q : StrongPath T w e x p) (h : RegularError s a e)
    (hd : 0 < D) (hc : 0 ≤ C) (h9 : BoundNine T D C w e)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ F, OrbitMinimum T (costAt β ρ w e) F ∧ Barrier T D C β ρ w F ∧
      ChartTrack T β ρ w F x p := by
  have v := q.toPoint β ρ
  have hp := h.trials β ρ w q.interval hd hc v.nonneg h9
  obtain ⟨F,hF,hB⟩ := hp.barrier hd hc v.nonneg (h.angular β ρ w q.interval)
  exact ⟨F,hF,hB,v.track hF⟩

/-- From the single unshifted point estimate and exact vacuum initial data
to propagation of a residual-charge-zero packet. -/
theorem StrongPath.prepare (q : StrongPath T w e x p) (h : RegularError s a e)
    (hd : 0 < D) (hc : 0 ≤ C) (h9 : BoundNine T D C w e)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ F, OrbitMinimum T (costAt β ρ w e) F ∧ Barrier T D C β ρ w F ∧
      ChartTrack T β ρ w F x p ∧ ∃ ψ : ℝ → ↥neutral,
        Initialized (labels β ρ x p 0) ψ ∧ Propagates T β ρ w F (labels β ρ x p) ψ := by
  obtain ⟨F,hF,hB,v⟩ := q.barrier h hd hc h9 β ρ
  exact ⟨F,hF,hB,v,hB.prepare v hv⟩

theorem StrongPath.fixed (q : StrongPath T w e x p) (h : RegularError s a e)
    (hd : 0 < D) (hc : 0 ≤ C) (h9 : BoundNine T D C w e)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (hs : Packet.SquareSummable (labels β ρ x p 0)) :
    ∃ F, OrbitMinimum T (costAt β ρ w e) F ∧
      Propagates T β ρ w F (labels β ρ x p) (Packet.Fixed.packet _ hs) := by
  obtain ⟨F,hF,hB,v⟩ := q.barrier h hd hc h9 β ρ
  exact ⟨F,hF,hB.fixed v hv hs⟩

theorem einstein_orbit (q : StrongPath T w e x p) (h : RegularError s a e)
    (hd : 0 < D) (hc : 0 ≤ C) (h9 : BoundNine T D C w e)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ ψ : ℝ → ↥neutral, Initialized (labels β ρ x p 0) ψ ∧
      ∀ f : Labels → ℝ, Continuous f → ∀ M : ℝ, (∀ z, |f z| ≤ M) →
        UniformZero (𝓝[>] 0) T (fun h t =>
          Packet.husimi (packetState β ρ w ψ h t) h f -
          Packet.orbit f (labels β ρ x p t)) := by
  obtain ⟨_,_,_,_,ψ,hi,hp⟩ := q.prepare h hd hc h9 hv β ρ
  exact ⟨ψ,hi,hp.2.2.2.2⟩

#print axioms StrongPath.prepare
#print axioms StrongPath.fixed
#print axioms einstein_orbit
end ADM.Quantum.Osgood
