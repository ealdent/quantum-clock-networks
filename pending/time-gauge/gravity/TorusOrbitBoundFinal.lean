import TorusOrbitBoundWeighted
import TorusOrbitBoundShears

/-! # A sufficient physical input with no clipped transport inequality -/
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

variable {r : ℝ}

/-- All reference estimates are posed on physical chart coordinates. The
initial center supplies one zero, with no equations for the path assumed. -/
structure WeightedPath (T D C r : ℝ) (_w : Window u a) (e : ChartState → ℝ)
    (x p : ℝ → Coord) : Prop where
  time : 0 ≤ T
  interval : T ≤ a
  smallQ : ∀ t, |t| ≤ T → ‖x t‖ ≤ a/4
  smallP : ∀ t, |t| ≤ T → ‖p t‖ ≤ a/4
  position : ContinuousOn (slots ∘ x) (Icc (-T) T)
  momentum : ContinuousOn (slots ∘ p) (Icc (-T) T)
  initial : e (weaken (s,x 0,p 0)) = 0
  estimates : ∃ (W : Band → ℝ) (v n : Slots), (∀ b, 0 < W b) ∧
    ∀ t, |t| ≤ T → ∀ q m : Coord, (s+t,q,m) ∈ domain s a →
      WeightedAt D C r W v n u e (s+t,x t,p t) (s+t,q,m)

theorem WeightedPath.path (q : WeightedPath T D C r w e x p) :
    StrongPath T w e x p := by
  obtain ⟨_,v,n,_,h⟩ := q.estimates
  exact ⟨q.time,q.interval,q.smallQ,q.smallP,q.position,q.momentum,q.initial,
    fun t ht y l hy => (h t ht y l hy).nonneg,
    v,n,fun t ht y l hy => ⟨(h t ht y l hy).controlQ,(h t ht y l hy).controlP⟩⟩

theorem WeightedPath.graph (q : WeightedPath T D C r w e x p) (hc : 0 ≤ C) :
    GraphBound T D ((2+64/a)*(2*C)) r w e x p := by
  obtain ⟨_,_,_,hW,h⟩ := q.estimates
  exact fun t ht y l hy => (h t ht y l hy).graph w.pos hc hW

theorem WeightedPath.nine (q : WeightedPath T D C r w e x p) (hc : 0 ≤ C)
    (h : RegularError s a e) : ∃ B ≥ 0, BoundNine T D B w e := by
  obtain ⟨J,_,hj⟩ := clip_derivative_cap w.pos
  have ha := w.pos
  exact ⟨(1+J^2)*((2+64/a)*(2*C)),by positivity,(q.graph hc).nine q.path h hj⟩

theorem WeightedPath.prepare (q : WeightedPath T D C r w e x p)
    (hd : 0 < D) (hc : 0 ≤ C) (h : RegularError s a e)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ F, OrbitMinimum T (costAt β ρ w e) F ∧ ChartTrack T β ρ w F x p ∧
      ∃ ψ : ℝ → ↥neutral, Initialized (labels β ρ x p 0) ψ ∧
        Propagates T β ρ w F (labels β ρ x p) ψ := by
  obtain ⟨_,hb,h9⟩ := q.nine hc h
  obtain ⟨F,hF,_,hq,hψ⟩ := q.path.prepare h hd hb h9 hv β ρ
  exact ⟨F,hF,hq,hψ⟩

theorem WeightedPath.shears (q : WeightedPath T D C r w e x p)
    (hd : 0 < D) (hc : 0 ≤ C) (h : RegularError s a e)
    (hv : LatticeExact.Vacuum c (u.z (s,x 0,p 0)) (u.W (s,x 0,p 0)))
    (ht : |t| < T) (g : Fin 5) :
    HasDerivAt (fun r => (x r).1 g) (u.velocity (s+t,x t,p t) (shearUnit g)) t ∧
    HasDerivAt (fun r => (p r).1 g) (u.force (s+t,x t,p t) (shearUnit g)) t := by
  obtain ⟨_,hb,h9⟩ := q.nine hc h
  exact q.path.shears h hd hb h9 hv ht g

#print axioms WeightedPath.nine
#print axioms WeightedPath.prepare
#print axioms WeightedPath.shears
end ADM.Quantum.Osgood
