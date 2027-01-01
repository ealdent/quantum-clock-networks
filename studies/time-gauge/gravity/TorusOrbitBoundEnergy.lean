import TorusOrbitBoundUniform

/-! # Clipped comparisons require only a point estimate -/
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

def pointRead (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (e : ℝ × TorusAtlas.State → ℝ) (t : ℝ) (z : Labels) :=
  e (t,weaken (data β ρ w.pos 1 (s+t) z))

theorem angular_read (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (w : Window u a) (ht : T ≤ a) {e : ℝ × TorusAtlas.State → ℝ}
    (he : ContinuousOn e (Icc (-T) T ×ˢ compactSet s a)) :
    Angular T (pointRead β ρ w e) := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (compact s a)).uniformContinuousOn_of_continuous he) ε hε
  obtain ⟨r,hr,hh⟩ := clipped_angular_control β ρ w.pos s hδ
  refine ⟨r,hr,fun t hT z θ θ' hθ hθ' hd => ?_⟩
  have ht' : |s+t-s| ≤ a := by simpa only [add_sub_cancel_left] using hT.trans ht
  have hm (y : Labels) : (t,weaken (data β ρ w.pos 1 (s+t) y)) ∈
      Icc (-T) T ×ˢ compactSet s a :=
    ⟨abs_le.mp hT,mem_compactSet (data_mem β ρ w.pos ht' 1 y)⟩
  refine h _ (hm (shiftLabel θ z)) _ (hm (shiftLabel θ' z)) ?_
  rw [Prod.dist_eq,dist_self,max_lt_iff]
  exact ⟨hδ,hh _ ht' z _ _ hθ hθ' hd⟩

/-- A single comparison value in the clipped chart. Neither the unshifted
estimate nor the finite cylinders must be invariant. -/
theorem point_barrier (hd : 0 < D) (hc : 0 ≤ C) (ht : T ≤ a)
    {e : ℝ × TorusAtlas.State → ℝ}
    (he : ContinuousOn e (Icc (-T) T ×ˢ compactSet s a))
    (hn : ∀ t, |t| ≤ T → ∀ z, 0 ≤ pointRead β ρ w e t z)
    (hp : ∀ δ > 0, ∃ (R : Finset Site) (P : Trial T R),
      (∀ t, |t| ≤ T → ∀ z, |pointRead β ρ w e t z - P.sample t z| ≤ δ) ∧
      ∀ t (ht : |t| ≤ T) z,
        |P.total β ρ w ht z| ≤ C * phi D (pointRead β ρ w e t z) + δ) :
    ∃ F, OrbitMinimum T (pointRead β ρ w e) F ∧ Barrier T D C β ρ w F := by
  refine PointTests.barrier hd hc hn ?_ (angular_read β ρ w ht he)
  intro δ hδ
  obtain ⟨R,P,hP,hr⟩ := hp δ hδ
  exact ⟨R,P,Approximates.of_point hd hc hP hn hr⟩

#print axioms angular_read
#print axioms point_barrier
end ADM.Quantum.Osgood
