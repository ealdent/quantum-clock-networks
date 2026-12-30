import TorusOrbitBoundContinuity

/-! # Uniform angular continuity produces global finite grids -/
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

def Angular (T : ℝ) (E : ℝ → Labels → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t, |t| ≤ T → ∀ z θ θ', θ ∈ angleBox → θ' ∈ angleBox →
    dist θ θ' < δ → dist (E t (shiftLabel θ z)) (E t (shiftLabel θ' z)) < ε

theorem OrbitMinimum.grid (p : OrbitMinimum T E F) (h : Angular T E) :
    Grid T (translateFamily E) F := by
  classical
  refine ⟨p.lower,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hd⟩ := h ε hε
  obtain ⟨A,hA,hfin,hcov⟩ := angleBox_compact.finite_cover_balls hδ
  have cover (θ : I → ℝ) (ht : θ ∈ angleBox) :
      ∃ q ∈ A, dist θ q < δ := by
    obtain ⟨q,hq⟩ := mem_iUnion.mp (hcov ht)
    obtain ⟨hqA,hq'⟩ := mem_iUnion.mp hq
    exact ⟨q,hqA,Metric.mem_ball.mp hq'⟩
  obtain ⟨b,hb⟩ := angleBox_nonempty
  obtain ⟨b',hb',_⟩ := cover b hb
  refine ⟨hfin.toFinset,⟨b',hfin.mem_toFinset.mpr hb'⟩,fun t ht z => ?_⟩
  obtain ⟨θ,hθ,eq⟩ := p.attains t ht z
  obtain ⟨q,hq,hq'⟩ := cover θ hθ
  have hh := hd t ht z θ q hθ (hA hq) hq'
  rw [Real.dist_eq,eq] at hh
  exact ⟨q,hfin.mem_toFinset.mpr hq,by
    unfold translateFamily
    linarith only [(abs_lt.mp hh).1]⟩

theorem PointTests.barrier (hd : 0 < D) (hc : 0 ≤ C)
    (hn : ∀ t, |t| ≤ T → ∀ z, 0 ≤ E t z)
    (p : PointTests T D C β ρ w E) (h : Angular T E) :
    ∃ F, OrbitMinimum T E F ∧ Barrier T D C β ρ w F := by
  obtain ⟨F,hF⟩ := p.minimum
  refine ⟨F,hF,Barrier.of_point hd hc (fun t ht z => ?_) (hF.grid h) p⟩
  obtain ⟨θ,_,hθ⟩ := hF.attains t ht z
  rw [← hθ]
  exact hn t ht _

#print axioms PointTests.barrier
end ADM.Quantum.Osgood
