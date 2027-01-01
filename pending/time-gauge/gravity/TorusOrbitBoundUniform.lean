import TorusOrbitBoundFinite

/-! # Uniform control of translated clipped data on all raw labels -/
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

theorem finite_angular_control (S : Finset Site) (s a : ℝ)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ domain s a, ∀ θ ∈ angleBox, ∀ θ' ∈ angleBox, dist θ θ' < δ →
      dist (weaken (includeFinite S (angled S θ (project S y))))
        (weaken (includeFinite S (angled S θ' (project S y)))) < ε := by
  let r := ‖project S‖ * (a + ‖((s,0,0) : TorusAtlas.State)‖)
  let K := Metric.closedBall (0 : Input S) r
  have hK : IsCompact K := isCompact_closedBall _ _
  have hp (y : TorusAtlas.State) (hy : y ∈ domain s a) : project S y ∈ K := by
    have hb := Metric.mem_closedBall.mp hy
    rw [dist_eq_norm] at hb
    unfold K
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ((project S).le_opNorm y).trans (mul_le_mul_of_nonneg_left
      ((norm_le_norm_sub_add y ((s,0,0):TorusAtlas.State)).trans (by linarith)) (norm_nonneg _))
  let f := fun x : (I → ℝ) × Input S => weaken (includeFinite S (angled S x.1 x.2))
  have hf : Continuous f :=
    weaken.continuous.comp ((includeFinite S).continuous.comp (angled_continuous S))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((angleBox_compact.prod hK).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  refine ⟨δ,hδ,fun y hy θ hθ θ' hθ' hh =>
    h (θ,project S y) ⟨hθ,hp y hy⟩ (θ',project S y) ⟨hθ',hp y hy⟩ ?_⟩
  simpa only [Prod.dist_eq,dist_self,max_lt_iff] using And.intro hh hδ

theorem clipped_angular_control (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (ha : 0 < a) (s : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ r, |r-s| ≤ a → ∀ z θ θ', θ ∈ angleBox → θ' ∈ angleBox →
      dist θ θ' < δ →
      dist (weaken (data β ρ ha 1 r (shiftLabel θ z)))
        (weaken (data β ρ ha 1 r (shiftLabel θ' z))) < ε := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨S,hS⟩ := (distance_zero s a he).exists
  obtain ⟨δ,hδ,h⟩ := finite_angular_control S s a he
  refine ⟨δ,hδ,fun r hr z θ θ' hθ hθ' hd => ?_⟩
  have h₁ := hS _ (data_mem β ρ ha hr 1 (shiftLabel θ z))
  have h₂ := hS _ (data_mem β ρ ha hr 1 (shiftLabel θ' z))
  have h₃ := h _ (data_mem β ρ ha hr 1 z) θ hθ θ' hθ' hd
  rw [← angle_project,← angle_project] at h₃
  simp only [TorusAtlas.cutoff_eq,ContinuousLinearMap.comp_apply] at h₁ h₂
  rw [dist_comm] at h₁
  exact (dist_triangle4 _ _ _ _).trans_lt
    (lt_of_lt_of_eq (add_lt_add (add_lt_add h₁ h₃) h₂) (by ring))

#print axioms clipped_angular_control
end ADM.Quantum.Osgood
