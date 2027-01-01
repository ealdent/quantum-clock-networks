import TorusOrbitBoundCover

/-! # Projected angular action on the clipped Einstein chart -/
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

theorem modeRotation_continuous (S : Finset Site) :
    Continuous (fun v : Point × LatticeChart.Coord S => LatticeChart.orbit v.1 v.2) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro b
  fin_cases b
  · simp only [Fin.zero_eta,LatticeChart.orbit,LatticeCharge.rotate_sine,
      LatticeChart.extend_at _ _ i.property, LocalHessian.phase]
    fun_prop
  · simp only [Fin.mk_one,LatticeChart.orbit,LatticeCharge.rotate_cosine,
      LatticeChart.extend_at _ _ i.property, LocalHessian.phase]
    fun_prop

theorem action_continuous (S : Finset Site) :
    Continuous (fun v : Point × Input S => action v.1 v.2) := by
  have hx := (modeRotation_continuous S).comp
    (f := fun v : Point × Input S => (v.1,v.2.2.1.2)) (by fun_prop)
  have hp := (modeRotation_continuous S).comp
    (f := fun v : Point × Input S => (v.1,v.2.2.2.2)) (by fun_prop)
  unfold Function.comp at hx hp
  exact continuous_snd.fst.prodMk
    ((continuous_snd.snd.fst.fst.prodMk hx).prodMk
      (continuous_snd.snd.snd.fst.prodMk hp))

def angled (S : Finset Site) (θ : I → ℝ) (d : Input S) : Input S :=
  action (θ 0 • TorusSpace.axis 0) (action (θ 1 • TorusSpace.axis 1) (action (θ 2 • TorusSpace.axis 2) d))

theorem angled_continuous (S : Finset Site) :
    Continuous (fun v : (I → ℝ) × Input S => angled S v.1 v.2) := by
  have h (j : I) : Continuous (fun v : (I → ℝ) × Input S => v.1 j • TorusSpace.axis j) := by fun_prop
  have h₂ := (action_continuous S).comp ((h 2).prodMk continuous_snd)
  have h₁ := (action_continuous S).comp ((h 1).prodMk h₂)
  have h₀ := (action_continuous S).comp ((h 0).prodMk h₁)
  simpa only [Function.comp_def,angled] using h₀

theorem angle_project (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : 0 < a)
    (S : Finset Site) (θ : I → ℝ) (t : ℝ) (z : Labels) :
    project S (data β ρ ha 1 t (shiftLabel θ z)) =
      angled S θ (project S (data β ρ ha 1 t z)) := by
  have h (j : I) (y : Labels) :
      project S (data β ρ ha 1 t (turn (direction j) (θ j) y)) =
        action (θ j • TorusSpace.axis j) (project S (data β ρ ha 1 t y)) :=
    turned (unitFrame β) ρ ha S t j (θ j) y
  unfold shiftLabel
  rw [h 0,h 1,h 2]
  rfl

#print axioms angle_project
end ADM.Quantum.Osgood
