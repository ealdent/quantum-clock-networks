import TorusSharpDynamics

/-! # Forces of the time-dependent Hamiltonian in physical units -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet.Chart (rawQ_scale rawP_scale quantum_hbar)
open TorusAtlas.Clip (data time)
open Osgood (clock_flow clockU atPlanck_pos)

def path (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h : ℝ) :=
  (clock_regular (atPlanck β h) ρ w).path

def rate (F : ℝ → Detector) (h t : ℝ) := ((F t).dilate (Real.sqrt h)).act

theorem rate_continuous {F : ℝ → Detector} (hF : TimeContinuous F) (h : ℝ) :
    Continuous (rate F h) := (hF.dilate _).act

theorem rate_scale (F : ℝ → Detector) (h t r : ℝ) :
    rate (fun t => (F t).scale r) h t = (r:ℂ) • rate F h t :=
  Detector.scale_act r ((F t).dilate _)

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)

theorem U_eq_packet (hh : 0 < h) (ψ : ℝ → ↥neutral) (t : ℝ) :
    (path β ρ w h).U h⁻¹ 0 t (ψ h) = packetState β ρ w ψ h t := by
  have hh' : (atPlanck β h).hbar = h := by rw [atPlanck_pos β hh,quantum_hbar]
  rw [packetState,clockU,← clock_flow _ _ _ (clock_regular _ _ _),hh']
  rfl

theorem K_value (hh : 0 < h) (t : ℝ) (z : Labels) :
    (clockK (atPlanck β h) ρ w t).value z =
      (-4/c) * u.H (Clock.point β ρ w t (Real.sqrt h • z)) := by
  rw [atPlanck_pos β hh]
  change (-4/c) * u.H (data β ρ w.pos (Real.sqrt h) (time s a (s+t)) z) = _
  rw [Clock.point,data,data,rawQ_scale,rawP_scale]

theorem slot_derivative (hh : 0 < h) (i : Fin 5) (v : ℂ) (t : ℝ) :
    SlotDeriv i v (clockK (atPlanck β h) ρ w t)
      (((velocityProbe β ρ w i v t).dilate (Real.sqrt h)).scale (Real.sqrt h)) := by
  intro z
  have hd := (Clock.response_deriv β ρ w i v t (Real.sqrt h • z)).scomp_of_eq 0
    ((hasDerivAt_id' (0:ℝ)).mul_const (Real.sqrt h)) (by simp)
  simp only [Function.comp_def,one_mul,smul_eq_mul] at hd
  simp only [K_value β ρ w hh,smul_add]
  have he (r : ℝ) : Real.sqrt h • r • axis (mode i) v =
      (r*Real.sqrt h) • axis (mode i) v := by rw [smul_smul,mul_comm]
  simp only [he]
  exact hd

#print axioms rate_continuous
#print axioms rate_scale
#print axioms U_eq_packet
#print axioms K_value
#print axioms slot_derivative

end ADM.Quantum.Sharp.Free
