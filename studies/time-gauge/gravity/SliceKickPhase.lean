import SliceKickVacuum
import SlicePhaseBase

/-! # The vacuum probe is the exponential of the observed operator -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End neutral vacuum)
open Motion.Readout (meter detector hermitian contraction)
variable {a h r p : ℝ} {j : Fin 5} {ρ : TorusQuantum.Width}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (Launch WaveBounds)
open Motion.Readout (pointer speed speed_pos)
open AntiWick.Infinite (vacuum_unit)
open AntiWick.Infinite.Packet (vacuum_localized)
open Sharp.Free (path U_eq_packet)
open Osgood (expect UniformZero)
variable {s c T ε δ t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}


private theorem path_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : TorusUnitary.Path E) (Y : Pair.Op E) (a h p : ℝ)
    (hd : ∀ r, A.generator (-(a/h)) r = (Complex.I * (↑(a/h):ℂ)) • Y) :
    A.U (-(a/h)) 0 p = kick (a*p/h) Y := by
  let G := (Complex.I * (↑(a/h):ℂ)) • Y
  let F := fun r : ℝ => NormedSpace.exp ℝ (r • G)
  have hf : A.Flow (-(a/h)) univ F := by
    intro r _
    have he : A.generator (-(a/h)) r = G := hd r
    change HasDerivAt F (A.generator (-(a/h)) r * F r) r
    rw [he]
    exact hasDerivAt_exp_smul_const' G r
  have h₀ : A.U (-(a/h)) 0 0 = F 0 := by
    rw [A.U_self]
    simp only [F,zero_smul,NormedSpace.exp_zero]
  have hu := (A.U_flow (-(a/h)) 0).unique hf isOpen_univ convex_univ (mem_univ 0) h₀
  refine (hu (mem_univ p)).trans ?_
  change NormedSpace.exp ℝ (p • G) = kick _ _
  rw [kick]
  apply congrArg (NormedSpace.exp ℝ)
  unfold G
  rw [← Complex.coe_smul,smul_smul]
  apply congrArg (fun b : ℂ => b • Y)
  push_cast
  ring

theorem pulse_eq_kick (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) :
    pulse a ρ j h p = kick (a*p/h) (meter a ρ j h) := by
  refine path_eq (pulsePath a ρ j h) _ _ _ _ ?_
  intro r
  exact ContinuousLinearMap.ext (pulse_generator a ρ j h r)

theorem pulse_unitary (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) :
    pulse a ρ j h p ∈ unitary End := by
  rw [pulse_eq_kick]
  exact kick_unitary _ (hermitian a ρ j h)

/-- The response is observed as a single Heisenberg difference on the fixed
vacuum. The sign convention is pulsed minus unpulsed. -/
theorem vacuum_shift (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    UniformZero (𝓝[>] 0) T (fun h t =>
      let V := pulse a ρ j h p
      let B := future β ρ w j h t
      ‖(star V * B * V - B) vacuum - (pointer u a γ j t : ℂ) • vacuum‖) := by
  intro η hη
  filter_upwards [vacuum_commutator q w hb β ρ η hη] with h he t ht
  let V := pulse a ρ j h p
  let B := future β ρ w j h t
  have hu : V * star V = 1 := (unitary.mem_iff.mp (pulse_unitary a ρ j h p)).2
  change |‖(star V * B * V - B) vacuum - (pointer u a γ j t : ℂ) • vacuum‖| < η
  rw [← pulse_norm a ρ j h p]
  change |‖V ((star V * B * V - B) vacuum - (pointer u a γ j t : ℂ) • vacuum)‖| < η
  rw [map_sub,map_smul,← ContinuousLinearMap.mul_apply V,mul_sub,
    ← mul_assoc,← mul_assoc,hu,one_mul]
  exact he t ht

#print axioms pulse_eq_kick
#print axioms pulse_unitary
#print axioms vacuum_shift
end ADM.Slice.Kick
