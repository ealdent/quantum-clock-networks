import TorusCanonicalShearGateReflect

/-! # Anti-Wick parity for the actual bounded metric reading -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
open ADM.Slice (kick kick_unitary kick_intertwine)
open ADM.Slice.GroupLaw (kick_zero kick_add)
open ADM.Gowdy.Weyl (phase phase_zero phase_norm phase_add phase_star)
open Causal (gate arm apply_norm order_povm controlled controlled_apply)
open Successive (Complete fork fork_complete)
variable {i : Site} {U V G : End}

open AntiWick.Infinite (vacuum vacuum_unit)
open ADM.Slice.Pointer (Gate)
open Pair.Sample (ev)
open Readout (meter pointer)
variable {s c a T ε p h t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width} {β : ScaleTT.Frame}
  {p₁ p₂ T₁ T₂ ε₁ ε₂ : ℝ}
  {γ₁ γ₂ : ℝ → TorusAtlas.State}

open ADM.Slice.Kick (pulse pulse_norm pulse_unitary pulse_eq_kick)
open ADM.Slice.Tidal
open Fock (WaveMode)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {w : Window u a}
  {K : Set Fock.Space} {δ C : ℝ}

variable {Y : ℝ → ℝ → End} {d : ℝ → ℝ} {J : Reserve E} {R : ℕ}

open Surface (Source Trial)
open Pair.Sample (IsPOVM)
open ADM.Slice.GraphFlux (chance)

variable {M : ℕ → Marks} {Z : ℝ → ℝ → End} {e : ℝ → ℝ}

variable {A B : Wire} {b : ℝ → Surface.Trial} {r : ℝ → ℝ}

namespace Synthesis
open ADM.Slice.Block (join join_sq)
open ADM.Slice.Pointer (Ports)
open ADM.Slice.Pair (Op)

variable {P Q : End} {α l : ℝ}

variable {D D' : Device} {e e' : ℝ} {L : Marks} {n k : ℕ}

open Regraph (cat cat_norm contrast visibility bright_eq)
open ADM.Slice.Branch.Coherent (select select_projection select_born)
variable {x y : ↥neutral}

open ADM.Slice.Branch (normalized normalized_unit)
open ADM.Slice.Branch.Coherent (align align_unit align_inner align_orthogonal half_scale)
variable {x' y' : ↥neutral}

open Sharp (rot seat clipped clipped_continuous clipped_le quant)
open AntiWick (operator_inner integral_turn turn basis basis_left)
open MeasureTheory

private theorem odd_sym (k : ℝ) (v : AntiWick.Fock Unit) :
    rot (rot (quant (clipped_continuous 1 k) (clipped_le one_pos k) v)) =
      -(quant (clipped_continuous 1 k) (clipped_le one_pos k) (rot (rot v))) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨w,rfl⟩ := rot.surjective y
  obtain ⟨y,rfl⟩ := rot.surjective w
  have turn_twice (z : Unit → ℂ) :
      turn (fun _ => 1) (π/2) (turn (fun _ => 1) (π/2) z) () = -(z ()) := by
    simp only [turn,Bargmann.phase,mul_one,Complex.ofReal_div,Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I,← mul_assoc,Complex.I_mul_I,neg_one_mul]
  rw [inner_neg_right,rot.inner_map_map,rot.inner_map_map,quant,operator_inner,operator_inner,
    ← integral_neg]
  symm
  rw [← integral_turn (fun _ : Unit => 1) (π/2),← integral_turn (fun _ : Unit => 1) (π/2)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← Sharp.rot_coherent,← Sharp.rot_coherent,rot.inner_map_map,rot.inner_map_map,
    rot.inner_map_map,rot.inner_map_map,turn_twice,Complex.neg_re,Sharp.clipped_odd]
  simp

theorem mirror_meter_seat (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ)
    (v : AntiWick.Fock Unit) :
    mirror j (Readout.meter a ρ j h (seat j v)) = -(Readout.meter a ρ j h (mirror j (seat j v))) := by
  let k := ADM.Slice.Kick.gain a ρ * Real.sqrt h
  have ht (z : AllMode → ℂ) :
      ((Readout.detector a ρ j).dilate (Real.sqrt h)).value z = clipped 1 k (z (.inl j)).re := by
    change TorusAtlas.Clip.single 1 ((a⁻¹ • Osgood.shearX ρ)
      ((Real.sqrt h • z) (.inl j))) = TorusAtlas.Clip.single 1 _
    simp only [Osgood.shearX,ContinuousLinearMap.smul_apply,Complex.reCLM_apply,
      Pi.smul_apply,Complex.smul_re,smul_eq_mul,k,ADM.Slice.Kick.gain]
    congr 1
    ring
  have he (v : AntiWick.Fock Unit) :
      Readout.meter a ρ j h (seat j v) = seat j (quant (clipped_continuous 1 k)
        (clipped_le one_pos k) v) :=
    Sharp.seat_act j (clipped_continuous 1 k) (clipped_le one_pos k) _ ht v
  rw [he,mirror_seat,mirror_seat,he,odd_sym,map_neg]

#print axioms mirror_meter_seat
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
