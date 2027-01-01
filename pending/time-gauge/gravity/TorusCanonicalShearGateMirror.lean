import TorusCanonicalShearGateOdd
import TorusSharpJointBasis

/-! # Shear reflection on all neutral sectors, with arbitrary spectators -/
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

open AntiWick.Infinite (ket component)
open Spectator (index index_seat twist leaves)

theorem mirror_twist (r : Fluct.Rest (.inl j)) (hr : momentum r.val = 0) :
    Commute (mirror j) (twist r hr).op := by
  change mirror j * _ = _ * mirror j
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  refine lp.ext (funext fun μ => ?_)
  obtain ⟨n,s,rfl⟩ := Fluct.seats_cover (.inl j) μ
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,mirror_apply,
    Twist.op_apply,Twist.op_apply,mirror_apply]
  simp only [twist,one_mul,index_seat,Fluct.count_seat]

theorem mirror_meter_ket (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ)
    (μ : AllOcc) (hm : momentum μ = 0) :
    mirror j (Readout.meter a ρ j h (ket μ hm)) =
      -(Readout.meter a ρ j h (mirror j (ket μ hm))) := by
  obtain ⟨n,r,rfl⟩ := Fluct.seats_cover (.inl j) μ
  have hr : momentum r.val = 0 := by
    ext k
    simpa [momentum,Fluct.seat,show AntiWick.Infinite.component k (.inl j) = 0 by rfl] using congrFun hm k
  let m := Multiset.replicate n ()
  let o : Fluct.Rest (.inl j) := ⟨0,by simp⟩
  have he : m.map (Sharp.port j) = Fluct.seat (.inl j) n o := by
    simp [m,Sharp.port,Fluct.seat,o]
  have he' : index r (Fluct.seat (.inl j) n r) = m.map (Sharp.port j) := by
    rw [index_seat,he,Equiv.swap_apply_right]
  have hs : ket (Fluct.seat (.inl j) n r) hm = (twist r hr).op (seat j (basis Unit m)) := by
    apply Subtype.ext
    refine lp.ext (funext fun ν => ?_)
    change basis AllMode _ ν = _
    rw [Twist.op_apply,Sharp.seat_basis]
    simp only [twist,one_mul]
    have hiff := (index r).injective.eq_iff (a:=ν) (b:=Fluct.seat (.inl j) n r)
    rw [he'] at hiff
    rw [← basis_left (ι:=AllMode) ν,← basis_left (ι:=AllMode) (index r ν)]
    simp only [orthonormal_iff_ite.mp (basis AllMode).orthonormal,hiff]
  have hb : Commute (twist r hr).op (Readout.meter a ρ j h) := by
    refine Spectator.shear_only _ (leaves r hr) ((Readout.detector a ρ j).dilate (Real.sqrt h)) ?_
    intro k hk z b
    change TorusAtlas.Clip.single 1 ((a⁻¹ • Osgood.shearX ρ)
      (Real.sqrt h • Function.update z k b (.inl j))) = _
    rw [Function.update_of_ne hk];rfl
  let F := (twist r hr).op
  have h₁ (v : ↥neutral) : mirror j (F v) = F (mirror j v) :=
    DFunLike.congr_fun (mirror_twist r hr).eq v
  have h₂ (v : ↥neutral) :
      Readout.meter a ρ j h (F v) = F (Readout.meter a ρ j h v) :=
    DFunLike.congr_fun hb.eq.symm v
  rw [hs,h₂,h₁,h₁,h₂,mirror_meter_seat,map_neg]

theorem mirror_meter (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h : ℝ) :
    mirror j * Readout.meter a ρ j h = -(Readout.meter a ρ j h) * mirror j := by
  apply ContinuousLinearMap.ext
  intro v
  have hv := Sharp.Free.e_expansion v
  simp only [Sharp.Free.j_e] at hv
  refine ((mirror j * Readout.meter a ρ j h).hasSum hv).unique
    (((-(Readout.meter a ρ j h) * mirror j).hasSum hv).congr_fun fun μ => ?_)
  simp only [map_smul,ContinuousLinearMap.mul_apply,ContinuousLinearMap.neg_apply,
    mirror_meter_ket]

#print axioms mirror_meter
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
