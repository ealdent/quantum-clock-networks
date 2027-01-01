import TorusCanonicalShearGateSix
import TorusSharpRotate
import TorusSharpClip

/-! # Reflection of a genuine shear oscillator -/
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

def inversion (j : Fin 5) : Twist where
  index := Equiv.refl _
  phase μ := (-1:ℂ)^μ.count (.inl j)
  modulus μ := by simp
  charge _ := rfl

def mirror (j : Fin 5) := (inversion j).op

theorem mirror_apply (j : Fin 5) (x : ↥neutral) (μ : AllOcc) :
    (mirror j x).val μ = (-1:ℂ)^μ.count (.inl j) * x.val μ := rfl

theorem mirror_sq (j : Fin 5) : mirror j * mirror j = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  refine lp.ext (funext fun μ => ?_)
  rw [ContinuousLinearMap.mul_apply,mirror_apply,mirror_apply,← mul_assoc,← mul_pow]
  simp

theorem mirror_unit (j : Fin 5) : mirror j ∈ unitary End := by
  have e : star (mirror j) * mirror j = 1 :=
    (mirror j).norm_map_iff_adjoint_comp_self.mp (inversion j).norm_op
  exact unitary.mem_iff.mpr ⟨e,by rw [left_inv_eq_right_inv e (mirror_sq j),mirror_sq]⟩

theorem mirror_sa (j : Fin 5) : IsSelfAdjoint (mirror j) :=
  left_inv_eq_right_inv (unitary.mem_iff.mp (mirror_unit j)).1 (mirror_sq j)

private theorem seat_count (μ : Multiset Unit) :
    (μ.map (Sharp.port j)).count (.inl j) = μ.card := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons i μ ih =>
    rw [Multiset.map_cons,Multiset.card_cons]
    change (Sum.inl j ::ₘ μ.map (Sharp.port j)).count (.inl j) = _
    simp [ih]

theorem mirror_seat (j : Fin 5) (v : AntiWick.Fock Unit) :
    mirror j (seat j v) = seat j (rot (rot v)) := by
  have he (μ : Multiset Unit) : mirror j (seat j (basis Unit μ)) =
      seat j (rot (rot (basis Unit μ))) := by
    rw [Sharp.rot_basis,map_smul,Sharp.rot_basis,smul_smul,← mul_pow,Complex.I_mul_I,map_smul]
    apply Subtype.ext
    refine lp.ext (funext fun ν => ?_)
    rw [mirror_apply]
    change _ = (-1:ℂ)^μ.card * (seat j (basis Unit μ)).val ν
    rw [Sharp.seat_basis,← basis_left (ι:=AllMode) ν,
      orthonormal_iff_ite.mp (basis AllMode).orthonormal]
    split
    · subst ν; rw [seat_count]
    · simp
  have hs := (basis Unit).hasSum_repr v
  have hl := (mirror j).hasSum ((seat j).toContinuousLinearMap.hasSum hs)
  have hr := (seat j).toContinuousLinearMap.hasSum
    (rot.toLinearIsometry.toContinuousLinearMap.hasSum (rot.toLinearIsometry.toContinuousLinearMap.hasSum hs))
  exact hl.unique (hr.congr_fun fun μ => by
    simp only [LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,map_smul,he])

#print axioms mirror_unit
#print axioms mirror_seat
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
