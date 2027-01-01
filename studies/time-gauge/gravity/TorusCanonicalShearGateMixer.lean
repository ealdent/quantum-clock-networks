import TorusCanonicalShearGatePhases

/-! # Coherent preparation by a single actual homogeneous oscillator gate -/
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

open Successive (fork_plus fork_minus)
variable {Z : Device} {v v' : Port}

variable {z : ℂ} {d₁ d₂ : ℝ}

/-- Complex balanced sum of identity and reflection. -/
def mixer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Q : Op H) : Op H := half • (1 + Complex.I • Q)

theorem mixer_unit {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Q : Op H} (hu : Q ∈ unitary (Op H)) (hs : Q*Q = 1) :
    mixer Q ∈ unitary (Op H) := by
  have ha := left_inv_eq_right_inv (unitary.mem_iff.mp hu).1 hs
  have he : star (mixer Q) = half • (1 - Complex.I • Q) := by
    rw [mixer,star_smul,star_add,star_smul,star_one,ha,Complex.star_def,half_conj,
      Complex.conj_I,neg_smul,sub_eq_add_neg]
  have e : (Complex.I • Q)^2 = -1 := by
    rw [sq,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,hs,neg_one_smul]
  have aux (A : Op H) (he : A^2 = -1) :
      (half • ((1:Op H)-A)) * (half • ((1:Op H)+A)) = 1 := by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,half_mul,
      sub_mul,one_mul,mul_add,mul_one,← sq,he]
    module
  rw [unitary.mem_iff,he,mixer]
  refine ⟨aux _ e,?_⟩
  simpa only [sub_neg_eq_add,← sub_eq_add_neg] using aux (-(Complex.I • Q)) (by rwa [neg_sq])

theorem mixer_cat (hs : Q x = y) : mixer Q x = cat x y Complex.I := by
  rw [mixer,cat,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,hs,smul_add,smul_smul]

theorem mixer_pre (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (h p q : ℝ) (v : Fock.Space) :
    mixer (reverseAt a ρ j h (p+q)) (pre J R a ρ j p h v) =
      cat (pre J R a ρ j p h v) (pre J R a ρ j q h v) Complex.I :=
  mixer_cat (by rw [reverse_pre,add_sub_cancel_left])

#print axioms mixer_unit
#print axioms mixer_pre
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
