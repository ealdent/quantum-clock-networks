import TorusCanonicalShearGateReverse

/-! # A shear-only parity measurement after the two-port experiment -/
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

theorem plain_start (hQ : Q ∈ unitary End) (v : ↥neutral) :
    plain hQ (start v) = start (Q v) := by
  change join (Q v) (Q 0) = join (Q v) 0
  rw [map_zero]

theorem plain_square (hQ : Q ∈ unitary End) (hs : Q*Q = 1) : plain hQ * plain hQ = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  change join (Q (Q z.ofLp.1)) (Q (Q z.ofLp.2)) = z
  rw [← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,hs]
  rfl

/-- Pulse then bin the homogeneous oscillator parity. Both control-qubit values
are kept. The two order outcomes are added, without postselection. -/
def score (D Z : Device) (x : ↥neutral) :=
  ∑ b : Bool, ‖fork Z 0 (arm₂ D (start x) b)‖^2

theorem score_eq (D Z : Device) (x : ↥neutral) :
    score D Z x =
      (‖fork Z 0 (D (start x))‖^2 + ‖fork Z 0 (start x)‖^2)/2 := by
  rw [score,Fintype.sum_bool]
  simp only [arm₂,ADM.Slice.GraphFlux.arm,if_true,Bool.false_eq_true,if_false,neg_smul,
    sub_neg_eq_add,map_smul,map_sub,map_add]
  rw [norm_smul,norm_smul (1/2:ℂ),norm_div,norm_one,Complex.norm_ofNat,mul_pow,mul_pow,
    norm_sub_sq (𝕜:=ℂ),norm_add_sq (𝕜:=ℂ),norm_smul,Complex.norm_I,one_mul]
  ring

theorem score_total (hd : D ∈ unitary Device) (hz : Z ∈ unitary Device) (x : ↥neutral) :
    score D Z x + (∑ b : Bool, ‖fork Z 1 (arm₂ D (start x) b)‖^2) = ‖x‖^2 := by
  rw [score,← Finset.sum_add_distrib]
  have h (b : Bool) := (fork_complete hz).iso (arm₂ D (start x) b)
  simp only [Fin.sum_univ_two] at h
  simp_rw [h]
  rw [Fintype.sum_bool,add_comm,complete hd,LinearIsometry.norm_map]

theorem score_bound (hd : D ∈ unitary Device) (hz : Z ∈ unitary Device) (x : ↥neutral) :
    |score D Z x| ≤ ‖x‖^2 := by
  rw [abs_of_nonneg (show 0 ≤ score D Z x from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
    (score_total hd hz x)

theorem score_normal (hd : D ∈ unitary Device) (hz : Z ∈ unitary Device) (hx : x ≠ 0) :
    |score D Z (normalized x) - score D Z x| ≤ |‖x‖^2-1| := by
  have he : score D Z x = ‖x‖^2 * score D Z (normalized x) := by
    have hx' : (‖x‖:ℂ) • normalized x = x := by
      rw [normalized,smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr hx)]
    conv_lhs => rw [← hx']
    simp only [score_eq,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_norm,mul_pow]
    ring
  have hk := score_bound hd hz (normalized x)
  rw [normalized_unit hx,one_pow] at hk
  rw [he,← one_sub_mul,abs_mul,abs_sub_comm (‖x‖^2)]
  exact mul_le_of_le_one_right (abs_nonneg _) hk

#print axioms plain_square
#print axioms score_normal
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
