import TorusCanonicalShearGateColor

/-! # Balanced same-radiation superpositions without normalization or a record of the arm -/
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

/-- Halfway reflection of the marked shear and identity on all radiation. -/
def axis (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h b : ℝ) : Device :=
  plain (reverse_unit a ρ j h b)

theorem axis_unit (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h b : ℝ) :
    axis a ρ j h b ∈ unitary Device :=
  (plain_sim _).unit

theorem axis_square (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h b : ℝ) :
    axis a ρ j h b * axis a ρ j h b = 1 :=
  plain_square _ (reverse_sq a ρ j h b)

theorem plus_projective {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : Op H} (hh : U ∈ unitary (Op H)) (he : U*U = 1) :
    IsStarProjection (fork U 0) := by
  have hu := left_inv_eq_right_inv (unitary.mem_iff.mp hh).1 he
  rw [fork,if_pos rfl]
  constructor
  · change _ * _ = _
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_add,mul_one,add_mul,one_mul,he,
      add_comm U 1,← two_smul ℂ (1+U),smul_smul]
    congr 1
    norm_num
  · change star _ = _
    simp [star_smul,hu]

theorem axis_projective (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h b : ℝ) :
    IsStarProjection (fork (axis a ρ j h b) 0) :=
  plus_projective (axis_unit a ρ j h b) (axis_square a ρ j h b)

theorem exchange_real (hQ : Q ∈ unitary End) (hs : Q x = y) (ht : Q y = x) :
    (⟪x,y⟫_ℂ).im = 0 := by
  have h := (Causal.gate hQ).inner_map_map x y
  change ⟪Q x,Q y⟫_ℂ = _ at h
  rw [hs,ht,← inner_conj_symm] at h
  have g := congrArg Complex.im h
  rw [Complex.conj_im] at g
  linarith

theorem balanced_unit (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hr : (⟪x,y⟫_ℂ).im = 0) :
    ‖cat x y Complex.I‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [cat,norm_add_sq (𝕜:=ℂ),inner_smul_left,inner_smul_right,RCLike.re_to_complex,
    half_conj,← mul_assoc,← mul_assoc,← sq,half_sq,mul_assoc,
    Complex.mul_re,Complex.mul_im,Complex.mul_re]
  simp only [norm_smul,norm_mul,half_norm,hx,hy,Complex.norm_I,mul_one,hr]
  norm_num

theorem balanced_initial (hQ : Q ∈ unitary End) (hs : Q x = y) (ht : Q y = x) :
    score 1 (plain hQ) (cat x y Complex.I) =
      (score 1 (plain hQ) x + score 1 (plain hQ) y)/2 := by
  have he : fork Q 0 y = fork Q 0 x := by
    rw [fork_plus,fork_plus,hs,ht,add_comm]
  have ha : fork Q 0 (cat x y Complex.I) = (half*(1+Complex.I)) • fork Q 0 x := by
    rw [cat,map_add,map_smul,map_smul,he,mul_add,mul_one,add_smul]
  have hb : ‖1 + Complex.I‖^2 = 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply];norm_num
  simp only [score_eq,ContinuousLinearMap.one_apply,pass_start,LinearIsometry.norm_map,
    ha,he,norm_smul,norm_mul,mul_pow,half_norm,hb]
  ring

#print axioms axis_projective
#print axioms balanced_initial
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
