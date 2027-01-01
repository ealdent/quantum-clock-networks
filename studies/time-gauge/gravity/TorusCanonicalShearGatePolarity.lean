import TorusCanonicalShearGateFinish

/-! # Normalized parity preparations and their exact initial probability -/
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

variable {z : ℂ}

def state (x y : ↥neutral) (z : ℂ) := normalized (cat x y z)

theorem cat_near (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ‖⟪x,y⟫_ℂ‖ ≤ δ)
    (hz : ‖z‖ = 1) : |‖cat x y z‖^2-1| ≤ δ := by
  rw [cat,norm_add_sq (𝕜:=ℂ),inner_smul_left,inner_smul_right,RCLike.re_to_complex,
    norm_smul,norm_smul,norm_mul,hz,hx,hy,mul_one,mul_one,half_norm]
  have hp := Complex.abs_re_le_norm (conj half * (half*z*⟪x,y⟫_ℂ))
  rw [norm_mul,norm_mul,norm_mul,hz,mul_one,Complex.norm_conj,← mul_assoc ‖half‖,← sq,half_norm] at hp
  rw [abs_le] at hp ⊢
  constructor <;> linarith only [hxy,hp]

theorem state_unit (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ‖⟪x,y⟫_ℂ‖ ≤ δ) (he : δ < 1)
    (hz : ‖z‖ = 1) : ‖state x y z‖ = 1 := by
  apply normalized_unit
  intro hn
  have hp := cat_near hx hy hxy hz
  rw [hn,norm_zero] at hp
  norm_num at hp
  exact he.not_ge hp

theorem score_state (hd : D ∈ unitary Device) (hz : Z ∈ unitary Device)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ‖⟪x,y⟫_ℂ‖ ≤ δ) (he : δ < 1)
    (hk : ‖z‖ = 1) :
    |score D Z (state x y z) - score D Z (cat x y z)| ≤ δ := by
  have hp := cat_near hx hy hxy hk
  refine (score_normal hd hz ?_).trans hp
  intro hn
  rw [hn,norm_zero] at hp
  norm_num at hp
  exact he.not_ge hp

theorem state_eigen (hx : Q x = y) (hy : Q y = x) (hz : z^2 = 1) :
    Q (state x y z) = z • state x y z := by
  rw [state,normalized,map_smul,smul_comm z]
  congr 1
  rw [cat,map_add,map_smul,map_smul,hx,hy,smul_add,smul_smul,smul_smul,
    show z*(half*z) = half by rw [mul_left_comm,← sq,hz,mul_one],mul_comm z,add_comm]

theorem state_orthogonal (hQ : Q ∈ unitary End) (hx : Q x = y) (hy : Q y = x) :
    ⟪state x y 1,state x y (-1)⟫_ℂ = 0 := by
  have hk := (Causal.gate hQ).inner_map_map (state x y 1) (state x y (-1))
  change ⟪Q _,Q _⟫_ℂ = _ at hk
  rw [state_eigen hx hy (one_pow _),state_eigen hx hy (by norm_num),one_smul,
    neg_one_smul,inner_neg_right] at hk
  apply (mul_eq_zero.mp (show (2:ℂ) * _ = 0 by rw [two_mul,← neg_eq_iff_add_eq_zero];exact hk)).resolve_left
  norm_num

theorem state_initial (hQ : Q ∈ unitary End) (hx : Q x = y) (hy : Q y = x)
    (hu : ‖state x y 1‖ = 1) :
    score 1 (plain hQ) (state x y 1) = 1 ∧ score 1 (plain hQ) (state x y (-1)) = 0 := by
  simp only [score_eq,ContinuousLinearMap.one_apply,fork_plus,plain_start,
    state_eigen hx hy (show (1:ℂ)^2=1 by norm_num),
    state_eigen hx hy (show (-1:ℂ)^2=1 by norm_num),one_smul,neg_one_smul,
    map_neg,add_neg_cancel,smul_zero,norm_zero]
  rw [← two_smul ℂ (start (state x y 1)),smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul,LinearIsometry.norm_map,hu]
  norm_num

#print axioms state_initial
#print axioms state_orthogonal
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
