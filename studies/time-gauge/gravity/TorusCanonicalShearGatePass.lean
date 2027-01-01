import TorusCanonicalShearGatePolarity

/-! # Error of the parity-only readout -/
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

theorem pass_le (hZ : Z ∈ unitary Device) (v : Port) :
    ‖fork Z 0 v‖ ≤ ‖v‖ := by
  have hk := (fork_complete hZ).iso v
  rw [Fin.sum_univ_two] at hk
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq hk)

theorem pass_cost (hZ : Z ∈ unitary Device) (hv : ‖v‖ ≤ 2) (hv' : ‖v'‖ ≤ 2) :
    |‖fork Z 0 v‖^2 - ‖fork Z 0 v'‖^2| ≤ 4*‖v-v'‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine mul_le_mul ?_ ((abs_norm_sub_norm_le _ _).trans ?_) (abs_nonneg _) (by norm_num)
  · linarith only [(pass_le hZ v).trans hv,(pass_le hZ v').trans hv']
  · rw [← map_sub];exact pass_le hZ _

theorem pass_start (hQ : Q ∈ unitary End) (x : ↥neutral) :
    fork (plain hQ) 0 (start x) = start (fork Q 0 x) := by
  rw [fork_plus,fork_plus,plain_start,map_smul,map_add]

theorem pass_x (hQ : Q ∈ unitary End) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ‖⟪x,y⟫_ℂ‖ ≤ δ) (hs : Q x = y) :
    |‖fork (plain hQ) 0 (start x)‖^2 - 1/2| ≤ δ/2 := by
  rw [pass_start,LinearIsometry.norm_map,fork_plus,hs,norm_smul,norm_div,norm_one,
    Complex.norm_ofNat,mul_pow,norm_add_sq (𝕜:=ℂ),hx,hy,RCLike.re_to_complex]
  have hk := (Complex.abs_re_le_norm _).trans hxy
  rw [abs_le] at hk ⊢
  constructor <;> linarith only [hk]

theorem pass_branch (hD : D ∈ unitary Device) (hQ : Q ∈ unitary End)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ‖⟪x,y⟫_ℂ‖ ≤ δ) (hs : Q x = y)
    {b : ℝ} (h : ‖D (start x)-phase b • start x‖ ≤ δ) :
    |score D (plain hQ) x - 1/2| ≤ 3*δ := by
  have hk := pass_cost (plain_sim hQ).unit
    (show ‖D (start x)‖ ≤ 2 by
      change ‖asGate hD _‖ ≤ _
      rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,hx];norm_num)
    (show ‖phase b • start x‖ ≤ 2 by
      rw [norm_smul,phase_norm,LinearIsometry.norm_map,hx];norm_num)
  rw [map_smul,norm_smul,phase_norm,one_mul] at hk
  have hh := pass_x hQ hx hy hxy hs
  rw [score_eq]
  rw [abs_le] at hk hh ⊢
  constructor <;> linarith only [hk,hh,h,(norm_nonneg _).trans hxy]

#print axioms pass_branch
end Synthesis
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
