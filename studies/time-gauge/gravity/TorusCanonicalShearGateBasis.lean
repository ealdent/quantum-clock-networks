import TorusCanonicalShearGateLoop
import SliceBranchCoherentBase

/-! # Orthogonality of two physical preparations requires no orthogonality of the shears -/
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

namespace Regraph
open ADM.Slice.Branch.Coherent (select select_apply select_fix select_projection)
variable {U : Datum} {x y : ↥neutral}


abbrev Word := Multiset WaveMode
def branchKet (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (p h : ℝ) (μ : Word) : ↥neutral :=
  pre J R a ρ j p h (waveBasis μ)

theorem branchKet_unit (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (p h : ℝ) (μ : Word) :
    ‖branchKet J R a ρ j p h μ‖ = 1 :=
  ((pre J R a ρ j p h).norm_map _).trans (waveBasis.orthonormal.norm_eq_one μ)

theorem tag {μ : Word} {L : Marks} (hm : μ ∈ L) :
    carrierCut L (waveBasis μ) = waveBasis μ := by
  classical
  rw [carrierCut_apply,Finset.sum_eq_single_of_mem μ hm]
  · rw [orthonormal_iff_ite.mp waveBasis.orthonormal,if_pos rfl,one_smul]
  · intro ν _ h
    rw [orthonormal_iff_ite.mp waveBasis.orthonormal,if_neg h,zero_smul]

theorem branchKet_orth (J : Reserve E) (R : ℕ) (a : ℝ) (ρ : TorusQuantum.Width)
    (j : Fin 5) (p₁ p₂ h : ℝ) {μ ν : Word} (hn : μ ≠ ν) :
    ⟪branchKet J R a ρ j p₁ h μ,branchKet J R a ρ j p₂ h ν⟫_ℂ = 0 := by
  classical
  let L : Marks := {μ,ν}
  let B := select (waveBasis μ)
  let D := carrierOp J R L B
  have hm : μ ∈ L := by simp [L]
  have hk : ν ∈ L := by simp [L]
  have ha := waveBasis.orthonormal.norm_eq_one μ
  have he : IsSelfAdjoint D.val := carrierOp_self _ _ _ _ (select_projection ha).isSelfAdjoint
  have hx : D.val (branchKet J R a ρ j p₁ h μ) = branchKet J R a ρ j p₁ h μ := by
    rw [branchKet,pre_apply,← ContinuousLinearMap.mul_apply,
      (pulse_commutes D _ _ _ _ _).eq,ContinuousLinearMap.mul_apply]
    simp only [D,B,carrierOp_ket _ _ _ _ hm,select_fix ha,tag hm]
  have hy : D.val (branchKet J R a ρ j p₂ h ν) = 0 := by
    rw [branchKet,pre_apply,← ContinuousLinearMap.mul_apply,
      (pulse_commutes D _ _ _ _ _).eq,ContinuousLinearMap.mul_apply]
    simp only [D,B,carrierOp_ket _ _ _ _ hk,select_apply,
      orthonormal_iff_ite.mp waveBasis.orthonormal μ ν,if_neg hn,zero_smul,map_zero]
  rw [← hx,← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    he.star_eq,hy,inner_zero_right]

/-- Balanced coherent branches. Changing a sign never changes either branch density. -/
def cat (x y : ↥neutral) (z : ℂ) : ↥neutral := half • x + (half*z) • y

theorem cat_norm (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x,y⟫_ℂ = 0)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖cat x y z‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [cat,norm_add_sq (𝕜:=ℂ),inner_smul_left,inner_smul_right,ho,mul_zero,mul_zero,
    map_zero,norm_smul,norm_smul,norm_mul,hz,hx,hy,mul_one,mul_one,half_norm]
  norm_num

#print axioms branchKet_orth
#print axioms cat_norm
end Regraph
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
