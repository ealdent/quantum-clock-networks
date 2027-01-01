import TorusCanonicalShearGateSend

/-! # The signed radiative energy at an arbitrary occupation cutoff -/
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


open AntiWick (basis basis_left)

def frequency (μ : Multiset WaveMode) : ℝ :=
  (μ.map fun i => LatticeTT.freq i.1.1.val).sum

def number (L : Marks) : WaveOp :=
  ∑ μ ∈ L, (frequency μ : ℂ) •
    (innerSL ℂ (waveBasis μ)).smulRight (waveBasis μ)

theorem number_apply (L : Marks) (x : Fock.Space) :
    number L x =
      ∑ μ ∈ L, (frequency μ : ℂ) • ⟪waveBasis μ,x⟫_ℂ • waveBasis μ := by
  rw [number,ContinuousLinearMap.sum_apply]
  rfl

theorem number_sa (L : Marks) : IsSelfAdjoint (number L) := by
  change star (number L) = number L
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right,number_apply,number_apply,
    sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,
    inner_conj_symm,Complex.conj_ofReal]
  ring

theorem number_basis {L : Marks} {μ : Multiset WaveMode} (hm : μ ∈ L) :
    number L (waveBasis μ) = (frequency μ:ℂ) • waveBasis μ := by
  classical
  rw [number_apply,Finset.sum_eq_single_of_mem μ hm]
  · rw [orthonormal_iff_ite.mp waveBasis.orthonormal,if_pos rfl,one_smul]
  · intro ν _ h
    rw [orthonormal_iff_ite.mp waveBasis.orthonormal,if_neg h,zero_smul,smul_zero]

theorem flow_wave (μ : Multiset WaveMode) (t : ℝ) :
    Fock.flow t (waveBasis μ) = phase (frequency μ * -t) • waveBasis μ := by
  rw [waveBasis_apply]
  apply Fock.tower.symm.injective
  rw [map_smul,LinearIsometryEquiv.symm_apply_apply]
  apply lp.ext
  funext ν
  rw [Fock.tower_evolution,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    ← basis_left,orthonormal_iff_ite.mp (basis WaveMode).orthonormal]
  split
  · rename_i h
    subst ν
    rw [mul_neg]
    rfl
  · rw [mul_zero,mul_zero]

#print axioms number_sa
#print axioms number_basis
#print axioms flow_wave
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
