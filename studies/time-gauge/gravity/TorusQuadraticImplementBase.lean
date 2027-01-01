import TorusQuadraticMomentLimit
import TorusQuadraticSplitAlgebra
import TorusGravitonCentralFull

/-! # One-slot matrix elements for the full creation and annihilation operators -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Implement
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open Real (exp)
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
open AntiWick (basis basis_left)
open Fluct (Rest seat E)
variable {i : AllMode} {A : Finset Site} {B : Space →L[ℂ] Space}
  {U V : Space ≃ₗᵢ[ℂ] Space}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

/-- The canonical occupation ket. -/
abbrev ket (μ : AllOcc) : Space := basis AllMode μ

theorem ket_cap (μ : AllOcc) : ParticleCap (ket μ) μ.card := by
  intro ν hν
  by_contra h
  have hn : ν ≠ μ := by rintro rfl; exact h le_rfl
  exact hν (by rw [← basis_left,ket,orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg hn])

theorem ket_bound (μ : AllOcc) (N : ℕ) : ‖W N (ket μ)‖ ≤ (μ.card:ℝ)+1 := by
  refine (W_cap N (ket_cap μ)).trans_eq ?_
  rw [ket,(basis AllMode).orthonormal.1,mul_one]

theorem create_ket (i : AllMode) (μ : AllOcc) :
    fullCreate i (ket μ) = (Real.sqrt ((μ.count i:ℝ)+1):ℂ) • ket (i ::ₘ μ) := by
  have h := creation_strong i (yN:=fun _ => ket μ) tendsto_const_nhds (ket_bound μ)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop μ.card] with N hN
  rw [ket,creation_basis,Nat.add_zero,if_pos hN]

theorem lower_cons (i : AllMode) (μ : AllOcc) :
    fullAnnihilate i (ket (i ::ₘ μ)) = (Real.sqrt ((μ.count i:ℝ)+1):ℂ) • ket μ := by
  classical
  refine lp.ext (funext fun ν => ?_)
  rw [fullAnnihilate_apply i (ket_bound _),lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    ← basis_left (i ::ₘ ν),← basis_left ν]
  simp only [ket,orthonormal_iff_ite.mp (basis AllMode).orthonormal,
    Multiset.cons_inj_right]
  by_cases h : ν = μ
  · subst ν; simp
  simp [h]

theorem lower_zero (h : i ∉ μ) : fullAnnihilate i (ket μ) = 0 := by
  classical
  refine lp.ext (funext fun ν => ?_)
  have hn : i ::ₘ ν ≠ μ := by rintro rfl; exact h (Multiset.mem_cons_self _ _)
  rw [fullAnnihilate_apply i (ket_bound _),← basis_left (i ::ₘ ν),ket,
    orthonormal_iff_ite.mp (basis AllMode).orthonormal,if_neg hn,mul_zero]
  rfl

theorem adjoint_on (i : AllMode) {C D : ℝ}
    (hx : ∀ N, ‖W N x‖ ≤ C) (hy : ∀ N, ‖W N y‖ ≤ D) :
    ⟪fullCreate i x,y⟫_ℂ = ⟪x,fullAnnihilate i y⟫_ℂ := by
  have hx' := creation_strong i (yN:=fun _ => x) tendsto_const_nhds hx
  have hy' := annihilation_strong i (yN:=fun _ => y) tendsto_const_nhds hy
  refine tendsto_nhds_unique (hx'.inner tendsto_const_nhds)
    ((tendsto_const_nhds.inner hy').congr' ?_)
  filter_upwards with N
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

theorem adjoint_on' (i : AllMode) {C D : ℝ}
    (hx : ∀ N, ‖W N x‖ ≤ C) (hy : ∀ N, ‖W N y‖ ≤ D) :
    ⟪fullAnnihilate i x,y⟫_ℂ = ⟪x,fullCreate i y⟫_ℂ := by
  rw [← inner_conj_symm,← adjoint_on i hy hx,inner_conj_symm]

/-- The equations hold just on occupation kets. They make sense even
when the image of a ket is outside the domain of a ladder. -/
structure Weak (B : Space →L[ℂ] Space) (i : AllMode) : Prop where
  up (μ ν : AllOcc) :
    ⟪fullCreate i (ket μ),B (ket ν)⟫_ℂ = ⟪ket μ,B (fullAnnihilate i (ket ν))⟫_ℂ
  down (μ ν : AllOcc) :
    ⟪fullAnnihilate i (ket μ),B (ket ν)⟫_ℂ = ⟪ket μ,B (fullCreate i (ket ν))⟫_ℂ

#print axioms create_ket
#print axioms lower_cons
#print axioms lower_zero
#print axioms adjoint_on
end ADM.Quantum.Osgood.Quadratic.Implement
