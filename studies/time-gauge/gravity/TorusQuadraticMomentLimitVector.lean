import TorusQuadraticMomentLimitStrong

/-! # Occupation coefficients and norm-convergent vector expansions -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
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
variable {a s c r t : ℝ} {A : Finset Site}
  {x y : Space} {n N d : ℕ} {μ : AllOcc}

open AntiWick.Infinite.Occupation (raised raised_sq)
variable {C D : ℝ} {xN yN : ℕ → Space}

open AntiWick (basis basis_left)

private theorem coeff_tendsto (hy : Tendsto yN atTop (𝓝 y)) (μ : AllOcc) :
    Tendsto (fun N => yN N μ) atTop (𝓝 (y μ)) := by
  have h : Tendsto (fun N => ⟪basis AllMode μ,yN N⟫_ℂ) atTop
      (𝓝 ⟪basis AllMode μ,y⟫_ℂ) := tendsto_const_nhds.inner hy
  simpa only [basis_left] using h

theorem fullAnnihilate_apply (i : AllMode) (hb : ∀ N : ℕ, ‖W N y‖ ≤ C) (μ : AllOcc) :
    fullAnnihilate i y μ = (Real.sqrt ((μ.count i:ℝ)+1):ℂ) * y (i ::ₘ μ) := by
  have h := coeff_tendsto (annihilation_strong i (yN:=fun _ => y) tendsto_const_nhds hb) μ
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop μ.card] with N hN
  rw [annihilation,creation_adjoint,Nat.add_zero,if_pos hN]

theorem fullCreate_cons (i : AllMode) (hb : ∀ N : ℕ, ‖W N y‖ ≤ C) (μ : AllOcc) :
    fullCreate i y (i ::ₘ μ) = (Real.sqrt ((μ.count i:ℝ)+1):ℂ) * y μ := by
  have h := coeff_tendsto (creation_strong i (yN:=fun _ => y) tendsto_const_nhds hb) (i ::ₘ μ)
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop μ.card] with N hN
  rw [creation_cons,Nat.add_zero,if_pos hN,raised]

theorem fullCreate_absent (i : AllMode) (hb : ∀ N : ℕ, ‖W N y‖ ≤ C) (hμ : i ∉ μ) :
    fullCreate i y μ = 0 := by
  have h := coeff_tendsto (creation_strong i (yN:=fun _ => y) tendsto_const_nhds hb) μ
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun N => (creation_absent i N 0 y hμ).symm

theorem fullAnnihilate_sum (i : AllMode) (hb : ∀ N : ℕ, ‖W N y‖ ≤ C) :
    HasSum (fun μ : AllOcc =>
      ((Real.sqrt ((μ.count i:ℝ)+1):ℂ) * y (i ::ₘ μ)) • basis AllMode μ)
        (fullAnnihilate i y) := by
  refine ((basis AllMode).hasSum_repr (fullAnnihilate i y)).congr_fun fun μ => ?_
  rw [HilbertBasis.repr_apply_apply,basis_left,fullAnnihilate_apply i hb]

theorem fullCreate_sum (i : AllMode) (hb : ∀ N : ℕ, ‖W N y‖ ≤ C) :
    HasSum (fun μ : AllOcc =>
      ((Real.sqrt ((μ.count i:ℝ)+1):ℂ) * y μ) • basis AllMode (i ::ₘ μ))
        (fullCreate i y) := by
  have hi : Function.Injective (fun μ : AllOcc => i ::ₘ μ) :=
    fun _ _ h => (Multiset.cons_inj_right _).mp h
  have hs := (basis AllMode).hasSum_repr (fullCreate i y)
  have hz (μ : AllOcc) (hμ : μ ∉ range (fun ν : AllOcc => i ::ₘ ν)) :
      (basis AllMode).repr (fullCreate i y) μ • basis AllMode μ = 0 := by
    have hn : i ∉ μ := fun h => hμ ⟨_,Multiset.cons_erase h⟩
    rw [HilbertBasis.repr_apply_apply,basis_left,fullCreate_absent i hb hn,zero_smul]
  refine ((hi.hasSum_iff hz).mpr hs).congr_fun fun μ => ?_
  rw [Function.comp_apply,HilbertBasis.repr_apply_apply,basis_left,fullCreate_cons i hb]

#print axioms fullAnnihilate_sum
#print axioms fullCreate_sum
end ADM.Quantum.Osgood.Quadratic
