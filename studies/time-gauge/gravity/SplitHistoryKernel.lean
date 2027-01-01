import SplitHistoryState

/-! # The orthogonal projection onto the kernel of the joint generator -/
noncomputable section
namespace ADM.Split.Clock
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped InnerProductSpace ComplexConjugate
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {U : ℝ → Slice.Pair.Op H}

namespace Device
variable (D : Device A) {x y : H}

/-- The full finite joint constraint in energy coordinates. -/
def totalConstraint : ℓ²(Fin D.m,H) →ₗ[ℂ] ℓ²(Fin D.m,H) where
  toFun χ := stateOfFamily (fun i => A (χ i) - (D.E i:ℂ) • χ i) (hasSum_fintype _).summable
  map_add' χ ψ := by
    refine lp.ext (funext fun i => ?_)
    simp only [stateOfFamily_apply,lp.coeFn_add,Pi.add_apply,map_add,smul_add]
    abel
  map_smul' c χ := by
    refine lp.ext (funext fun i => ?_)
    simp only [stateOfFamily_apply,lp.coeFn_smul,Pi.smul_apply,map_smul,smul_sub,
      RingHom.id_apply]
    rw [smul_comm c (D.E i:ℂ)]

theorem kernel : LinearMap.ker D.totalConstraint = D.physical := by
  ext χ
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    exact sub_eq_zero.mp (show A (χ i) - (D.E i:ℂ) • χ i = 0 from
      congrArg (fun z : ℓ²(Fin D.m,H) => z i) h)
  intro h
  exact lp.ext (funext fun i => sub_eq_zero.mpr (h i))

def decode : ℓ²(Fin D.m,H) →ₗ[ℂ] H where
  toFun χ := ∑ i, D.P i (χ i)
  map_add' χ ψ := by simp only [lp.coeFn_add,Pi.add_apply,map_add,sum_add_distrib]
  map_smul' c χ := by
    simp only [lp.coeFn_smul,Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

def proj := D.encode.comp D.decode

variable (hs : A.toLinearMap.IsSymmetric)
include hs

theorem adjoint (χ : ℓ²(Fin D.m,H)) (x : H) :
    ⟪D.encode x,χ⟫_ℂ = ⟪x,D.decode χ⟫_ℂ := by
  simp only [lp.inner_eq_tsum,tsum_fintype,D.encode_apply,D.symmetric hs]
  exact (inner_sum _ _ _).symm

theorem inverse (x : H) : D.decode (D.encode x) = x := by
  refine ext_inner_left ℂ fun w => ?_
  rw [←D.adjoint hs,D.iso_inner hs]

theorem proj_self (χ ψ : ℓ²(Fin D.m,H)) :
    ⟪D.proj χ,ψ⟫_ℂ = ⟪χ,D.proj ψ⟫_ℂ := by
  rw [proj,LinearMap.comp_apply,LinearMap.comp_apply,D.adjoint hs,
    ←inner_conj_symm χ (D.encode _),D.adjoint hs,inner_conj_symm]

theorem proj_fix {χ : ℓ²(Fin D.m,H)} (h : χ ∈ D.physical) : D.proj χ = χ := by
  rw [←D.recover hs h,proj,LinearMap.comp_apply,D.inverse hs]

theorem commute₀ (χ : ℓ²(Fin D.m,H)) : D.decode (D.totalConstraint χ) = 0 := by
  refine ext_inner_left ℂ fun x => ?_
  rw [←D.adjoint hs,inner_zero_right,lp.inner_eq_tsum,tsum_fintype]
  refine sum_eq_zero fun i _ => ?_
  change ⟪D.P i x,A (χ i) - (D.E i:ℂ) • χ i⟫_ℂ = 0
  have he : ⟪A (D.P i x),χ i⟫_ℂ = ⟪D.P i x,A (χ i)⟫_ℂ := hs _ _
  rw [inner_sub_right,←he,D.eigen,inner_smul_left,inner_smul_right,Complex.conj_ofReal,sub_self]
end Device

#print axioms Device.kernel
#print axioms Device.adjoint
#print axioms Device.inverse
#print axioms Device.proj_self
#print axioms Device.proj_fix
#print axioms Device.commute₀

end ADM.Split.Clock
