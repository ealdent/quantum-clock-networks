import SplitHistoryProjections
import SplitClockJoint

/-! # The full joint solution space is isometric to the initial gravity space -/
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

/-- In the physical clock basis the energy of label i is −Eᵢ. -/
def physical : Submodule ℂ ℓ²(Fin D.m,H) where
  carrier := {χ | ∀ i, A (χ i) = (D.E i:ℂ) • χ i}
  zero_mem' i := by simp
  add_mem' := by
    intro χ ψ hχ hψ i
    change ∀ i, A (χ i) = _ at hχ
    change ∀ i, A (ψ i) = _ at hψ
    simp only [lp.coeFn_add,Pi.add_apply,map_add,hχ,hψ,smul_add]
  smul_mem' := by
    intro c χ hχ i
    change ∀ i, A (χ i) = _ at hχ
    simp only [lp.coeFn_smul,Pi.smul_apply,map_smul,hχ]
    exact smul_comm _ _ _

def encode : H →ₗ[ℂ] ℓ²(Fin D.m,H) where
  toFun x := stateOfFamily (fun i => D.P i x) (hasSum_fintype _).summable
  map_add' x y := lp.ext (funext fun i => map_add (D.P i) x y)
  map_smul' c x := lp.ext (funext fun i => map_smul (D.P i) c x)

@[simp] theorem encode_apply (x : H) (i : Fin D.m) : D.encode x i = D.P i x := rfl

theorem solves (x : H) : D.encode x ∈ D.physical := fun i => D.eigen i x

theorem recover (hs : A.toLinearMap.IsSymmetric)
    {χ : ℓ²(Fin D.m,H)} (hχ : χ ∈ D.physical) :
    D.encode (∑ i, χ i) = χ := by
  refine lp.ext (funext fun i => ?_)
  rw [encode_apply,map_sum]
  simp only [fun l => D.select hs i l (hχ l),sum_ite_eq,mem_univ,if_true]

theorem iso_inner (hs : A.toLinearMap.IsSymmetric) (x y : H) :
    ⟪D.encode x,D.encode y⟫_ℂ = ⟪x,y⟫_ℂ := by
  simp only [lp.inner_eq_tsum,tsum_fintype,encode_apply,←D.pair hs,←sum_inner,D.total]

theorem iso_norm (hs : A.toLinearMap.IsSymmetric) (x : H) :
    ‖D.encode x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ),D.iso_inner hs,inner_self_eq_norm_sq]

/-- The inverse sums the energy components. It is isometric on the
constraint space with its inherited inner product. -/
def equivalence (hs : A.toLinearMap.IsSymmetric) : H ≃ₗᵢ[ℂ] D.physical where
  toFun x := ⟨D.encode x,D.solves x⟩
  invFun χ := ∑ i, (χ : ℓ²(Fin D.m,H)) i
  map_add' _ _ := Subtype.ext (map_add D.encode _ _)
  map_smul' _ _ := Subtype.ext (map_smul D.encode _ _)
  left_inv x := D.total x
  right_inv χ := Subtype.ext (D.recover hs χ.property)
  norm_map' x := D.iso_norm hs x

end Device

#print axioms Device.physical
#print axioms Device.encode
#print axioms Device.solves
#print axioms Device.recover
#print axioms Device.iso_inner
#print axioms Device.iso_norm
#print axioms Device.equivalence

end ADM.Split.Clock
