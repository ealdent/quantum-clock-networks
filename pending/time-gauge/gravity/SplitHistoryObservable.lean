import SplitHistoryKernel
import SplitHistoryRead

/-! # Invariant quantum effects and the conditional Born rule -/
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


/-- A readout as a linear map on joint states. -/
def readMap {m : ℕ} (c : ℓ²(Fin m,ℂ)) : ℓ²(Fin m,H) →ₗ[ℂ] H where
  toFun χ := read χ c
  map_add' χ ψ := by simp only [read,lp.coeFn_add,Pi.add_apply,smul_add,sum_add_distrib]
  map_smul' z χ := by
    simp only [read,lp.coeFn_smul,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

def prepare {m : ℕ} (c : ℓ²(Fin m,ℂ)) : H →ₗ[ℂ] ℓ²(Fin m,H) where
  toFun x := stateOfFamily (fun i => conj (c i) • x) (hasSum_fintype _).summable
  map_add' x y := lp.ext (funext fun i => smul_add (conj (c i)) x y)
  map_smul' z x := lp.ext (funext fun i => smul_comm (conj (c i)) z x)

theorem prepare_inner {m : ℕ} (χ : ℓ²(Fin m,H)) (c : ℓ²(Fin m,ℂ)) (y : H) :
    ⟪χ,prepare c y⟫_ℂ = ⟪read χ c,y⟫_ℂ := by
  simp only [prepare,LinearMap.coe_mk,AddHom.coe_mk,read,sum_inner,lp.inner_eq_tsum,
    tsum_fintype,stateOfFamily_apply,inner_smul_left,inner_smul_right]

namespace Device
variable (D : Device A) (c : ℓ²(Fin D.m,ℂ)) (M : H →ₗ[ℂ] H)

/-- Project a clock effect tensored with a gravitational test on both sides. -/
def observe : ℓ²(Fin D.m,H) →ₗ[ℂ] ℓ²(Fin D.m,H) :=
  D.proj.comp ((prepare c).comp (M.comp ((readMap c).comp D.proj)))

theorem invariant (hs : A.toLinearMap.IsSymmetric) (χ : ℓ²(Fin D.m,H)) :
    D.totalConstraint (D.observe c M χ) = 0 ∧ D.observe c M (D.totalConstraint χ) = 0 := by
  constructor
  · rw [← LinearMap.mem_ker,D.kernel]
    exact D.solves _
  · simp only [observe,proj,LinearMap.comp_apply,D.commute₀ hs,map_zero]

theorem physical_pair (hs : A.toLinearMap.IsSymmetric) (x y : H) :
    ⟪D.encode x,D.observe c M (D.encode y)⟫_ℂ =
      ⟪read (D.encode x) c,M (read (D.encode y) c)⟫_ℂ := by
  rw [observe,LinearMap.comp_apply,←D.proj_self hs,D.proj_fix hs (D.solves x),
    LinearMap.comp_apply,prepare_inner,LinearMap.comp_apply,LinearMap.comp_apply,
    D.proj_fix hs (D.solves y)]
  rfl

theorem tick_pair (hs : A.toLinearMap.IsSymmetric) (hu : Dynamics A U)
    {F : TimeFrame D.E} (W : ThinFrame F) (a : Fin F.n) (x y : H) :
    ⟪D.encode x,D.observe (W.tick a) M (D.encode y)⟫_ℂ =
      (W.p a:ℂ) * ⟪U (F.time a) x,M (U (F.time a) y)⟫_ℂ := by
  rw [D.physical_pair _ _ hs,D.conditional hu,D.conditional hu,map_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,←mul_assoc,←pow_two,←Complex.ofReal_pow,
    Real.sq_sqrt (W.nonneg _)]

end Device

#print axioms prepare_inner
#print axioms Device.invariant
#print axioms Device.physical_pair
#print axioms Device.tick_pair

end ADM.Split.Clock
