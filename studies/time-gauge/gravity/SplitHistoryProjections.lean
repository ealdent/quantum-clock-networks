import SplitDeviceBase
import SplitHistoryPhase

/-! # Orthogonal projections of a finite clock for the entire gravity space -/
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

theorem disjoint (hs : A.toLinearMap.IsSymmetric)
    {i l : Fin D.m} (hil : i ≠ l) (hx : A x = (D.E i:ℂ) • x) (hy : A y = (D.E l:ℂ) • y) :
    ⟪x,y⟫_ℂ = 0 := by
  have h : ⟪A x,y⟫_ℂ = ⟪x,A y⟫_ℂ := hs x y
  rw [hx,hy,inner_smul_left,inner_smul_right,Complex.conj_ofReal] at h
  have he : ((D.E i:ℂ) - (D.E l:ℂ)) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast D.distinct.ne hil)
  exact (mul_eq_zero.mp (by rw [sub_mul,h,sub_self] :
    ((D.E i:ℂ) - (D.E l:ℂ)) * ⟪x,y⟫_ℂ = 0)).resolve_left he

theorem orthogonal (hs : A.toLinearMap.IsSymmetric)
    {i l : Fin D.m} (hil : i ≠ l) (x y : H) : ⟪D.P i x,D.P l y⟫_ℂ = 0 :=
  D.disjoint hs hil (D.eigen _ _) (D.eigen _ _)

theorem pair (hs : A.toLinearMap.IsSymmetric) (i : Fin D.m) (x y : H) :
    ⟪D.P i x,y⟫_ℂ = ⟪D.P i x,D.P i y⟫_ℂ := by
  calc
    _ = ⟪D.P i x,∑ l, D.P l y⟫_ℂ := by rw [D.total y]
    _ = _ := by
      rw [inner_sum,Finset.sum_eq_single i]
      · exact fun l _ h => D.orthogonal hs (Ne.symm h) x y
      · simp

theorem symmetric (hs : A.toLinearMap.IsSymmetric) (i : Fin D.m) (x y : H) :
    ⟪D.P i x,y⟫_ℂ = ⟪x,D.P i y⟫_ℂ := by
  rw [D.pair hs,←inner_conj_symm x (D.P i y),D.pair hs i y x,inner_conj_symm]

theorem select (hs : A.toLinearMap.IsSymmetric) (i l : Fin D.m)
    (hx : A x = (D.E l:ℂ) • x) :
    D.P i x = if i = l then x else 0 := by
  refine ext_inner_left ℂ fun w => ?_
  rw [← D.symmetric hs]
  split
  next he =>
    subst l
    have e : ⟪∑ k, D.P k w,x⟫_ℂ = ⟪D.P i w,x⟫_ℂ := by
      rw [sum_inner,Finset.sum_eq_single i]
      · exact fun k _ h => D.disjoint hs h (D.eigen _ _) hx
      · simp
    rwa [D.total,eq_comm] at e
  next he => rw [inner_zero_right]; exact D.disjoint hs he (D.eigen _ _) hx

theorem diagonal (hu : Dynamics A U) (t : ℝ) (x : H) :
    ∑ i, phase (D.E i) t • D.P i x = U t x := by
  conv_rhs => rw [←D.total x,map_sum]
  exact sum_congr rfl fun i _ => (hu.eigen_phase (D.eigen i x) t).symm

end Device

#print axioms Device.disjoint
#print axioms Device.orthogonal
#print axioms Device.pair
#print axioms Device.symmetric
#print axioms Device.select
#print axioms Device.diagonal

end ADM.Split.Clock
