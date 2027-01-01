import SplitHistoryLabel

/-! # Erasing the label gives the same energy dephasing for every measurement -/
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

variable {F : TimeFrame D.E} (W : ThinFrame F)

theorem dephase (hu : Dynamics A U) (M : H →ₗ[ℂ] H) (x y : H) :
    ∑ a, (W.p a:ℂ) * ⟪U (F.time a) x,M (U (F.time a) y)⟫_ℂ =
      ∑ i, ⟪D.P i x,M (D.P i y)⟫_ℂ := by
  simp_rw [←D.diagonal hu,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,
    inner_smul_right,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [←mul_assoc,←Finset.sum_mul,W.tight]
  simp [ite_mul]

/-- On suppressing a, all these tight time measurements induce
the same matrix elements for a single fixed gravity test. -/
theorem discard (hs : A.toLinearMap.IsSymmetric) (hu : Dynamics A U)
    (M : H →ₗ[ℂ] H) (x y : H) :
    ∑ a, ⟪D.encode x,D.observe (W.tick a) M (D.encode y)⟫_ℂ =
      ∑ i, ⟪D.P i x,M (D.P i y)⟫_ℂ := by
  simp_rw [D.tick_pair M hs hu]
  exact D.dephase W hu M x y

end Device

#print axioms Device.dephase
#print axioms Device.discard

end ADM.Split.Clock
