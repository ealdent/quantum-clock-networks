import ModularTime.BudgetExtension

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Noise

def pivot (z w : ℂ) := (w-z)/(1-conj z*w)
def gap (z : ℂ) := 1 - ‖z‖^2

variable {z v w : ℂ}

theorem separated (a : z ∈ disc) (b : ‖w‖ < 1) : 1-conj z*w ≠ 0 := by
  have t : ‖conj z*w‖ < 1 := by
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (member.mp a)).trans_lt b
  exact sub_ne_zero.mpr (fun m => by rw [← m,norm_one] at t;exact lt_irrefl _ t)

theorem edge (a : z ∈ rim) (b : ‖w‖ < 1) : pivot z w = -z := by
  have t : z*conj z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,show ‖z‖ = 1 from a]
    simp
  rw [pivot,div_eq_iff (separated (rim_sub a) b)]
  linear_combination -w*t

theorem smooth (a : ‖w‖ < 1) : ContinuousOn (fun z => pivot z w) disc := by
  exact (continuousOn_const.sub continuousOn_id).div
    (continuousOn_const.sub (by fun_prop)) (fun _ v => separated v a)

theorem gap_pos (a : ‖z‖ < 1) : 0 < gap z := by
  unfold gap
  nlinarith [norm_nonneg z]

theorem gap_zero (a : z ∈ rim) : gap z = 0 := by
  simp [gap,show ‖z‖ = 1 from a]

theorem factorization (a : ‖z‖ < 1) (b : ‖v‖ < 1) (c : ‖w‖ < 1) :
    conj (pivot z v)*pivot z w*(1/(1-conj v*w))+
      (gap z:ℂ)*(1/(1-conj v*z))*(1/(1-conj z*w)) = 1/(1-conj v*w) := by
  have x := separated (member.mpr b.le) a
  have y := separated (member.mpr a.le) c
  have t := separated (member.mpr b.le) c
  have e : (gap z:ℂ) = 1 - conj z*z := by
    simp [gap,Complex.conj_mul']
  rw [pivot,pivot,map_div₀,map_sub,map_sub,map_one,map_mul,starRingEnd_self_apply,
    mul_comm z (conj v),e]
  field_simp
  ring

end ModularTime.Comparison.Noise
end
