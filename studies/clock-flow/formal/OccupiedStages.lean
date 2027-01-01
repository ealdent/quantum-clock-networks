import ClockFlow.Layers

/-! Cutting at an empty layer would produce a vector on the left alone
with an extremal Rayleigh quotient. The sole extremal mode reaches
both ends, so this is impossible. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : End ℝ E} {l r v : E} {d : ℕ} {t : ℝ}

theorem Far.occupied (h : Far d T l r) (dim : finrank ℝ E = d+1)
    (eig : T v = t • v) (hit : inner ℝ v l ≠ 0)
    (extreme : ∀ x, inner ℝ x (T x) = t * inner ℝ x x → inner ℝ x r = 0 → inner ℝ x l = 0)
    (i : Fin (d+1)) : inner ℝ (stage T l i) v ≠ 0 := by
  intro z
  let f := fun j : Fin (d+1) => inner ℝ (stage T l j) v • stage T l j
  have zi : f i = 0 := by simp [f,z]
  let L := univ.filter fun j => j ≤ i
  let R := univ.filter fun j => ¬ j ≤ i
  let x := ∑ j ∈ L, f j
  let y := ∑ j ∈ R, f j
  have split : x+y = v :=
    (sum_filter_add_sum_filter_not univ (fun j => j ≤ i) f).trans (h.expand dim v)
  have yl : inner ℝ y l = 0 := by
    unfold y
    rw [sum_inner]
    apply sum_eq_zero
    intro j hj
    have a : i < j := lt_of_not_ge (mem_filter.mp hj).2
    have b := stage_left T l (show (0:Fin (d+1)) < j by change 0 < j.val; omega)
    simp only [power,Fin.val_zero,pow_zero,End.one_apply] at b
    unfold f
    rw [real_inner_smul_left,b,mul_zero]
  have xr : inner ℝ x r = 0 := by
    unfold x
    rw [sum_inner]
    apply sum_eq_zero
    intro j hj
    rcases ((mem_filter.mp hj).2 : j ≤ i).eq_or_lt with e|p
    · rw [e,zi,inner_zero_left]
    have b := h.reverse_zero (show j < Fin.last d by change j.val < d; omega)
    simp only [dual,Fin.val_last,Nat.sub_self,pow_zero,End.one_apply] at b
    unfold f
    rw [real_inner_smul_left,b,mul_zero]
  have xy : inner ℝ y x = 0 := by
    unfold x y
    rw [sum_inner]
    apply sum_eq_zero
    intro j hj
    rw [inner_sum]
    apply sum_eq_zero
    intro k hk
    have e : k < j := lt_of_le_of_lt (mem_filter.mp hk).2 (lt_of_not_ge (mem_filter.mp hj).2)
    unfold f
    rw [real_inner_smul_left,real_inner_smul_right,h.onb.2 e.ne',mul_zero,mul_zero]
  have cross : inner ℝ y (T x) = 0 := by
    unfold x y
    rw [sum_inner,map_sum]
    apply sum_eq_zero
    intro j hj
    rw [inner_sum]
    apply sum_eq_zero
    intro k hk
    rcases ((mem_filter.mp hk).2 : k ≤ i).eq_or_lt with e|p
    · rw [e,zi,map_zero,inner_zero_right]
    have a : i < j := lt_of_not_ge (mem_filter.mp hj).2
    unfold f
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,
      distant T l (show k.val+1 < j.val by omega),mul_zero,mul_zero]
  have a : inner ℝ x (T x) = t * inner ℝ x x := by
    have b : inner ℝ v (T x) = t * inner ℝ v x := by
      rw [← h.symm,eig,real_inner_smul_left]
    rw [← split,inner_add_left,inner_add_left,cross,xy,add_zero,add_zero] at b
    exact b
  exact hit (by rw [← split,inner_add_left,yl,extreme x a xr,add_zero])

end ClockFlow.Distance
