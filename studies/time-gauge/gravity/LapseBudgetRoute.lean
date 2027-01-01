import LapseBudgetWeight

/-! # A strict bulk inequality after summing the three incoming directions -/
noncomputable section
namespace ADM.LapseShell.Budget
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {k : Mode} {i : Axis} {r u v p q x y A C b : ℝ}

theorem rank_pos (hk : k ≠ 0) : 0 < rank k := by
  by_contra! hh
  apply hk
  funext j
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f:=k)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hh)

theorem share_sum (hk : k ≠ 0) : ∑ i, share k i = 1 := by
  simp only [share,← Finset.sum_div,← Nat.cast_sum]
  exact div_self (Nat.cast_ne_zero.mpr (rank_pos hk).ne')

theorem route_sum (k : Mode) : ∑ i, route k i = ((rank k:ℝ)+3)/height k := by
  simp only [route,← Finset.sum_div,Finset.sum_add_distrib,← Nat.cast_sum,rank,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  norm_num [Axis]

def sink (k : Mode) (u : ℝ) := (8*(rank k:ℝ)+41)*weight (height k)*u
def source (k : Mode) (u : ℝ) := (8*height k+1)*weight (height k)*u

theorem absorb (k : Mode) (hu : 0 ≤ u) :
    (∑ i, route k i * source k u) + 14*weight (height k)*u ≤ sink k u := by
  rw [← Finset.sum_mul,route_sum,source,sink]
  have he : ((rank k:ℝ)+3)/height k * (8*height k+1) + 14 ≤ 8*(rank k:ℝ)+41 := by
    have hp := height_pos k
    field_simp
    unfold height
    linarith [Nat.cast_nonneg (α:=ℝ) (rank k)]
  have ha := mul_le_mul_of_nonneg_right he
    (mul_nonneg (weight_pos (height_pos k)).le hu)
  linarith only [ha]

theorem absorb_next (k : Mode) (i : Axis) (hu : 0 ≤ u) :
    share (next k i) i * sink (next k i) u ≤
      route k i * ((8*height k-1)*weight (height k)*u) := by
  rw [share_next,sink,rank_next,height_next,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (gain (height_one k)) hu)
    (route_interval k i).1
#print axioms rank_pos
#print axioms share_sum
#print axioms route_sum
#print axioms absorb
#print axioms absorb_next

end ADM.LapseShell.Budget
