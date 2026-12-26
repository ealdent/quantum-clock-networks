import ClockFlow.SnapshotSwitch

/-! At minimum agreement no two pairs can remain matched within
one block and outside that block in the same conserved sector. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}

theorem point_mean [DecidableEq I] (f : I → I → ℝ) (i j : I) (r : ℝ) :
    mean (point i j r) f=r*f i j := by
  rw [mean,sum_eq_single i]
  · simp [point,ite_mul]
  · intro a _ n
    simp [point,n.symm]
  simp

theorem exchange_mean [DecidableEq I] (w f : I → I → ℝ) (i j k l : I) (r : ℝ) :
    mean (exchange w i j k l r) f=mean w f+r*(f i l+f k j-f i j-f k l) := by
  unfold mean
  simp only [exchange,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
  have t := point_mean f
  unfold mean at t
  simp only [t]
  ring

theorem optimal_order {f : I → I → ℝ} (a : Law d p w)
    (m : ∀ v, Law d p v → mean w f ≤ mean v f)
    (x : 0<w i j) (y : 0<w k l) (q : d i=d k) :
    f i j+f k l ≤ f i l+f k j := by
  classical
  by_cases e : i=k
  · subst k; exact le_of_eq (add_comm _ _)
  have r := lt_min x y
  have t := m _ (a.exchange_ok e (a.same x.ne') (a.same y.ne') q r.le (min_le_left _ _) (min_le_right _ _))
  rw [exchange_mean] at t
  by_contra! b
  have n := mul_neg_of_pos_of_neg r (show f i l+f k j-f i j-f k l < 0 by linarith)
  linarith

theorem one_side [DecidableEq B] (a : Law d p w)
    (m : ∀ v, Law d p v → mean w (equalMark b) ≤ mean v (equalMark b))
    (x : 0<w i j) (y : 0<w k l) (q : d i=d k) (s : b i=b j) :
    b i=b l ∨ b k=b j := by
  have t := optimal_order a m x y q
  by_contra! h
  have l₁ : equalMark b i l=0 := if_neg h.1
  have l₂ : equalMark b k j=0 := if_neg h.2
  rw [l₁,l₂,show equalMark b i j=1 from if_pos s] at t
  unfold equalMark at t
  split at t <;> norm_num at t

end ClockFlow.Snapshot
