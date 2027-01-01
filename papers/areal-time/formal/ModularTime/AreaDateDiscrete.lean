import ModularTime.AreaDateDifference

/-! A finite difference inequality with arbitrary positive edge ratios. The
two outside values are zero. Outcomes may count a whole interval as correct. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

variable {E : Type*} [NormedAddCommGroup E] {v : ℕ → E} {n : ℕ} {r : ℝ}

theorem ratio_step (hr : 0 < r) (x y : E) :
    (1-1/r)*‖x‖^2 + (1-r)*‖y‖^2 ≤ ‖x-y‖^2 := by
  have ht := sq_le_sq.mpr ((abs_norm_sub_norm_le x y).trans (le_abs_self _))
  refine le_trans ?_ ht
  field_simp
  linarith only [sq_nonneg (‖x‖-r*‖y‖)]

theorem ratio_sum {R : ℕ → ℝ} (hr : ∀ i, 0 < R i) (h0 : v 0=0) (hn : v (n+1)=0) :
    (∑ i ∈ range n, (2-1/R i-R (i+1))*‖v (i+1)‖^2) ≤ difference n v := by
  let f := fun i : ℕ => (1-1/R i)*‖v (i+1)‖^2
  let g := fun i : ℕ => (1-R i)*‖v i‖^2
  have h : (∑ i ∈ range (n+1), (f i+g i)) ≤ difference n v :=
    sum_le_sum (fun i _ => ratio_step (hr i) _ _)
  have hf : f n=0 := by simp [f,hn]
  have hg : g 0=0 := by simp [g,h0]
  rw [sum_add_distrib,sum_range_succ f,sum_range_succ' g,hf,hg,add_zero,add_zero,
    ← sum_add_distrib] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro i _
  unfold f g
  ring

def accepted (v : ℕ → E) (k N i : ℕ) :=
  if k ≤ i ∧ i < k+N then ‖v (i+1)‖^2 else 0

def hit (n k N : ℕ) (v : ℕ → E) := ∑ i ∈ range n, accepted v k N i

theorem hit_bounds (n k N : ℕ) (v : ℕ → E) : 0 ≤ hit n k N v ∧ hit n k N v ≤ mass n v := by
  constructor
  · apply sum_nonneg
    intro i _
    unfold accepted
    split <;> positivity
  · apply sum_le_sum
    intro i _
    unfold accepted
    split <;> simp

theorem finite_clip {R : ℕ → ℝ} {c a : ℝ} {k N : ℕ}
    (hr : ∀ i, 0 < R i) (h0 : v 0=0) (hn : v (n+1)=0)
    (hv : ∀ i, 2-1/R i-R (i+1) = if k ≤ i ∧ i < k+N then c else -a) :
    (a+c)*hit n k N v ≤ a*mass n v + difference n v := by
  rw [← sub_le_iff_le_add',hit,mass,mul_sum,mul_sum,← sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (ratio_sum hr h0 hn)
  apply sum_congr rfl
  intro i _
  rw [hv,accepted]
  split <;> ring

end ModularTime.Gowdy.HistoryReader.Date
