import ModularTime.AreaMarkColumn

/-! Pairwise necessary condition for small error, with all refinement
labels, purifications and side information kept in the output space. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Real Finset
open scoped InnerProductSpace
set_option maxHeartbeats 1100000

variable {E I D : Type*} [Fintype D] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def error (vote : D → I) (w : D → I → E) (i : I) : ℝ :=
  ∑ d, if vote d = i then 0 else ‖w d i‖^2

def missVec (vote : D → I) (w : D → I → E) (i : I) (d : D) : ℝ :=
  if vote d = i then 0 else ‖w d i‖

omit [InnerProductSpace ℂ E] in
theorem error_nonneg (vote : D → I) (w : D → I → E) (i : I) :
    0 ≤ error vote w i := by
  apply sum_nonneg
  intro d _
  split_ifs <;> positivity

omit [InnerProductSpace ℂ E] in
theorem error_root {vote : D → I} {w : D → I → E} {i j : I}
    (hu : ∑ d, ‖w d j‖^2 = 1) :
    (∑ d, missVec vote w i d * ‖w d j‖) ≤ √(error vote w i) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (missVec vote w i) (fun d => ‖w d j‖)
  have he : (∑ d, missVec vote w i d ^ 2) = error vote w i := by
    apply sum_congr rfl
    intro d _
    unfold missVec
    split_ifs <;> simp
  rw [he,hu,mul_one] at h
  exact (le_abs_self _).trans ((sqrt_sq_eq_abs _).symm.le.trans (sqrt_le_sqrt h))

theorem pair_error (vote : D → I) (w : D → I → E)
    (hn : ∀ i, ∑ d, ‖w d i‖^2 = 1) {i j : I} (hij : i ≠ j) :
    (∑ d, ‖⟪w d i,w d j⟫_ℂ‖) ≤ √(error vote w i)+√(error vote w j) := by
  apply le_trans _ (add_le_add (error_root (hn j)) (error_root (hn i)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro d _
  apply (norm_inner_le_norm _ _).trans
  unfold missVec
  split_ifs with hi hj
  · exact False.elim (hij (hi.symm.trans hj))
  · rw [zero_mul,zero_add,mul_comm]
  · rw [zero_mul,add_zero]
  exact le_add_of_nonneg_right (by positivity)

theorem overlap_error (vote : D → I) (w : D → I → E)
    (hn : ∀ i, ∑ d, ‖w d i‖^2 = 1) {i j : I} (hij : i ≠ j) :
    ‖∑ d, ⟪w d i,w d j⟫_ℂ‖ ≤ √(error vote w i)+√(error vote w j) :=
  (norm_sum_le _ _).trans (pair_error vote w hn hij)

end ModularTime.Gowdy.HistoryReader.Marks
