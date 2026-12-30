import ModularTime.Slices

namespace ModularTime.Slices
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
variable {x y a d : ℝ} {N : ℕ} {F G : ℕ → ℂ}

def tri (F : ℕ → ℂ) (i j : ℕ) := F i * F j * conj (F (i+j))

structure Fits (N : ℕ) (F G : ℕ → ℂ) (a d : ℝ) : Prop where
  str : 0 < a
  err : 0 ≤ d
  start : F 0 = 1
  initial : G 0 = 1
  top : ∀ i, ‖F i‖ ≤ 1
  upper : ∀ i, ‖G i‖ ≤ 1
  ample : ∀ i j, sampled N i j → a ≤ ‖tri F i j‖
  ample' : ∀ i j, sampled N i j → a ≤ ‖tri G i j‖
  tests : ∀ i j, sampled N i j → ‖tri F i j - tri G i j‖ ≤ a*d

theorem tri_size (F : ℕ → ℂ) (i j : ℕ) :
    ‖tri F i j‖ = ‖F i‖*‖F j‖*‖F (i+j)‖ := by simp [tri]

theorem ample_input (hi : ∀ i, ‖F i‖ ≤ 1)
    (ht : ∀ i j, sampled N i j → a ≤ ‖tri F i j‖) (i : ℕ) (h : i ≤ N) :
    a ≤ ‖F i‖ := by
  have e := ht i (N-i) (.inr (by omega))
  rw [tri_size] at e
  exact (e.trans (mul_le_of_le_one_right (by positivity) (hi _))).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hi _))

theorem toward_log (ax : 0 < x) (ay : 0 < y) (e : x-y ≤ y*d) :
    log x-log y ≤ d := by
  rw [← log_div ax.ne' ay.ne']
  exact (log_le_sub_one_of_pos (div_pos ax ay)).trans (by
    rw [sub_le_iff_le_add,div_le_iff₀ ay]; linarith)

theorem log_gap (ha : 0 < a) (hd : 0 ≤ d) (ax : a ≤ x) (ay : a ≤ y)
    (e : |x-y| ≤ a*d) : |log x-log y| ≤ d :=
  abs_le.mpr ⟨by
    have m := toward_log (ha.trans_le ay) (ha.trans_le ax)
      (show y-x ≤ x*d by linarith [neg_le_abs (x-y),mul_le_mul_of_nonneg_right ax hd])
    linarith,
    toward_log (ha.trans_le ax) (ha.trans_le ay)
      ((le_abs_self _).trans (e.trans (mul_le_mul_of_nonneg_right ay hd)))⟩

theorem from_log (hx : 0 < x) (hy : 0 < y) (ux : x ≤ 1) (hd : 0 ≤ d)
    (e : log x-log y ≤ d) : x-y ≤ d := by
  have u := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at u
  linarith [mul_le_mul_of_nonneg_right e hx.le,mul_le_of_le_one_right hd ux]

theorem log_tri (i j : ℕ) (hi : 0 < ‖F i‖) (hj : 0 < ‖F j‖) (hk : 0 < ‖F (i+j)‖) :
    log ‖tri F i j‖ = log ‖F i‖+log ‖F j‖+log ‖F (i+j)‖ := by
  rw [tri_size,log_mul (mul_pos hi hj).ne' hk.ne',log_mul hi.ne' hj.ne']

theorem size_error (h : Fits N F G a d) (k : ℕ) (hk : k ≤ N) :
    |‖F k‖-‖G k‖| ≤ 4*d := by
  have f (i) (e : i ≤ N) := h.str.trans_le (ample_input h.top h.ample i e)
  have g (i) (e : i ≤ N) := h.str.trans_le (ample_input h.upper h.ample' i e)
  have q : |log ‖F k‖-log ‖G k‖| ≤ 4*d := by
    refine log_contraction (fun i => log ‖F i‖-log ‖G i‖)
      (by simp [h.start,h.initial]) h.err (fun i j t => ?_) k hk
    have r := log_gap h.str h.err (h.ample i j t) (h.ample' i j t)
      ((abs_norm_sub_norm_le _ _).trans (h.tests i j t))
    have u : i+j ≤ N := t.elim And.right Eq.le
    rw [log_tri i j (f i (by omega)) (f j (by omega)) (f _ u),
      log_tri i j (g i (by omega)) (g j (by omega)) (g _ u)] at r
    convert r using 2
    ring
  have hd := mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.err
  exact abs_le.mpr ⟨by
    linarith [from_log (g _ hk) (f _ hk) (h.upper k) hd (by linarith [neg_le_abs (log ‖F k‖-log ‖G k‖)])],
    from_log (f _ hk) (g _ hk) (h.top k) hd ((le_abs_self _).trans q)⟩
end
end ModularTime.Slices
