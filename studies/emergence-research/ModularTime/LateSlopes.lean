import ModularTime.LateDensity

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


theorem steep (t : ℝ) (u : sin (t * (2*π)) = 0)
    (v : sin (t * (2*π)/2) = 0) : |mean (slope (t*(2*π)))| ≤ (1/2)/|t| := by
  refine (slope_bound _ u v).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),mul_comm |t|,← div_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  linarith [pi_gt_three]

theorem mean_deriv (j : ℕ) : |mean (slope (freq j))| ≤ (1/2)/idx j := by
  simpa only [abs_of_pos (idx_pos j)] using
    steep (idx j) (freq_sin j) (half_sin j)

theorem term_deriv (j k : ℕ) :
    idx j * |2*mean (fun x => tone (freq k) x * slope (freq j) x)| ≤
      1 + (1/2)*(idx k / |idx j - idx k|) := by
  have jp := idx_pos j
  have kp := idx_pos k
  have plus := harm_sum j k
  have sub := harm_sub j k
  rw [freq,freq,← add_mul] at plus
  rw [freq,freq,← sub_mul] at sub
  have h := steep _ plus.1 plus.2
  have g := steep _ sub.1 sub.2
  rw [abs_of_pos (add_pos jp kp),add_mul] at h
  rw [sub_mul] at g
  rw [ts]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h g)) jp.le).trans ?_
  rw [mul_add]
  have lo : idx j * ((1/2)/(idx j+idx k)) ≤ 1/2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hi : idx j * ((1/2)/|idx j-idx k|) ≤ 1/2 + (1/2)*(idx k/|idx j-idx k|) := by
    by_cases q : j = k
    · simp [q]
    have w : 0 < |idx j-idx k| := lt_of_lt_of_le zero_lt_one (idx_gap q)
    field_simp
    linarith [le_abs_self (idx j - idx k)]
  linarith

theorem term_cost (j k : ℕ) : inv2 k * (1 + (1/2)*(idx k / |idx j - idx k|)) ≤
    5/4*inv2 k + 1/4*gap2 j k := by
  have p := idx_pos k
  by_cases q : j = k
  · subst j
    simp [gap2]
    linarith [inv2_pos k]
  have w : 0 < |idx j-idx k| := lt_of_lt_of_le zero_lt_one (idx_gap q)
  unfold inv2 gap2
  nth_rw 1 [← sq_abs (idx j - idx k)]
  field_simp
  nlinarith [sq_nonneg (idx k - |idx j - idx k|)]

theorem slope_row (j : ℕ) :
    Summable (fun k => 5/4*inv2 k + 1/4*gap2 j k) ∧
    (∑' k, (5/4*inv2 k + 1/4*gap2 j k)) ≤ 3 := by
  have p := count_inv2.summable
  have g := gap2_sum j
  refine ⟨(p.mul_left _).add (g.mul_left _),?_⟩
  rw [(p.mul_left _).tsum_add (g.mul_left _),p.tsum_mul_left,g.tsum_mul_left]
  linarith [inv2_cost,gap2_cost j]

theorem ripple_deriv {u : SeqR} {r : ℝ} (h : Ball u r) (j : ℕ) :
    |mean (fun x => ripple u x * slope (freq j) x)| ≤ 3*r/idx j := by
  have a := (correction_swap h.sum (slope_cont (freq j)) (slope_abs _)).mul_left (idx j)
  let y := fun k => idx j * (u k * (2 * mean (fun x => tone (freq k) x * slope (freq j) x)))
  have g (k : ℕ) : ‖y k‖ ≤ r*(5/4*inv2 k + 1/4*gap2 j k) := by
    let t := 2 * mean (fun x => tone (freq k) x * slope (freq j) x)
    change ‖idx j * (u k * t)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (idx_pos j),abs_mul,mul_left_comm]
    calc
      _ ≤ (r*inv2 k) * (1 + (1/2)*(idx k / |idx j - idx k|)) :=
        mul_le_mul (h k) (term_deriv j k) (by have := idx_pos j; positivity)
          (mul_nonneg h.pos (inv2_pos _).le)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (term_cost j k) h.pos
  rw [le_div_iff₀ (idx_pos j),mul_comm _ (idx j),← abs_of_pos (idx_pos j),← abs_mul,
    ← Real.norm_eq_abs,← a.tsum_eq]
  have s := (slope_row j).1
  refine (norm_tsum_le_tsum_norm a.summable.norm).trans
    ((a.summable.norm.tsum_le_tsum g (s.mul_left r)).trans ?_)
  rw [s.tsum_mul_left,mul_comm]
  exact mul_le_mul_of_nonneg_right (slope_row j).2 h.pos

theorem density_deriv {u : SeqR} {r : ℝ} (h : Ball u r) (j : ℕ) :
    |mean (fun x => density u x * slope (freq j) x)| ≤ (1/2+3*r)/idx j := by
  simp only [density,add_mul,one_mul]
  rw [mean_add (slope_cont _) ((ripple_cont h.sum).mul (slope_cont _)),add_div]
  exact (abs_add_le _ _).trans (add_le_add (mean_deriv j) (ripple_deriv h j))

end ModularTime.Alarm

