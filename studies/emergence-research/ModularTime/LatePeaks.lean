import ModularTime.LatePeakWindow

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


variable {a d r : ℝ} {u v : SeqR} {j : ℕ}

def Peak (a : ℝ) (u : SeqR) (j : ℕ) (d : ℝ) :=
  |d| ≤ π ∧ ∀ t : ℝ, |t| ≤ π → gain a u j t ≤ gain a u j d

theorem peak_exists (a : ℝ) (h : Ball u (1/32)) (j : ℕ) :
    ∃ d, Peak a u j d := by
  have e : Continuous (gain a u j) := by
    have c := V_cont h
    unfold gain
    fun_prop
  obtain ⟨d,hd,y⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show -π ≤ π by linarith [pi_pos])) e.continuousOn
  exact ⟨d,abs_le.mpr hd,fun t ht => y (show t ∈ Icc (-π) π from abs_le.mp ht)⟩

theorem Peak.value (g : Peak a u j d) : 0 ≤ gain a u j d :=
  (gain_zero a u j).symm.le.trans (g.2 0 (by rw [abs_zero]; exact pi_pos.le))

theorem Peak.close (g : Peak a u j d) (p : Small a) (h : Ball u (1/32)) :
    |d| ≤ (1/32)/idx j := by
  have z := p.first_window h g.1 g.value
  have e : |9/10*d| ≤ |d| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<9/10)]
    linarith [abs_nonneg d]
  have s := g.2 _ (e.trans g.1)
  have k := (le_abs_self _).trans (V_local h j (le_refl |d|) e)
  rw [show d-9/10*d=d/10 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10)] at k
  have v := p.ratio_min h
  have b := mul_le_mul v (cos_rise z) (by positivity) (by linarith)
  unfold gain at s
  have a1 : (0.09:ℝ)*31*|d|^2 ≤ |d| /10*((19/32)/idx j+|d|) := by
    rw [sq_abs]
    linarith
  by_contra! hd
  have lo : 19/32/idx j < 19*|d| := by
    rw [show 19/32/idx j = 19*((1/32)/idx j) by ring]
    linarith
  nlinarith [mul_lt_mul_of_pos_left lo (show 0 < |d| from
    lt_trans (div_pos (by norm_num) (idx_pos j)) hd)]

theorem short_square (j : ℕ) (hd : |d| ≤ (1/32)/idx j) :
    d^2 ≤ inv2 j / 1024 := by
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg d) hd 2).trans ?_
  rw [div_pow,inv2]
  apply le_of_eq
  ring

theorem short_product (j : ℕ) (hd : |d| ≤ (1/32)/idx j) :
    |d| /idx j ≤ inv2 j / 32 := by
  refine (div_le_div_of_nonneg_right hd (idx_pos _).le).trans ?_
  unfold inv2
  apply le_of_eq
  ring

theorem Peak.budget (g : Peak a u j d) (p : Small a) (h : Ball u (1/32)) :
    |gain a u j d| ≤ 1/32*inv2 j := by
  have l := V_local h j (le_refl |d|) (show |(0:ℝ)| ≤ |d| by simp)
  rw [add_zero,sub_zero] at l
  rw [abs_of_nonneg g.value]
  have e := g.close p h
  have q : ratio a u * (cos d-1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [p.ratio_min h]) (by linarith [cos_le_one d])
  unfold gain
  have m := (le_abs_self _).trans l
  rw [show |d| * (19/32/idx j+|d|) = (19/32)*(|d| /idx j)+d^2 by
    rw [← sq_abs d];ring] at m
  linarith [short_product j e,short_square j e,inv2_pos j]

theorem Small.gain_diff (p : Small a) (h : Ball u (1/32)) (f : Ball v (1/32))
    (k : Ball (u-v) r) (hd : |d| ≤ (1/32)/idx j) :
    |gain a u j d - gain a v j d| ≤ (1/2*r)*inv2 j := by
  have ht : |(ratio a u-ratio a v)*(cos d-1)| ≤ (4*r)*(d^2/2) := by
    rw [abs_mul]
    apply mul_le_mul (p.ratio_dist h f k) _ (abs_nonneg _) (by linarith [k.pos])
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith [one_sub_sq_div_two_le_cos (x := d)]
  have e := correction_local k j (le_refl |d|) (show |(0:ℝ)| ≤ |d| by simp)
  rw [add_zero,sub_zero,← V_sub h.sum f.sum,← V_sub h.sum f.sum] at e
  unfold gain
  rw [add_sub_add_comm,← sub_mul,sub_sub_sub_comm (V u (freq j+d))]
  refine (abs_add_le _ _).trans ((add_le_add ht e).trans ?_)
  have i := mul_le_mul_of_nonneg_left (short_product j hd) k.pos
  have m := mul_le_mul_of_nonneg_left (short_square j hd) k.pos
  rw [show |d| * (3*r/idx j+|d| *(4*r)) = 3*r*(|d| /idx j) + 4*r*d^2 by
    rw [← sq_abs d]; ring]
  linarith [mul_nonneg k.pos (inv2_pos j).le]

end ModularTime.Alarm

