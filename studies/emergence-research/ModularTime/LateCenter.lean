import ModularTime.LateTaylor

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


variable {u v : SeqR} {a b r d : ℝ}

theorem V_local (h : Ball u (1/32)) (j : ℕ)
    (ha : |a| ≤ r) (hb : |b| ≤ r) :
    |V u (freq j+a) - V u (freq j+b)| ≤ |a-b| * ((19/32)/idx j+r) := by
  have C := density_cont h.sum
  have e := avg_remainder (freq j) ha hb C (fun _ _ => (density_pos h _).le)
    C (fun _ _ => (abs_of_pos (density_pos h _)).le)
  rw [density_mean h.sum,mul_one] at e
  have z := density_deriv h j
  rw [show (1/2:ℝ)+3*(1/32)=19/32 by norm_num] at z
  exact e.trans (mul_le_mul_of_nonneg_left (add_le_add_right z _) (abs_nonneg _))

theorem V_dist (h : Ball u (1/32)) (s t : ℝ) : |V u s - V u t| ≤ |s-t| := by
  have C := density_cont h.sum
  have w (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) 1) :
      |density u x * tone s x - density u x * tone t x| ≤ |s-t| * density u x := by
    rw [← mul_sub,abs_mul,abs_of_pos (density_pos h _),mul_comm |s-t|]
    exact mul_le_mul_of_nonneg_left (tone_dist hx s t) (density_pos h _).le
  have T := (C.mul (tone_cont s)).sub (C.mul (tone_cont t))
  have L := mean_le T (continuous_const.mul C) (fun x hx => (abs_le.mp (w x hx)).2)
  have M := mean_le (continuous_const.mul C) T
    (fun x hx => show -|s-t| *density u x ≤ _ by rw [neg_mul]; exact (abs_le.mp (w x hx)).1)
  rw [mean_mul,density_mean h.sum,mul_one] at L M
  rw [V,V,← mean_sub (C.mul (tone_cont _)) (C.mul (tone_cont _))]
  exact abs_le.mpr ⟨M,L⟩

theorem V_cont (h : Ball u (1/32)) : Continuous (V u) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine Metric.continuousAt_iff.mpr fun ε hε => ⟨ε,hε,?_⟩
  intro y hy
  rw [Real.dist_eq] at hy ⊢
  exact (V_dist h _ _).trans_lt hy

theorem correction_local (h : Ball u d) (j : ℕ) (ha : |a| ≤ r) (hb : |b| ≤ r) :
    |correction u (freq j+a) - correction u (freq j+b)| ≤
    |a-b| * (3*d/idx j+r*(4*d)) := by
  have e := avg_remainder (freq j) ha hb continuous_const
    (fun _ _ => show 0 ≤ 4*d by linarith [h.pos])
    (ripple_cont h.sum) (fun _ _ => ripple_le h _)
  rw [mean_const] at e
  exact e.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (ripple_deriv h j) _) (abs_nonneg _))

theorem correction_near (h : Ball u d) {a : ℝ} (p : 0 ≤ a) (q : a ≤ π) :
    |correction u a| ≤ 4*d*(1-cos a) := by
  have hu := ripple_cont h.sum
  have e (x : ℝ) (hx : x ∈ Icc (1/2:ℝ) 1) :
      |ripple u x * tone a x - ripple u x| ≤ 4*d*(1-cos a) := by
    have l : cos a ≤ tone a x := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg
      (by linarith [hx.1]) p) q (mul_le_of_le_one_left p hx.2)
    have up : tone a x ≤ 1 := cos_le_one _
    rw [← mul_sub_one,abs_mul,abs_of_nonpos (sub_nonpos.mpr up)]
    exact mul_le_mul (ripple_le h _) (by linarith) (by linarith) (by linarith [h.pos])
  have k := mean_abs ((hu.mul (tone_cont _)).sub hu) _ e
  rw [mean_sub (hu.mul (tone_cont _)) hu,ripple_mean h.sum,sub_zero] at k
  exact k

end ModularTime.Alarm

