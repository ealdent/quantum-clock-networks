import ModularTime.AreaBandEdge

/-! A nonnegative remainder controls the departure from the minimizing radius.
This gives quantitative rigidity for approximate optima as well as equality. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def loss (x a : ℝ) := (x-a)^2/x

variable {a b c d x y : ℝ}

theorem loss_nonneg (hx : 0 < x) (a : ℝ) : 0 ≤ loss x a := by
  unfold loss
  positivity

theorem loss_eq (hx : 0 < x) : loss x a = 0 ↔ x=a := by
  simp [loss,hx.ne',sub_eq_zero]

theorem exact_loss (hx : 0 < x) (d : ℝ) :
    price x d=4*d+loss x (2*d) := by
  unfold price loss
  field_simp
  ring

theorem loss_le (hx : 0 < x) (hd : 0 < d) (hl : y ≤ x) :
    price (max (2*d) y) d+loss x (max (2*d) y) ≤ price x d := by
  rcases le_total y (2*d) with h|h
  · rw [max_eq_left h,exact_loss hx d]
    unfold price
    field_simp
    exact le_of_eq (by ring)
  rw [max_eq_right h]
  have hy : 0 < y := by linarith only [h,hd]
  have hq : 0 ≤ y^2-4*d^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) h 2]
  unfold price loss
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hl) hq]

theorem joint_lower (hx : 0 < x) (hd : 0 < d) (he : price x b ≤ c) :
    price (opt b c d) d+loss x (opt b c d) ≤ price x d :=
  loss_le hx hd (least_necessary hx he)

theorem unique_opt (hx : 0 < x) (hd : 0 < d) (he : price x b ≤ c) :
    price x d ≤ price (opt b c d) d ↔ x=opt b c d := by
  refine ⟨fun h => (loss_eq hx).mp ?_,fun h => le_of_eq (by rw [h])⟩
  linarith only [h,joint_lower hx hd he,loss_nonneg hx (opt b c d)]

theorem cost_minimal (hb : 0 < b) (hc : 4*b ≤ c) (hd : 0 < d) (hdb : d ≤ b) :
    0 < opt b c d ∧ opt b c d ≤ 2*b ∧ price (opt b c d) b ≤ c ∧
      ∀ x, 0 < x → price x b ≤ c →
        price (opt b c d) d ≤ price x d ∧ (price x d=price (opt b c d) d ↔ x=opt b c d) := by
  obtain ⟨h1,h2,h3⟩ := opt_bounds hb hc hdb
  refine ⟨h1,h2,h3,?_⟩
  intro x hx he
  have hl := (le_add_of_nonneg_right (loss_nonneg hx (opt b c d))).trans
    (joint_lower hx hd he)
  exact ⟨hl,fun h => (unique_opt hx hd he).mp h.le,fun h => by rw [h]⟩

end ModularTime.Gowdy.HistoryReader.Spectral
