import ModularTime.AreaWindowBins

/-! A finite collection of error bins in one allowed history. Each
bin carries an actual profile with norm, velocity and value at the
tested point. No independence or phase restriction is used here. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set Finset
set_option maxHeartbeats 1850000

variable {ι : Type*} [Fintype ι]
variable {x y L e t r : ℝ} {R : ι → Profile y} {z : ι → ℝ}

structure Record (R : ι → Profile y) (z : ι → ℝ) (L e : ℝ) : Prop where
  range : ∀ i, z i ∈ Icc (0:ℝ) 1
  present : 0 < ∑ i, (R i).p
  total : ∑ i, (R i).m = 1
  speed : ∑ i, (R i).k ≤ L
  error : ∑ i, z i^2*(R i).m ≤ e

def mean (R : ι → Profile y) (g : ι → ℝ) := (∑ i, g i*(R i).p)/(∑ i, (R i).p)

theorem Record.sum (u : Record R z L e) (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    (hy : y ∈ Icc x (1-x)) {g : ι → ℝ}
    (hg : ∀ i, (price y (above L e t)+factor x y L e t*g i)*(R i).p ≤
      (R i).k-above L e t*(R i).m+t*(z i^2*(R i).m)) :
    mean R g ≤ 1/(1+odds x L e t) := by
  have ho := h.positive ht
  have hn := neg_pos.mpr (h.inner_price ht hy).1
  have hj : price y (above L e t)*(∑ i, (R i).p)+factor x y L e t*(∑ i, g i*(R i).p) ≤ 0 := by
    calc
      _ = ∑ i, ((price y (above L e t)+factor x y L e t*g i)*(R i).p) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        exact sum_congr rfl (fun i _ => by ring)
      _ ≤ ∑ i, ((R i).k-above L e t*(R i).m+t*(z i^2*(R i).m)) :=
        sum_le_sum (fun i _ => hg i)
      _ ≤ 0 := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,u.total,mul_one,above]
        linarith only [u.speed,mul_le_mul_of_nonneg_left u.error (h.room.1.trans ht.1).le]
  unfold factor at hj
  rw [mean,div_le_div_iff₀ u.present (by positivity),one_mul]
  apply le_of_mul_le_mul_left _ hn
  linarith only [hj]

theorem Record.second (u : Record R z L e) (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    (hy : y ∈ Icc x (1-x)) :
    mean R (fun i => z i^2) ≤ 1/(1+odds x L e t) :=
  u.sum h ht hy (fun i => h.bin_square ht hy (R i) (u.range i))

theorem Record.absolute (u : Record R z L e) (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    (hy : y ∈ Icc x (1-x)) (hr : 0 ≤ r)
    (hcomp : ∀ i, r < z i → ∃ c < π^2, above L e t-t*z i^2 ≤ c ∧
      (z i-r)*price x (below L e t) ≤ price x c) :
    mean R z ≤ 1/(1+odds x L e t)+r := by
  have he : mean R (fun i => z i-r) = mean R z-r := by
    unfold mean
    simp_rw [sub_mul,sum_sub_distrib,← mul_sum,sub_div,mul_div_cancel_right₀ _ u.present.ne']
  rw [← sub_le_iff_le_add,← he]
  exact u.sum h ht hy (fun i => h.bin_abs ht hy (R i) hr (u.range i) (hcomp i))

theorem Record.first (u : Record R z L e) (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    (hy : y ∈ Icc x (1-x)) (hs : below L e t < 0) :
    mean R z ≤ 1/(1+odds x L e t)+√(above L e t/t) := by
  have hp := h.room.1.trans ht.1
  have ha := (sq_pos_of_pos pi_pos).trans (h.middle ht).1.1
  have hd : above L e t ≤ t*√(above L e t/t)^2 := by
    rw [sq_sqrt (div_pos ha hp).le,mul_div_cancel₀ _ hp.ne']
  exact u.absolute h ht hy (sqrt_nonneg _) (fun i => h.zoom ht hs (sqrt_nonneg _) hd (u.range i))

end ModularTime.Gowdy.Window
