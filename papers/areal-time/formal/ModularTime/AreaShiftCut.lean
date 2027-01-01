import ModularTime.AreaShiftPayoff

/-! The price really is zero above the chord threshold. Below the threshold
the outer maximization needs no arguments past that chord. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

open Filter
open scoped Topology
variable {D : ℝ → ℝ} {u t b : ℝ}

structure Edge (D : ℝ → ℝ) : Prop where
  pos : 0 < D 1
  floor : ∀ x ∈ Icc (0:ℝ) 1, D 1 ≤ D x

theorem share (hu : 0 < u) (ht : u ≤ t) : u/t ∈ Icc (0:ℝ) 1 :=
  ⟨(div_pos hu (hu.trans_le ht)).le,(div_le_one (hu.trans_le ht)).mpr ht⟩

theorem balance_inc {x z : ℝ} (hx : 0 ≤ x) (hz : x ≤ z)
    (hu : 0 < u) (ht : u ≤ t) (hl : x ≤ u) :
    balance x u ≤ balance z t := by
  have hp := hu.trans_le ht
  have ha : x^2 ≤ u*t := by
    rw [sq]
    exact mul_le_mul hl (hl.trans ht) hx hu.le
  unfold balance
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hz 2) hu.le,
    mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha)]

theorem Edge.far (h : Edge D) (b : ℝ) (hu : D 1 ≤ u) :
    innerValue D b u = ((D 1)^2-b^2)/(2*u) := by
  have hp := h.pos.trans_le hu
  refine le_antisymm (inner_test _ _ hp) (inner_ge fun t ht => ?_)
  rw [← inner_weight hp,payoff,payoff,div_self hp.ne']
  exact sub_le_sub (balance_inc h.pos.le (h.floor _ (share hp ht)) hp ht hu) le_rfl

theorem Edge.restrict (h : Edge D) (hb : 0 ≤ b) (hbd : b ≤ D 1) (hu : D 1 ≤ u) :
    innerValue D b u ≤ innerValue D b (D 1) := by
  rw [h.far _ hu,h.far _ le_rfl]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (pow_le_pow_left₀ hb hbd 2))
    (by have := h.pos; positivity) (by linarith only [hu])

theorem Edge.inactive (h : Edge D) (hb : D 1 ≤ b) : value D b = 0 := by
  have hn (u : ℝ) (hu : 0 < u) : innerValue D b u ≤ 0 :=
    (inner_test D b hu).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ h.pos.le hb 2)) (by positivity))
  refine le_antisymm (value_le hn) ?_
  have hl : Tendsto (fun u : ℝ => ((D 1)^2-b^2)/(2*u)) atTop (𝓝 0) :=
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).const_div_atTop _
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop (D 1)] with u hu
  rw [← h.far b hu]
  apply le_csSup _ (mem_image_of_mem _ (show u ∈ Ioi (0:ℝ) from h.pos.trans_le hu))
  refine ⟨0,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hn x hx

end ModularTime.Gowdy.HistoryReader.Shift
