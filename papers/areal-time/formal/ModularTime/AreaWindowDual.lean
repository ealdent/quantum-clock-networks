import ModularTime.AreaWindowPoint

/-! The one-dimensional dual has an interior optimum. Its two boundary
zeros correspond to a free first mode and an internal Dirichlet node.
Stationarity gives exactly the required split of the integrated mass. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set Filter Topology
set_option maxHeartbeats 1800000
variable {x L e t : ℝ}

def low (L e : ℝ) := (L-π^2)/(1-e)
def high (x L e : ℝ) := (node x-L)/e
def above (L e t : ℝ) := L+e*t
def below (L e t : ℝ) := L-(1-e)*t
def odds (x L e t : ℝ) := price x (below L e t) * discount x (above L e t)

structure Regime (x L e : ℝ) : Prop where
  loc : left x
  frac : e ∈ Ioo (0:ℝ) 1
  gap : L ∈ Ioo (π^2) ((1-e)*node x + e*π^2)

theorem Regime.room (h : Regime x L e) : 0 < low L e ∧ low L e < high x L e := by
  have hp := sub_pos.mpr h.frac.2
  refine ⟨div_pos (sub_pos.mpr h.gap.1) hp,?_⟩
  rw [low,high,div_lt_div_iff₀ hp h.frac.1]
  linarith only [h.gap.2]

theorem Regime.sides (h : Regime x L e) (ht : t ∈ Icc (low L e) (high x L e)) :
    above L e t ∈ Ioc (π^2) (node x) ∧ below L e t ≤ π^2 := by
  have h1 := (div_le_iff₀ (sub_pos.mpr h.frac.2)).mp ht.1
  have h2 := (le_div_iff₀ h.frac.1).mp ht.2
  unfold above below
  exact ⟨⟨h.gap.1.trans (lt_add_of_pos_right _ (mul_pos h.frac.1
    (h.room.1.trans_le ht.1))),by linarith only [h2]⟩,by linarith only [h1]⟩

theorem Regime.middle (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e)) :
    above L e t ∈ Ioo (π^2) (node x) ∧ below L e t < π^2 := by
  have h1 := (div_lt_iff₀ (sub_pos.mpr h.frac.2)).mp ht.1
  have h2 := (lt_div_iff₀ h.frac.1).mp ht.2
  refine ⟨⟨(h.sides (Ioo_subset_Icc_self ht)).1.1,?_⟩,?_⟩
  · unfold above; linarith only [h2]
  · unfold below; linarith only [h1]

theorem Regime.formula (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e)) :
    odds x L e t = price x (below L e t)/(-price x (above L e t)) := by
  rw [odds,discount_eq h.loc (h.middle ht).1.2,div_eq_mul_inv,inv_neg]

theorem Regime.positive (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e)) :
    0 < odds x L e t := by
  rw [h.formula ht]
  exact div_pos (price_pos h.loc (h.middle ht).2) (neg_pos.mpr (price_neg h.loc (h.middle ht).1))

theorem Regime.interior (h : Regime x L e) :
    ∃ t ∈ Ioo (low L e) (high x L e), IsLocalMax (odds x L e) t ∧
      IsMaxOn (odds x L e) (Icc (low L e) (high x L e)) t := by
  have hc : ContinuousOn (odds x L e) (Icc (low L e) (high x L e)) := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    have ha := h.sides ht
    have h1 := price_deriv h.loc (ha.2.trans_lt (node_bounds h.loc).1)
    have h2 := discount_cont h.loc ha.1
    exact (h1.continuousAt.comp (show ContinuousAt (below L e) t by unfold below; fun_prop)).mul
      (h2.comp (show ContinuousAt (above L e) t by unfold above; fun_prop))
  obtain ⟨z,hz⟩ := exists_between h.room.2
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr h.room.2.le) hc
  have hp := (h.positive (t:=z) hz).trans_le (hm (Ioo_subset_Icc_self hz))
  have he : t ∈ Ioo (low L e) (high x L e) := by
    constructor
    · apply lt_of_le_of_ne ht.1
      intro eq
      have h0 : below L e (low L e) = π^2 := by
        rw [below,low,mul_div_cancel₀ _ (sub_pos.mpr h.frac.2).ne',sub_sub_cancel]
      rw [← eq,odds,h0,price_zero h.loc,zero_mul] at hp
      exact (lt_irrefl _) hp
    · apply lt_of_le_of_ne ht.2
      intro eq
      have h0 : above L e (high x L e) = node x := by
        rw [above,high,mul_div_cancel₀ _ h.frac.1.ne',add_sub_cancel]
      rw [eq,odds,h0,discount_node h.loc,mul_zero] at hp
      exact (lt_irrefl _) hp
  exact ⟨t,he,hm.isLocalMax (Icc_mem_nhds he.1 he.2),hm⟩

theorem Regime.balance (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    (hm : IsLocalMax (odds x L e) t) :
    (1-e)*lengthSq x (below L e t) =
      e*odds x L e t*lengthSq x (above L e t) := by
  obtain ⟨ha,hb⟩ := h.middle ht
  have h1 := (price_deriv h.loc ha.2).comp t
    (((hasDerivAt_id' t).const_mul e).const_add L)
  have h2 := (price_deriv h.loc (hb.trans (node_bounds h.loc).1)).comp t
    (((hasDerivAt_id' t).const_mul (1-e)).const_sub L)
  have hn := neg_pos.mpr (price_neg h.loc ha)
  have hd := h2.fun_div h1.neg hn.ne'
  have he : IsLocalMax (fun y => price x (below L e y)/(-price x (above L e y))) t := by
    change ∀ᶠ y in 𝓝 t, _ ≤ _
    filter_upwards [hm,Ioo_mem_nhds ht.1 ht.2] with y hy hy'
    rw [← h.formula hy',← h.formula ht]
    exact hy
  have hz := he.hasDerivAt_eq_zero hd
  change (_ - _)/(-price x (above L e t))^2 = 0 at hz
  have hz' := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ hn.ne')
  simp only [Function.comp_apply,Pi.neg_apply,mul_one] at hz'
  rw [h.formula ht]
  have hp := (price_neg h.loc ha).ne
  field_simp
  linarith only [hz']

end ModularTime.Gowdy.Window
