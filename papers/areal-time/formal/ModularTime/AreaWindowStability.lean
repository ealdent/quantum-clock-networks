import ModularTime.AreaWindowLaw

/-! An integrated branch probability can be perturbed by a relative
amount uniformly all the way up to the node threshold. This follows
by splitting one component, here at the level of the quadratic forms. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set
set_option maxHeartbeats 1900000
variable {x L e t c r p q : ℝ}

theorem Regime.fraction (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    {A B : Profile x} (ha : Allowed L r A B) (hc : c ∈ Icc (0:ℝ) 1)
    (he : c*r ≤ e) : c*share A B ≤ 1/(1+odds x L e t) := by
  obtain ⟨hα,hβ⟩ := h.middle ht
  have h1 := A.bound h.loc hα.2
  have h2 := B.bound h.loc (hβ.trans (node_bounds h.loc).1)
  have h3 := B.bound h.loc hα.2
  have h4 : c*B.m ≤ e*(A.m+B.m) :=
    (mul_le_mul_of_nonneg_left ha.excitation hc.1).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he ha.norm.le)
  have h5 : price x (above L e t)*(A.p+B.p-c*B.p) + price x (below L e t)*(c*B.p) ≤ 0 := by
    have h6 := mul_le_mul_of_nonneg_left h4 (h.room.1.trans ht.1).le
    have h7 := mul_le_mul_of_nonneg_left h2 hc.1
    have h8 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hc.2)
    unfold above below at *
    linarith only [h1,h6,h7,h8,ha.motion]
  have hz := h.positive ht
  have hn := neg_pos.mpr (price_neg h.loc hα)
  rw [share,← mul_div_assoc,div_le_div_iff₀ ha.present (by positivity),h.formula ht,one_mul,
    mul_add,mul_one,add_comm,← le_sub_iff_add_le,← mul_div_assoc,div_le_iff₀ hn]
  linarith only [h5]

theorem Sharp.scale (hx : left x) (he : e ∈ Ioo (0:ℝ) 1) (hl : π^2 ≤ L)
    (h : Sharp x L e p) (j : Sharp x L r q) (hc : c ∈ Icc (0:ℝ) 1)
    (hr : c*r ≤ e) : c*q ≤ p := by
  obtain ⟨A,B,h1,h2⟩ := j.1
  have hi : x ∈ Icc x (1-x) := left_mem_Icc.mpr (by linarith only [hx.2])
  rcases trichotomy hx he hl with ⟨rfl,_⟩ | ⟨hg,t,ht,_,hj⟩ | ⟨_,hj⟩
  · obtain ⟨C,D,hc',hs⟩ := ground_exact hx he
    rw [← h2]
    exact (mul_le_mul_of_nonneg_left (ground_upper hx h1) hc.1).trans
      (hr.trans (hs.symm.le.trans (h.2 x hi C D hc')))
  · obtain ⟨C,D,hc',hs⟩ := hj.1
    rw [← h2]
    exact (hg.fraction ht h1 hc hr).trans (hs.symm.le.trans (h.2 x hi C D hc'))
  obtain ⟨C,D,hc',hs⟩ := hj.1
  rw [← h2]
  exact (mul_le_of_le_one_right hc.1 (share_le_one h1)).trans
    (hc.2.trans (hs.symm.le.trans (h.2 x hi C D hc')))

theorem Sharp.mono (hx : left x) (h : Sharp x L e p) (j : Sharp x L r q) (he : e ≤ r) :
    p ≤ q := by
  obtain ⟨A,B,h1,h2⟩ := h.1
  rw [← h2]
  exact j.2 x (left_mem_Icc.mpr (by linarith only [hx.2])) A B
    { h1 with excitation := h1.excitation.trans (mul_le_mul_of_nonneg_right he h1.norm.le) }

end ModularTime.Gowdy.Window
