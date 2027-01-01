import ModularTime.AreaWindowCompare
import ModularTime.AreaWindowNode

/-! A single endpoint optimizer controls the entire retained interval.
The result is uniform in the mark, with no fixed lower bound on the
density at that mark beyond the requirement that it be present. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set Filter Topology
set_option maxHeartbeats 1800000
variable {x y a b L e t : ℝ}

theorem Profile.inner_bound (r : Profile y) (hx : left x) (hy : y ∈ Icc x (1-x))
    (ht : a < node x) : price y a*r.p ≤ r.k-a*r.m := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := ends hx hy ht
  obtain ⟨F,f,G,g,hF,hG,he,h5,h6,h7⟩ := r.realized
  have h := hF.edge_bound h1 h2
  have j := hG.edge_bound h3 h4
  rw [← he] at j
  unfold cost at h j
  rw [h5,h6,h7,price]
  linarith only [h,j]

theorem ratio_bound (hx : left x) (ha : a ∈ Ioo (π^2) (node x)) (hb : b < π^2)
    (hy : y ∈ Icc x (1-x)) :
    price y a < 0 ∧ price x b/(-price x a) ≤ price y b/(-price y a) := by
  have hba := hb.trans ha.1
  have hwa := wave_negative (b:=a) ⟨ha.1,ha.2.trans (node_bounds hx).2.1⟩
  have hwb : 0 < wave b 1 := wave_pos one_pos (by simpa only [first,div_one] using hb)
  have hc := compare hx ((sq_pos_of_pos pi_pos).trans ha.1) hba.le ha.2 hy
  have he (z : ℝ) (hz : z ∈ Icc x (1-x)) :
      price z a < 0 ∧ price z b/(-price z a) =
        wave b 1/(-wave a 1) * (sectionProd a z/sectionProd b z) := by
    obtain ⟨h1,h2,_⟩ := section_info hx ha.2 hz
    obtain ⟨_,h3,_⟩ := section_info hx (hba.trans ha.2) hz
    rw [h2,h3]
    refine ⟨div_neg_of_neg_of_pos hwa h1,?_⟩
    rw [← neg_div,div_div_eq_mul_div]
    ring
  obtain ⟨h1,h2⟩ := he y hy
  refine ⟨h1,?_⟩
  rw [h2,(he x (left_mem_Icc.mpr (hy.1.trans hy.2))).2]
  exact mul_le_mul_of_nonneg_left hc (div_pos hwb (neg_pos.mpr hwa)).le

theorem Regime.trimmed (h : Regime x L e) (ht : t ∈ Ioo (low L e) (high x L e))
    (hy : y ∈ Icc x (1-x)) {A B : Profile y} (ha : Allowed L e A B) :
    share A B ≤ 1/(1+odds x L e t) := by
  obtain ⟨hα,hβ⟩ := h.middle ht
  have h1 := A.inner_bound h.loc hy hα.2
  have h2 := B.inner_bound h.loc hy (hβ.trans (node_bounds h.loc).1)
  have h3 := mul_le_mul_of_nonneg_left ha.excitation (h.room.1.trans ht.1).le
  have h4 : price y (above L e t)*A.p + price y (below L e t)*B.p ≤ 0 := by
    unfold above below at *
    linarith only [h1,h2,ha.motion,h3]
  have hz := h.positive ht
  obtain ⟨hn,hr⟩ := ratio_bound h.loc hα hβ hy
  rw [share,div_le_div_iff₀ ha.present (by positivity),h.formula ht,one_mul,mul_add,mul_one,
    add_comm,add_le_add_iff_right]
  apply (mul_le_mul_of_nonneg_left hr B.pos.1).trans
  rw [← mul_div_assoc,div_le_iff₀ (neg_pos.mpr hn)]
  linarith only [h4]

theorem Regime.worst (h : Regime x L e) :
    ∃ t ∈ Ioo (low L e) (high x L e),
      IsMaxOn (odds x L e) (Icc (low L e) (high x L e)) t ∧
      ∃ A B : Profile x, Allowed L e A B ∧ share A B = 1/(1+odds x L e t) ∧
        ∀ y ∈ Icc x (1-x), ∀ R S : Profile y, Allowed L e R S → share R S ≤ share A B := by
  obtain ⟨t,ht,hm,A,B,ha,hs,_⟩ := h.exact
  refine ⟨t,ht,hm,A,B,ha,hs,?_⟩
  intro y hy R S hn
  rw [hs]
  exact h.trimmed ht hy hn

end ModularTime.Gowdy.Window
