import ModularTime.AreaWindowProfile

/-! Strong duality for the conditional occupation of a clock branch.
The optimizing profiles have the prescribed norm ratio and use the
entire kinetic allowance. Both sides of the cut are actual integrals. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set
set_option maxHeartbeats 1800000
variable {x L e t : ℝ}

theorem Profile.kinetic (A : Profile x) (hx : left x) (hp : 0 < A.p) : 0 < A.k := by
  have hh := sq_pos_of_pos pi_pos
  have h := (mul_pos (price_pos hx hh) hp).trans_le (A.bound hx (hh.trans (node_bounds hx).1))
  simpa using h

theorem Regime.exact (h : Regime x L e) :
    ∃ t ∈ Ioo (low L e) (high x L e),
      IsMaxOn (odds x L e) (Icc (low L e) (high x L e)) t ∧
      ∃ A B : Profile x, Allowed L e A B ∧ share A B = 1/(1+odds x L e t) ∧
        B.m = e*(A.m+B.m) ∧ A.k+B.k = L*(A.m+B.m) ∧
        ∀ R S : Profile x, Allowed L e R S → share R S ≤ share A B := by
  obtain ⟨t,ht,hm,hmax⟩ := h.interior
  obtain ⟨hα,hβ⟩ := h.middle ht
  have ho := h.positive ht
  obtain ⟨A,ha,hmA,hkA⟩ := attain h.loc hα.2 ho
  obtain ⟨B,hb,hmB,hkB⟩ := attain h.loc (hβ.trans (node_bounds h.loc).1) one_pos
  have he : B.m = e*(A.m+B.m) := by
    rw [hmA,hmB,one_mul]
    linarith only [h.balance ht hm]
  have hk : A.k+B.k = L*(A.m+B.m) := by
    have hc : odds x L e t*price x (above L e t) = -price x (below L e t) := by
      rw [h.formula ht,div_neg,neg_mul,div_mul_cancel₀ _ (price_neg h.loc hα).ne]
    rw [hc] at hkA
    unfold above below at hkA
    unfold below at hkB
    linarith only [hkA,hkB,congrArg (t*·) he]
  have hn : 0 < A.m+B.m := by
    have hp := A.pos.2.2.trans_lt (lt_add_of_pos_right _ (B.kinetic h.loc (by rw [hb]; exact one_pos)))
    rw [hk] at hp
    exact pos_of_mul_pos_right hp ((sq_pos_of_pos pi_pos).trans h.gap.1).le
  have hs : share A B = 1/(1+odds x L e t) := by rw [share,ha,hb,add_comm]
  refine ⟨t,ht,hmax,A,B,⟨?_,hn,he.le,hk.le⟩,hs,he,hk,fun R S hrs => ?_⟩
  · rw [ha,hb]
    positivity
  rw [hs]
  exact upper h ht hrs

end ModularTime.Gowdy.Window
