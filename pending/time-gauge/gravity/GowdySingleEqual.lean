import GowdySingleMove

/-! # One harmonic separates every unequal short interval in a neighborhood

The exact degeneracy consists of all equal-area pairs. A compact maximum
argument globalizes the increase along the level curve inside a small box.
-/
noncomputable section
namespace ADM.Gowdy.Single.Near
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set

namespace Box
variable (B : Box)

theorem ordered {x y : Pair} (hx : x ∈ B.region) (hy : y ∈ B.region)
    (he : b x = b y) (hn : b x ≠ 0) (hl : x.1 < y.1) : d x < d y := by
  let K := Icc x y ∩ b ⁻¹' {b x}
  have hc : ContinuousOn b (Icc x y) := fun z hz =>
    (show ContinuousAt b z from (trans_cont 0 (B.pos z (B.rectangle hx hy hz))).2.1).continuousWithinAt
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hd : ContinuousOn d K := fun z hz =>
    (show ContinuousAt d z from (trans_cont 0
      (B.pos z (B.rectangle hx hy hz.1))).2.2.2).continuousWithinAt
  obtain ⟨w,hw,he',hd'⟩ := B.advance hx hy he hn hl
  have hwK : w ∈ K := ⟨hw,he'⟩
  obtain ⟨u,hu,hm⟩ := hK.exists_isMaxOn ⟨w,hwK⟩ hd
  have hub := B.rectangle hx hy hu.1
  have hux : b u = b x := hu.2
  have huy := hux.trans he
  have h1 : u.1 = y.1 := by
    by_contra hne
    obtain ⟨v,hv,ev,lv⟩ := B.advance hub hy huy (hux ▸ hn)
      (lt_of_le_of_ne hu.1.2.1 hne)
    have hvK : v ∈ K := ⟨⟨hu.1.1.trans hv.1,hv.2⟩,ev.trans hux⟩
    exact lv.not_ge (hm hvK)
  have h2 : u.2 = y.2 := by
    obtain ⟨_,_,e⟩ := B.equal_b hub hy huy
    rw [h1,sub_self,mul_zero] at e
    exact (sub_eq_zero.mp e).symm
  exact (hd'.trans_le (hm hwK)).trans_eq (congrArg d (Prod.ext h1 h2))

theorem identify {x y : Pair} (hx : x ∈ B.region) (hy : y ∈ B.region) (he : Same 0 x y) :
    x = y ∨ x.1 = x.2 ∧ y.1 = y.2 := by
  have hd : d x = d y := by
    have h := he (1,0) (by simp [axes])
    simp only [readout,one_mul,zero_mul,add_zero] at h
    exact (sq_eq_sq₀ (B.regular _ hx).2.2.le (B.regular _ hy).2.2.le).mp h
  have hb : b x = b y := by
    have h := he (1,1) (by simp [axes])
    have hh := he (0,1) (by simp [axes])
    simp only [readout,one_mul,zero_mul,zero_add] at h hh
    change (d x + b x)^2 = (d y + b y)^2 at h
    change b x ^ 2 = b y ^ 2 at hh
    rw [←hd] at h
    apply mul_left_cancel₀ (B.regular _ hx).2.2.ne'
    linarith only [h,hh]
  by_cases hz : b x = 0
  · obtain ⟨L,hL,l⟩ := B.b_factor hx
    obtain ⟨R,hR,r⟩ := B.b_factor hy
    rw [hz,eq_comm,mul_eq_zero] at l
    rw [←hb,hz,eq_comm,mul_eq_zero] at r
    exact Or.inr ⟨(sub_eq_zero.mp (l.resolve_left hL.ne')).symm,
      (sub_eq_zero.mp (r.resolve_left hR.ne')).symm⟩
  left
  rcases lt_trichotomy x.1 y.1 with h|h|h
  · exact ((B.ordered hx hy hb hz h).ne hd).elim
  · obtain ⟨_,_,e⟩ := B.equal_b hx hy hb
    rw [h,sub_self,mul_zero] at e
    exact Prod.ext h (sub_eq_zero.mp e).symm
  exact ((B.ordered hy hx hb.symm (hb ▸ hz) h).ne hd.symm).elim

end Box

theorem short_separate (s : Weyl.Time) :
    ∀ᶠ p : Point × Point in 𝓝 ((s,s),(s,s)),
      Same 0 (areas p.1) (areas p.2) → p.1 = p.2 ∨
        p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 := by
  obtain ⟨B,hB⟩ := exists_box s.property
  have hh : ∀ᶠ z : Point in 𝓝 (s,s), areas z ∈ B.region :=
    (areas_cont.tendsto (s,s)).eventually (eventually_mem_set.mpr hB)
  refine (hh.prodMk_nhds hh).mono ?_
  rintro ⟨z,w⟩ ⟨hz,hw⟩ he
  rcases B.identify hz hw he with h|h
  · exact Or.inl (areas_inj h)
  exact Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩

#print axioms Box.ordered
#print axioms short_separate

end ADM.Gowdy.Single.Near
