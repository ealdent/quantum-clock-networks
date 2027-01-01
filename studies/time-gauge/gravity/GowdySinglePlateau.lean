import GowdySingleTilt

/-! # Local separation modulo equality of both endpoint areas -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Set

def Blind (z w : Point) : Prop := z = w ∨ z.1 = z.2 ∧ w.1 = w.2

namespace Near

theorem tilt_same {x y : Pair} (he : Same 0 x y) (C : ℝ) : tilt C x = tilt C y := by
  have hd := he (1,0) (by simp [axes])
  have hb := he (0,1) (by simp [axes])
  simp only [readout,one_mul,zero_mul,zero_add,add_zero] at hd hb
  exact congrArg₂ (· + ·) hd (congrArg (C * ·) hb)

def slope (t : ℝ) := 1 + excess (freq 0) t

theorem slope_cont {s : ℝ} (hs : 0 < s) : ContinuousAt slope s := by
  have hk := freq_pos 0
  exact continuousAt_const.add (continuousAt_const.div
    (continuousAt_const.mul (continuousAt_id.pow 2)) (by dsimp; positivity))

theorem slope_anti (s t : Time) (hst : s < t) : slope t.val < slope s.val := by
  have hs : 0 < s.val := s.property
  change s.val < t.val at hst
  have hk := freq_pos 0
  unfold slope excess
  gcongr

theorem ordered_boxes {s t : Time} (hst : s < t) :
    ∀ᶠ p : Point × Point in 𝓝 ((s,s),(t,t)),
      Same 0 (areas p.1) (areas p.2) → Blind p.1 p.2 := by
  obtain ⟨C,hC,hC'⟩ := exists_between (slope_anti s t hst)
  have hx : ∀ᶠ x in 𝓝 s.val, C < slope x := (slope_cont s.property).eventually (lt_mem_nhds hC')
  have hy : ∀ᶠ y in 𝓝 t.val, slope y < C := (slope_cont t.property).eventually (gt_mem_nhds hC)
  have hh := (tilt_uniform (C:=C) s.property hx).prodMk_nhds (tilt_uniform (C:=C) t.property hy)
  refine hh.mono ?_
  rintro ⟨z,w⟩ ⟨hz,hw⟩ he
  have ee := tilt_same he C
  change tilt C (areas z) = tilt C (areas w) at ee
  have hz' : z.1 = z.2 ∧ tilt C (areas z) = 1 ∨ tilt C (areas z) < 1 := by
    rcases hz with h|⟨u,hu,J,hJ,h⟩
    · exact Or.inl h
    exact Or.inr (sub_neg.mp (h.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hu) hJ)))
  have hw' : w.1 = w.2 ∧ tilt C (areas w) = 1 ∨ 1 < tilt C (areas w) := by
    rcases hw with h|⟨u,hu,J,hJ,h⟩
    · exact Or.inl h
    exact Or.inr (sub_pos.mp ((mul_pos (sub_pos.mpr hu) hJ).trans_eq h.symm))
  rcases hz' with ⟨h,h'⟩|h <;> rcases hw' with ⟨g,g'⟩|g
  · exact Or.inr ⟨h,g⟩
  · linarith
  · linarith
  · linarith

theorem all_boxes (s t : Time) :
    ∀ᶠ p : Point × Point in 𝓝 ((s,s),(t,t)),
      Same 0 (areas p.1) (areas p.2) → Blind p.1 p.2 := by
  rcases lt_trichotomy s t with h|rfl|h
  · exact ordered_boxes h
  · exact short_separate s
  have e := (continuous_swap.tendsto ((s,s),(t,t))).eventually (ordered_boxes h)
  refine e.mono fun p hp he => ?_
  rcases hp (fun i hi => (he i hi).symm) with hh|⟨u,v⟩
  · exact Or.inl hh.symm
  exact Or.inr ⟨v,u⟩
end Near

#print axioms Near.ordered_boxes
#print axioms Near.all_boxes

end ADM.Gowdy.Single
