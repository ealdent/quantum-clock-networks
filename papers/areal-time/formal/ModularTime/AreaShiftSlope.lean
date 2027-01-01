import ModularTime.AreaShiftContact

/-! Uniform bounds for every secant follow from interior supports alone. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {f : ℝ → ℝ} {K t d : ℝ}

theorem Above.reflect (h : Above f (1-t) d) :
    Above (fun u => f (1-u)) t (-d) := by
  obtain ⟨g,hg,he,hl⟩ := h
  refine ⟨fun u => g (1-u),?_,he,fun u hu => hl _ ⟨sub_pos.mpr hu.2,
    sub_lt_self _ hu.1⟩⟩
  simpa [Function.comp_def] using hg.comp t ((hasDerivAt_id' t).const_sub 1)

theorem lower_secant (hc : ContinuousOn f (Icc 0 1))
    (hs : ∀ u ∈ Ioo (0:ℝ) 1, ∃ d : ℝ, |d| ≤ K ∧ Above f u d) :
    MonotoneOn (fun u => f u+K*u) (Icc 0 1) := by
  refine support_mono (hc.add (continuousOn_const.mul continuousOn_id)) ?_
  intro u hu
  obtain ⟨d,hd,h⟩ := hs u hu
  exact ⟨d+K,by linarith only [(abs_le.mp hd).1],h.tilt K⟩

theorem support_lip (hc : ContinuousOn f (Icc 0 1))
    (hs : ∀ u ∈ Ioo (0:ℝ) 1, ∃ d : ℝ, |d| ≤ K ∧ Above f u d)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |f x-f y| ≤ K*|x-y| := by
  have hr : MapsTo (fun u : ℝ => 1-u) (Icc 0 1) (Icc 0 1) :=
    fun u hu => ⟨sub_nonneg.mpr hu.2,sub_le_self _ hu.1⟩
  have hf := lower_secant hc hs
  have hb : MonotoneOn (fun u => f (1-u)+K*u) (Icc 0 1) := by
    refine lower_secant (hc.comp (continuous_const.sub continuous_id).continuousOn hr) ?_
    intro u hu
    obtain ⟨d,hd,h⟩ := hs (1-u) ⟨sub_pos.mpr hu.2,sub_lt_self _ hu.1⟩
    exact ⟨-d,by rwa [abs_neg],h.reflect⟩
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]
    exact this hy hx (le_of_not_ge hxy)
  have h1 := hf hx hy hxy
  have h2 := hb (hr hy) (hr hx) (sub_le_sub_left hxy 1)
  dsimp only at h1 h2
  rw [sub_sub_cancel,sub_sub_cancel] at h2
  rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

end ModularTime.Gowdy.HistoryReader.Shift
