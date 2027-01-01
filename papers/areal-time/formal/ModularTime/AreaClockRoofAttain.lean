import ModularTime.AreaClockRoofGap

/-! Tightness before combining frequencies. In particular, if the two
weights are equal, the same ensemble works for every reference gap. -/
noncomputable section
namespace ModularTime.Gowdy.ClockRoof
open Real Set
set_option maxHeartbeats 1600000
variable {k l d a x r s b : ℝ}

theorem contacts (hk : 0 < k) (hl : 0 < l)
    (ha : a ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hm : x^2 < a*(1-a)) :
    ∃ r s : ℝ, r ∈ Icc (0:ℝ) 1 ∧ s ∈ Icc (0:ℝ) 1 ∧ r < a ∧ a < s ∧
      line k l a*off r = line k l r*x ∧ line k l a*off s = line k l s*x := by
  let f := fun q => line k l a*off q-line k l q*x
  have hc : Continuous f := by unfold f off line;fun_prop
  have hp : 0 < f a := by
    have ho : x < off a := (Real.lt_sqrt hx).mpr hm
    exact sub_pos.mpr (mul_lt_mul_of_pos_left ho (line_pos hk hl ha))
  have h0 : f 0 ≤ 0 := by simp [f,line,off,mul_nonneg hl.le hx]
  have h1 : f 1 ≤ 0 := by simp [f,line,off,mul_nonneg hk.le hx]
  obtain ⟨r,hr,hfr⟩ := intermediate_value_Icc ha.1 hc.continuousOn
    (show (0:ℝ) ∈ Icc (f 0) (f a) from ⟨h0,hp.le⟩)
  obtain ⟨s,hs,hfs⟩ := intermediate_value_Icc' ha.2 hc.continuousOn
    (show (0:ℝ) ∈ Icc (f 1) (f a) from ⟨h1,hp.le⟩)
  refine ⟨r,s,⟨hr.1,hr.2.trans ha.2⟩,⟨ha.1.trans hs.1,hs.2⟩,
    hr.2.lt_of_ne ?_,hs.1.lt_of_ne ?_,sub_eq_zero.mp hfr,sub_eq_zero.mp hfs⟩
  · intro h;subst r;linarith
  intro h;subst s;linarith

theorem line_two (k l : ℝ) (ht : b*r+(1-b)*s = a) :
    b*line k l r+(1-b)*line k l s = line k l a := by
  rw [← ht]
  unfold line
  ring

theorem unique_mode (hk : 0 < k) (hl : 0 < l)
    (ha : a ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hm : x^2 ≤ a*(1-a)) :
    ∃ r s b : ℝ, r ∈ Icc (0:ℝ) 1 ∧ s ∈ Icc (0:ℝ) 1 ∧ b ∈ Icc (0:ℝ) 1 ∧
      b*r+(1-b)*s = a ∧ b*off r+(1-b)*off s = x ∧
      ∀ d > 0, b*price k l d r (off r)+(1-b)*price k l d s (off s) = price k l d a x := by
  rcases hm.eq_or_lt with he|ht
  · refine ⟨a,a,1,ha,ha,⟨zero_le_one,le_rfl⟩,?_⟩
    simp [off,← he,sqrt_sq hx]
  obtain ⟨r,s,hr,hs,hra,has,h1,h2⟩ := contacts hk hl ha hx ht
  let b := (s-a)/(s-r)
  have hp := sub_pos.mpr (hra.trans has)
  have hb : b ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (sub_pos.mpr has) hp).le,(div_le_one hp).mpr (by linarith)⟩
  have hq : b*r+(1-b)*s = a := by
    unfold b
    field_simp
    ring
  have hs' := (line_pos hk hl ha).ne'
  have hf := line_two k l hq
  refine ⟨r,s,b,hr,hs,hb,hq,?_,?_⟩
  · apply mul_left_cancel₀ hs'
    linear_combination b*h1+(1-b)*h2+x*hf
  intro d hd
  apply mul_left_cancel₀ hs'
  linear_combination b*(price_on_ray hd hk hl ha hr hx h1) +
    (1-b)*(price_on_ray hd hk hl ha hs hx h2) + (price k l d a x)*hf

end ModularTime.Gowdy.ClockRoof
