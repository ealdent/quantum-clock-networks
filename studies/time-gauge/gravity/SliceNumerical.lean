import SliceGroup

/-! The attainable instantaneous expectations have no internal gaps. -/

noncomputable section

namespace ADM.Slice.GroupLaw

open Set Pair
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {U : ℝ → Op E}

/-- Fix the sign of a witness so its straight segment from `x` avoids zero. -/
private theorem aligned (x : E) {t b : ℝ} (hb : Attains U t b) :
    ∃ y w : E, ‖y‖ = 1 ∧ HasDerivAt (fun s => U s y) w t ∧
      -(⟪U t y,w⟫_ℂ).im = b ∧ 0 ≤ (⟪x,y⟫_ℂ).re := by
  obtain ⟨y,w,hy,hw,he⟩ := hb
  rcases le_total 0 (⟪x,y⟫_ℂ).re with h | h
  · exact ⟨y,w,hy,hw,he,h⟩
  refine ⟨-y,-w,by simpa using hy,?_,?_,?_⟩
  · simpa only [map_neg] using hw.fun_neg
  · simpa only [map_neg,inner_neg_left,inner_neg_right,neg_neg] using he
  · simpa only [inner_neg_right,Complex.neg_re] using neg_nonneg.mpr h

/-- At a single instant the interval property requires only the two witnessing
orbit derivatives. No group law or common operator derivative is needed. -/
theorem attains_between {t a b e : ℝ} (ha : Attains U t a) (hb : Attains U t b)
    (hae : a ≤ e) (heb : e ≤ b) : Attains U t e := by
  obtain ⟨x,v,hx,hv,ea⟩ := ha
  obtain ⟨y,w,hy,hw,eb,hxy⟩ := aligned x hb
  let X (r : ℝ) := ((1-r : ℝ) : ℂ) • x + (r : ℂ) • y
  let V (r : ℝ) := ((1-r : ℝ) : ℂ) • v + (r : ℂ) • w
  let F (r : ℝ) := -(⟪U t (X r), V r⟫_ℂ).im - e * ‖X r‖^2
  have hX : Continuous X := by unfold X; fun_prop
  have hV : Continuous V := by unfold V; fun_prop
  have hF : Continuous F :=
    (Complex.continuous_im.comp (((U t).continuous.comp hX).inner hV)).neg.sub
      (continuous_const.mul (hX.norm.pow 2))
  have h0 : F 0 = a - e := by simp [F,X,V,hx,ea]
  have h1 : F 1 = b - e := by simp [F,X,V,hy,eb]
  obtain ⟨r,hr,hroot⟩ := intermediate_value_Icc zero_le_one hF.continuousOn
    (show (0 : ℝ) ∈ Icc (F 0) (F 1) from
      ⟨by rw [h0]; exact sub_nonpos.mpr hae,by rw [h1]; exact sub_nonneg.mpr heb⟩)
  have hn : ‖X r‖ ≠ 0 := by
    intro hzero
    rcases hr.2.eq_or_lt with h | h
    · subst r
      simp [X,hy] at hzero
    have hself : (⟪x,x⟫_ℂ).re = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
    have hp : (⟪x,X r⟫_ℂ).re = 0 := by rw [norm_eq_zero.mp hzero,inner_zero_right,Complex.zero_re]
    unfold X at hp
    rw [inner_add_right,inner_smul_right,inner_smul_right,Complex.add_re,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,hself,hx] at hp
    linarith [mul_nonneg hr.1 hxy]
  have hd : HasDerivAt (fun s => U s (X r)) (V r) t := by
    simpa only [X,V,map_add,map_smul] using
      (hv.fun_const_smul ((1-r : ℝ) : ℂ)).fun_add (hw.fun_const_smul (r : ℂ))
  exact Attains.scale hn hd (sub_eq_zero.mp hroot)

theorem attains_ordConnected (U : ℝ → Op E) (t : ℝ) :
    OrdConnected {a | Attains U t a} :=
  ⟨fun _ ha _ hb _ h => attains_between ha hb h.1 h.2⟩

/-- Omission at a single instant forces a one-sided bound there. -/
theorem omit_at {t e : ℝ} (hm : ¬ Attains U t e) :
    (∀ a : ℝ, Attains U t a → e ≤ a) ∨ (∀ a : ℝ, Attains U t a → a ≤ e) := by
  by_cases h : ∀ a : ℝ, Attains U t a → e ≤ a
  · exact Or.inl h
  push_neg at h
  obtain ⟨a,ha,hae⟩ := h
  exact Or.inr fun b hb => le_of_not_gt fun heb => hm (attains_between ha hb hae.le heb.le)

/-- For a group, omission at any instant bounds all expectations at zero. -/
theorem omit_dichotomy (hu : GroupLaw U) {t e : ℝ} (hm : ¬ Attains U t e) :
    (∀ a : ℝ, Attains U 0 a → e ≤ a) ∨ (∀ a : ℝ, Attains U 0 a → a ≤ e) :=
  omit_at (t := 0) (fun he => hm (hu.attains_translate he t))

#print axioms attains_between
#print axioms attains_ordConnected
#print axioms omit_at
#print axioms omit_dichotomy

end ADM.Slice.GroupLaw
