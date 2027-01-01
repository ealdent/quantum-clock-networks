import GowdyVolumeRotorConfig

/-! # Compact tent profiles on a cyclic coordinate

Distance from zero is computed with the least absolute representative.
The difference of two neighboring samples is controlled by three
translates of the original tent, with no dependence on the number of
samples or the total coordinate extent. -/

noncomputable section
namespace ADM.Gowdy.VolumeTrial
open VolumeGraph VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

variable {m N : ℕ} [NeZero N] {δ η : ℝ}

def radius (δ : ℝ) (u : ZMod m) : ℝ := |δ * (u.valMinAbs : ℝ)|

def tent (δ : ℝ) (u : ZMod m) : ℝ := max (2 - radius δ u) 0

theorem tent_nonneg (δ : ℝ) (u : ZMod m) : 0 ≤ tent δ u := le_max_right _ _

theorem tent_zero (δ : ℝ) : tent δ (0 : ZMod m) = 2 := by
  norm_num [tent,radius]

theorem radius_lt (u : ZMod m) (h : tent δ u ≠ 0) : radius δ u < 2 := by
  contrapose! h
  exact max_eq_right (sub_nonpos.mpr h)

variable [NeZero m]

theorem radius_le (δ : ℝ) (u : ZMod m) (z : ℤ) (h : (z : ZMod m) = u) :
    radius δ u ≤ |δ * (z:ℝ)| := by
  have hs : u.valMinAbs.natAbs ≤ z.natAbs :=
    ZMod.natAbs_min_of_le_div_two m _ _ (by rw [ZMod.coe_valMinAbs,h])
      (ZMod.natAbs_valMinAbs_le u)
  have ht : (u.valMinAbs.natAbs : ℝ) ≤ (z.natAbs : ℝ) := by exact_mod_cast hs
  rw [Int.cast_natAbs,Int.cast_natAbs,Int.cast_abs,Int.cast_abs] at ht
  rw [radius,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

private theorem radius_step (hδ : 0 < δ) (u : ZMod m) :
    |radius δ (u+1) - radius δ u| ≤ δ := by
  have h₁ := radius_le δ (u+1) (u.valMinAbs+1) (by simp)
  have h₂ := radius_le δ u ((u+1).valMinAbs-1) (by simp)
  rw [Int.cast_add,Int.cast_one,mul_add,mul_one] at h₁
  rw [Int.cast_sub,Int.cast_one,mul_sub,mul_one] at h₂
  apply abs_sub_le_iff.mpr
  constructor
  · refine sub_le_iff_le_add'.mpr (h₁.trans ?_)
    simpa only [abs_of_pos hδ,radius] using abs_add_le (δ * (u.valMinAbs : ℝ)) δ
  · refine sub_le_iff_le_add'.mpr (h₂.trans ?_)
    simpa only [sub_eq_add_neg,abs_neg,abs_of_pos hδ,radius] using
      abs_add_le (δ * ((u+1).valMinAbs : ℝ)) (-δ)

theorem tent_step (hδ : 0 < δ) (u : ZMod m) :
    |tent δ (u+1) - tent δ u| ≤ δ := by
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact radius_step hδ u

private theorem cover (hδ : 0 < δ) (hs : δ ≤ 1/2) :
    ∃ d : ZMod m, ∀ u : ZMod m, radius δ u ≤ 2 + δ →
      1 ≤ tent δ u + tent δ (u+d) + tent δ (u-d) := by
  let l : ℤ := ⌈(3/2)/δ⌉
  have hlo : 3/2 ≤ δ * (l:ℝ) := (div_le_iff₀' hδ).mp (Int.le_ceil _)
  have hhi : δ * (l:ℝ) ≤ 2 := by
    have hx := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((3/2)/δ)) hδ
    rw [mul_add,mul_div_cancel₀ _ hδ.ne',mul_one] at hx
    change δ * (⌈(3/2)/δ⌉ : ℤ) ≤ 2
    linarith
  refine ⟨l,fun u hu => ?_⟩
  have hc (v : ZMod m) : 2 - radius δ v ≤ tent δ v := le_max_left _ _
  have h₁ := tent_nonneg δ u
  have h₂ := tent_nonneg δ (u+(l : ZMod m))
  have h₃ := tent_nonneg δ (u-(l : ZMod m))
  by_cases h : radius δ u ≤ 1
  · linarith only [h,hc u,h₂,h₃]
  rw [radius,abs_le] at hu
  rw [radius,abs_le] at h
  by_cases hp : 1 ≤ δ * (u.valMinAbs:ℝ)
  · have hr := radius_le δ (u-(l : ZMod m)) (u.valMinAbs-l) (by simp)
    rw [Int.cast_sub,mul_sub] at hr
    have hl : radius δ (u-(l : ZMod m)) ≤ 1 := hr.trans (abs_le.mpr
      ⟨by linarith only [hp,hhi],by linarith only [hu.2,hlo,hs]⟩)
    linarith only [hl,hc (u-(l : ZMod m)),h₁,h₂]
  have hn : δ * (u.valMinAbs:ℝ) ≤ -1 := by
    by_contra! hn
    exact h ⟨hn.le,(not_le.mp hp).le⟩
  have hr := radius_le δ (u+(l : ZMod m)) (u.valMinAbs+l) (by simp)
  rw [Int.cast_add,mul_add] at hr
  have hl : radius δ (u+(l : ZMod m)) ≤ 1 := hr.trans (abs_le.mpr
    ⟨by linarith only [hu.1,hlo,hs],by linarith only [hn,hhi]⟩)
  linarith only [hl,hc (u+(l : ZMod m)),h₁,h₃]

theorem tent_difference (hδ : 0 < δ) :
    ∃ d : ZMod m, ∀ u : ZMod m, |tent δ (u+1) - tent δ (u-1)| ≤
      2*δ*(tent δ u + tent δ (u+d) + tent δ (u-d)) := by
  by_cases hs : δ ≤ 1/2
  · obtain ⟨d,hd⟩ := cover (m := m) hδ hs
    refine ⟨d,fun u => ?_⟩
    by_cases hu : radius δ u ≤ 2+δ
    · have h₁ := abs_le.mp (tent_step hδ u)
      have h₂ := abs_le.mp (tent_step hδ (u-1))
      rw [sub_add_cancel] at h₂
      have h₃ : |tent δ (u+1) - tent δ (u-1)| ≤ 2*δ :=
        abs_le.mpr ⟨by linarith,by linarith⟩
      exact h₃.trans (le_mul_of_one_le_right (by positivity) (hd u hu))
    have h₁ := abs_le.mp (radius_step hδ u)
    have h₂ := abs_le.mp (radius_step hδ (u-1))
    rw [sub_add_cancel] at h₂
    have hz (v : ZMod m) (hv : 2 ≤ radius δ v) : tent δ v = 0 :=
      max_eq_right (sub_nonpos.mpr hv)
    rw [hz (u+1) (by linarith),hz (u-1) (by linarith),sub_zero,abs_zero]
    exact mul_nonneg (by positivity) (add_nonneg
      (add_nonneg (tent_nonneg _ _) (tent_nonneg _ _)) (tent_nonneg _ _))
  refine ⟨1,fun u => ?_⟩
  have h₁ := tent_nonneg δ u
  have h₂ := tent_nonneg δ (u+1)
  have h₃ := tent_nonneg δ (u-1)
  apply le_trans _ (le_mul_of_one_le_left (add_nonneg (add_nonneg h₁ h₂) h₃)
    (by linarith : 1 ≤ 2*δ))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms radius
#print axioms tent
#print axioms tent_nonneg
#print axioms tent_zero
#print axioms radius_lt
#print axioms radius_le
#print axioms tent_step
#print axioms tent_difference

end ADM.Gowdy.VolumeTrial
