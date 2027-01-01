import ModularTime.AreaClockResolution

/-! The cutoff for a moving input. At this cutoff the greater of
the single-mark information and the averaged information divided
by the required temporal resolution equals the cutoff itself. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Set
set_option maxHeartbeats 1400000
variable {S L δ g Y : ℝ}

def precision (S L δ g : ℝ) :=
  if 0 < δ then max S (min L ((L/δ)^(1/(1+g)))) else L

def cells (δ g Y : ℝ) := max 1 (δ * Y^g)

theorem precision_ranges (hl : S ≤ L) :
    precision S L δ g ∈ Icc S L := by
  unfold precision
  split
  · exact ⟨le_max_left _ _,max_le hl (min_le_left _ _)⟩
  exact ⟨hl,le_rfl⟩

theorem balance (hs : 1 ≤ S) (hl : S ≤ L) (hg : 0 ≤ g) :
    let y := precision S L δ g
    max S (L / cells δ g y) = y := by
  have hp := zero_lt_one.trans_le (hs.trans hl)
  by_cases hd : 0 < δ
  · let x := (L/δ)^(1/(1+g))
    have hx : 0 < x := by unfold x; positivity
    have he : δ*x^g*x = L := by
      rw [mul_assoc,← rpow_add_one hx.ne']
      unfold x
      rw [← rpow_mul (by positivity),add_comm g,one_div_mul_cancel (by positivity),
        rpow_one,mul_div_cancel₀ _ hd.ne']
    change max S (L / cells δ g (precision S L δ g)) = precision S L δ g
    simp only [precision,if_pos hd]
    change max S (L / cells δ g (max S (min L x))) = max S (min L x)
    rcases le_total x S with h|h
    · rw [min_eq_right (h.trans hl),max_eq_left h,max_eq_left]
      have hc : 0 < cells δ g S := zero_lt_one.trans_le (le_max_left _ _)
      rw [div_le_iff₀ hc,mul_comm S,← he]
      apply mul_le_mul _ h hx.le hc.le
      exact (mul_le_mul_of_nonneg_left (rpow_le_rpow hx.le h hg) hd.le).trans (le_max_right _ _)
    rcases le_total L x with h'|h'
    · have h1 : δ*L^g ≤ 1 := by
        apply le_of_mul_le_mul_right _ hp
        rw [one_mul]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow hp.le h' hg)
          hd.le) h' hp.le (by positivity)).trans he.le
      rw [min_eq_left h',max_eq_right hl,cells,max_eq_left h1,div_one,max_eq_right hl]
    have h1 : 1 ≤ δ*x^g := le_of_mul_le_mul_right (by rw [one_mul,he];exact h') hx
    rw [min_eq_right h',max_eq_right h,cells,max_eq_right h1,
      show L/(δ*x^g) = x from (div_eq_iff (by positivity)).mpr (by rw [mul_comm x,he]),
      max_eq_right h]
  have h1 : δ*L^g ≤ 1 :=
    (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hd) (by positivity)).trans zero_le_one
  simp only [precision,if_neg hd,cells,max_eq_left h1,div_one,max_eq_right hl]

end ModularTime.Gowdy.Typical
