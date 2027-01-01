import ModularTime.AreaBandPrice

/-! The least radius compatible with angular support all the way to b,
including the degenerate case when the two radii coincide. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def least (b c : ℝ) := (c-√(c^2-16*b^2))/2

def opt (b c d : ℝ) := max (2*d) (least b c)

variable {b c d x : ℝ}

theorem discriminant (hb : 0 < b) (hc : 4*b ≤ c) :
    0 ≤ c^2-16*b^2 := by
  nlinarith [pow_le_pow_left₀ (by positivity) hc 2]

theorem least_root (hb : 0 < b) (hc : 4*b ≤ c) :
    (least b c)^2-c*least b c+4*b^2=0 := by
  unfold least
  linarith only [sq_sqrt (discriminant hb hc)]

theorem least_pos (hb : 0 < b) (hc : 4*b ≤ c) : 0 < least b c := by
  have h₀ : 0 < c := by linarith only [hb,hc]
  have h₁ : √(c^2-16*b^2) < c :=
    (sqrt_lt' h₀).mpr (by nlinarith only [sq_pos_of_pos hb])
  exact half_pos (sub_pos.mpr h₁)

theorem least_le (hb : 0 < b) (hc : 4*b ≤ c) : least b c ≤ 2*b := by
  have ht : c-4*b ≤ √(c^2-16*b^2) := by
    apply le_sqrt_of_sq_le
    nlinarith only [mul_le_mul_of_nonneg_left hc hb.le]
  unfold least
  linarith only [ht]

theorem least_paid (hb : 0 < b) (hc : 4*b ≤ c) :
    price (least b c) b=c := by
  have hl := least_pos hb hc
  unfold price
  field_simp
  linarith only [least_root hb hc]

theorem least_necessary (hx : 0 < x) (he : price x b ≤ c) :
    least b c ≤ x := by
  unfold price at he
  field_simp at he
  have h : c-2*x ≤ √(c^2-16*b^2) := by
    apply le_sqrt_of_sq_le
    linarith only [he]
  unfold least
  linarith only [h]

theorem opt_bounds (hb : 0 < b) (hc : 4*b ≤ c) (hdb : d ≤ b) :
    0 < opt b c d ∧ opt b c d ≤ 2*b ∧ price (opt b c d) b ≤ c := by
  have hlo : least b c ≤ opt b c d := le_max_right _ _
  have hx := (least_pos hb hc).trans_le hlo
  have hi : opt b c d ≤ 2*b :=
    max_le (by linarith only [hdb]) (least_le hb hc)
  refine ⟨hx,hi,?_⟩
  have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo)
    (show opt b c d+least b c-c ≤ 0 by
      linarith only [hi,least_le hb hc,hc])
  unfold price
  field_simp
  linarith only [hh,least_root hb hc]

end ModularTime.Gowdy.HistoryReader.Spectral
