import ModularTime.AreaMarkCharge

/-! Single-radius representation of the spectral ceiling and the angular bound
from joint coherent coordinates. Commands here use the original price of AreaMarkCharge. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Spectral
open Real Set MeasureTheory Marks
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {b t x y z c h : ℝ}

theorem angular_bound (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z^2 ≤ x*y)
    (ht : 2*|t| ≤ |z|) :
    allowed x t ∧ price x t ≤ x+y ∧ 4*|t| ≤ x+y := by
  have h' := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,sq_abs,sq_abs] at h'
  have ha : allowed x t := by
    rcases hx.eq_or_lt with he|he
    · right
      refine ⟨he.symm,sq_eq_zero_iff.mp ?_⟩
      rw [← he,zero_mul] at hz
      linarith only [hz,h',sq_nonneg t]
    exact Or.inl he
  have hp : price x t ≤ x+y := by
    unfold price
    apply add_le_add le_rfl
    rcases hx.eq_or_lt with he|he
    · simpa [← he] using hy
    rw [div_le_iff₀ he]
    linarith only [hz,h']
  exact ⟨ha,hp,(price_abs ha).trans hp⟩

theorem common_radius (hb : 0 ≤ b) :
    |t| ≤ b ↔ allowed (2*b) t ∧ price (2*b) t ≤ 4*b := by
  constructor
  · intro h
    rcases hb.eq_or_lt with he|he
    · subst b
      have ht := abs_nonpos_iff.mp h
      simp [ht,allowed,price]
    refine ⟨Or.inl (by positivity),?_⟩
    have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at ht
    unfold price
    field_simp
    linarith only [ht]
  rintro ⟨ha,hp⟩
  linarith only [hp,price_abs ha]

theorem equality_radius (hb : 0 ≤ b) (ha : 0 < x) (hc : 0 ≤ c)
    (he : price x b+c ≤ 4*b) : x=2*b ∧ c=0 := by
  have hp := price_abs (a := x) (t := b) (.inl ha)
  rw [abs_of_nonneg hb] at hp
  have he' : price x b = 4*b := by linarith only [hp,hc,he]
  refine ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ?_),by linarith only [hp,hc,he]⟩
  unfold price at he'
  field_simp at he'
  linarith only [he']

theorem cutoff_iff (hc : 0 ≤ c) (ht : |t| ≤ π) :
    (∃ x, allowed x t ∧ price x t ≤ c) ↔ |t| ≤ min π (c/4) := by
  constructor
  · rintro ⟨x,hx,hp⟩
    exact le_min ht (by linarith only [price_abs hx,hp])
  intro h
  obtain ⟨ha,hp⟩ := (common_radius (by positivity : 0 ≤ min π (c/4))).mp h
  exact ⟨_,ha,by linarith only [hp,min_le_right π (c/4)]⟩

end ModularTime.Gowdy.HistoryReader.Spectral
