import ModularTime.AreaOrbitBalance

/-! A requested inverse risk is attainable on a band exactly when
one of two scalar tests passes. The speed term only enters the
second test. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Set
set_option maxHeartbeats 1300000
variable {S L δ g X Y : ℝ}

theorem step_le (hd : 0 ≤ δ) (hg : 0 ≤ g) (hx : 0 ≤ X) (hy : X ≤ Y) :
    cells δ g X ≤ cells δ g Y :=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left (rpow_le_rpow hx hy hg) hd)

theorem feasible (hs : 1 ≤ S) (hl : S ≤ L) (hd : 0 ≤ δ)
    (hg : 0 ≤ g) (hx : 1 ≤ X) :
    X ≤ precision S L δ g ↔ X ≤ S ∨ (X ≤ L ∧ δ*X^g*X ≤ L) := by
  let y := precision S L δ g
  have hy : S ≤ y := (precision_ranges hl).1
  have hY : 0 < y := zero_lt_one.trans_le (hs.trans hy)
  have hX : 0 < X := zero_lt_one.trans_le hx
  have hp : 0 < cells δ g y := zero_lt_one.trans_le (le_max_left _ _)
  have hb : max S (L / cells δ g y) = y := balance hs hl hg
  constructor
  · intro h
    rcases le_or_gt X S with h1|h1
    · exact Or.inl h1
    have hi : S < y := h1.trans_le h
    have hj : L / cells δ g y = y := by
      rcases max_choice S (L / cells δ g y) with e|e <;> rw [e] at hb
      · exact False.elim (hi.ne hb)
      exact hb
    refine Or.inr ⟨h.trans (precision_ranges hl).2,?_⟩
    have hz : cells δ g y*y = L := (mul_comm _ _).trans ((div_eq_iff hp.ne').mp hj).symm
    exact (mul_le_mul ((le_max_right _ _).trans (step_le hd hg hX.le h))
      h hX.le hp.le).trans hz.le
  rintro (h | ⟨h1,h2⟩)
  · exact h.trans hy
  by_contra! h
  have hj : cells δ g y*X ≤ L := by
    apply le_trans (mul_le_mul_of_nonneg_right (step_le hd hg hY.le h.le) hX.le)
    rw [cells,max_mul_of_nonneg _ _ hX.le,one_mul]
    exact max_le h1 h2
  have hx' : X ≤ L/cells δ g y := (le_div_iff₀ hp).mpr ((mul_comm X _).le.trans hj)
  exact not_le.mpr h (hx'.trans ((le_max_right _ _).trans_eq hb))

theorem mono_precision (hs : 1 ≤ S) (hl : S ≤ L) (hd : 0 ≤ δ) (hg : 0 ≤ g) :
    precision S L δ g ≤ precision S L δ 0 := by
  have hY : 1 ≤ precision S L δ g := hs.trans (precision_ranges hl).1
  rw [feasible hs hl hd le_rfl hY]
  rcases (feasible hs hl hd hg hY).mp le_rfl with h|⟨h1,h2⟩
  · exact Or.inl h
  exact Or.inr ⟨h1, (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hY hg) hd)
    (zero_le_one.trans hY)).trans h2⟩

end ModularTime.Gowdy.Typical
