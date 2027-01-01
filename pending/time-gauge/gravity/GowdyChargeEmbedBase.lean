import GowdyChargeBase

/-! # The signed charge sectors of one pair of travelling modes

The smaller occupation is the radial index. The signed difference of the
occupations is the charge. These are identities of formal coefficients. -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged
open Complex (I)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

/-- Place the radial sequence on the entire diagonal of charge m. -/
def embed (m : ℤ) (x : ℕ → ℂ) : Mode.Series := fun p =>
  if (p.1:ℤ) - p.2 = m then x (min p.1 p.2) else 0

theorem embed_apply (m : ℤ) (x : ℕ → ℂ) (j : ℕ) :
    embed m x (j + m.toNat, j + (-m).toNat) = x j := by
  change (if ((j + m.toNat : ℕ):ℤ) - (j + (-m).toNat : ℕ) = m
    then x (min (j + m.toNat) (j + (-m).toNat)) else 0) = _
  rw [if_pos (by omega), show min (j + m.toNat) (j + (-m).toNat) = j by omega]

theorem embed_off (m : ℤ) (x : ℕ → ℂ) {i j : ℕ} (h : (i:ℤ) - j ≠ m) :
    embed m x (i,j) = 0 := if_neg h

theorem embed_injective (m : ℤ) : Function.Injective (embed m) := by
  intro x y h
  funext j
  rw [← embed_apply m x j, ← embed_apply m y j, h]

theorem embed_zero (x : ℕ → ℂ) : embed 0 x = Mode.diagonal x := by
  funext ⟨i,j⟩
  by_cases h : i = j
  · subst j
    simpa only [Int.toNat_zero, neg_zero, Nat.add_zero, Mode.diagonal_apply] using
      (embed_apply 0 x i).trans (Mode.diagonal_apply x i).symm
  · rw [embed_off _ _ (by omega), Mode.diagonal_balanced _ i j h]

theorem embed_add (m : ℤ) (x y : ℕ → ℂ) :
    embed m (x + y) = embed m x + embed m y := by
  funext ⟨i,j⟩
  by_cases h : (i:ℤ) - j = m <;> simp [embed, h]

theorem embed_sub (m : ℤ) (x y : ℕ → ℂ) :
    embed m (x - y) = embed m x - embed m y := by
  funext ⟨i,j⟩
  by_cases h : (i:ℤ) - j = m <;> simp [embed, h]

theorem embed_smul (m : ℤ) (r : ℂ) (x : ℕ → ℂ) :
    embed m (r • x) = r • embed m x := by
  funext ⟨i,j⟩
  by_cases h : (i:ℤ) - j = m <;> simp [embed, h]

/-- Every coefficient on the chosen diagonal has translation charge m.
Conversely the eigenvalue equation forces all other coefficients to vanish. -/
theorem charge_iff (m : ℤ) (y : Mode.Series) :
    Mode.charge y = (m:ℂ) • y ↔ ∀ i j : ℕ, (i:ℤ) - j ≠ m → y (i,j) = 0 := by
  constructor
  · intro h i j hij
    have he := congrFun h (i,j)
    rw [Mode.charge_apply, Pi.smul_apply, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at he
    have hn : (i:ℂ) - j ≠ (m:ℂ) := by exact_mod_cast hij
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hn)
  · intro h
    funext ⟨i,j⟩
    rw [Mode.charge_apply, Pi.smul_apply, smul_eq_mul]
    by_cases he : (i:ℤ) - j = m
    · rw [show (i:ℂ) - j = (m:ℂ) by exact_mod_cast he]
    · rw [h i j he, mul_zero, mul_zero]

theorem charge_embed (m : ℤ) (x : ℕ → ℂ) :
    Mode.charge (embed m x) = (m:ℂ) • embed m x :=
  (charge_iff _ _).mpr (fun _ _ h => embed_off _ _ h)

/-- The range of the radial parametrization is exactly the full eigenspace. -/
theorem charge_iff_embed (m : ℤ) (y : Mode.Series) :
    Mode.charge y = (m:ℂ) • y ↔ ∃ x : ℕ → ℂ, y = embed m x := by
  constructor
  · intro h
    refine ⟨fun j => y (j + m.toNat, j + (-m).toNat), ?_⟩
    funext ⟨i,j⟩
    by_cases he : (i:ℤ) - j = m
    · simp only [embed, if_pos he]
      congr 2 <;> omega
    · rw [(charge_iff m y).mp h i j he, embed_off _ _ he]
  · rintro ⟨x,rfl⟩
    exact charge_embed _ _

/-- Total occupation is twice the radial index plus the charge magnitude. -/
theorem number_embed (m : ℤ) (x : ℕ → ℂ) :
    (Mode.Np + Mode.Nm) (embed m x) =
      embed m (fun j => ((2:ℂ) * j + (m.natAbs:ℂ)) * x j) := by
  funext ⟨i,j⟩
  rw [LinearMap.add_apply, Pi.add_apply, Mode.Np_apply, Mode.Nm_apply, ← add_mul]
  by_cases h : (i:ℤ) - j = m
  · have he : (i:ℂ) + j = (2:ℂ) * (min i j:ℕ) + m.natAbs := by
      exact_mod_cast (show i + j = 2 * min i j + m.natAbs by omega)
    simp only [embed, if_pos h, he]
  · rw [embed_off _ _ h, mul_zero, embed_off _ _ h]

private theorem roots {m : ℤ} {i j : ℕ} (h : (i:ℤ) - j = m) :
    Mode.root i * Mode.root j = link m.natAbs (min i j) := by
  by_cases hij : i ≤ j
  · rw [link, min_eq_left hij, show i + m.natAbs = j by omega]
  · rw [link, min_eq_right (by omega : j ≤ i), show j + m.natAbs = i by omega, mul_comm]

/-- The annihilation pair lowers the radial index by one. -/
theorem lower_embed (m : ℤ) (x : ℕ → ℂ) :
    (Mode.bp * Mode.bm) (embed m x) =
      embed m (fun j => link m.natAbs (j+1) * x (j+1)) := by
  funext ⟨i,j⟩
  rw [Module.End.mul_apply, Mode.bp_apply, Mode.bm_apply, ← mul_assoc]
  have he : ((i+1:ℕ):ℤ) - (j+1:ℕ) = (i:ℤ) - j := by omega
  by_cases h : (i:ℤ) - j = m
  · rw [roots (he.trans h)]
    simp only [embed, he, if_pos h, show min (i+1) (j+1) = min i j + 1 by omega]
  · rw [embed_off _ _ (he.symm ▸ h), mul_zero, embed_off _ _ h]

/-- The creation pair raises the radial index. At its lower boundary
one of the two square roots vanishes, for every signed charge. -/
theorem raise_embed (m : ℤ) (x : ℕ → ℂ) :
    (Mode.bpStar * Mode.bmStar) (embed m x) =
      embed m (fun j => link m.natAbs j * x (j-1)) := by
  funext ⟨i,j⟩
  rw [Module.End.mul_apply, Mode.bpStar_apply, Mode.bmStar_apply, ← mul_assoc]
  cases i with
  | zero => simp [embed, link, Mode.root_zero]
  | succ i =>
    cases j with
    | zero => simp [embed, link, Mode.root_zero]
    | succ j =>
      have he : (i.succ:ℤ) - j.succ = (i:ℤ) - j := by omega
      rw [Nat.succ_sub_one, Nat.succ_sub_one]
      by_cases h : (i:ℤ) - j = m
      · rw [roots (he.trans h)]
        simp only [embed, he, if_pos h, show min i.succ j.succ - 1 = min i j by omega]
      · rw [embed_off _ _ h, mul_zero, embed_off _ _ (by omega)]

#print axioms embed
#print axioms embed_apply
#print axioms embed_off
#print axioms embed_injective
#print axioms embed_zero
#print axioms embed_add
#print axioms embed_sub
#print axioms embed_smul
#print axioms charge_iff
#print axioms charge_embed
#print axioms charge_iff_embed
#print axioms number_embed
#print axioms lower_embed
#print axioms raise_embed

end ADM.Gowdy.VolumeUV.Charged
