import GowdyChargeIndexBase

/-! # Global translation reduction by integer profile and pair levels

At each harmonic the charge is the signed difference of occupations.
The remaining level counts paired quanta. The weighted sum of charges
is the full translation momentum, with cancellation between harmonics.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Charged

def chargeProfile (p : Pattern) : Profile :=
  p.mapRange (fun v => (v.1 : ℤ) - v.2) (by simp)

def pairLevels (p : Pattern) : Levels :=
  p.mapRange (fun v => min v.1 v.2) (by simp)

def occupations (m : Profile) (j : Levels) : Pattern :=
  Finsupp.zipWith (fun q r => (r + q.toNat, r + (-q).toNat)) (by simp) m j

@[simp]
theorem chargeProfile_apply (p : Pattern) (i : ℕ) :
    chargeProfile p i = ((p i).1 : ℤ) - (p i).2 := rfl

@[simp]
theorem pairLevels_apply (p : Pattern) (i : ℕ) :
    pairLevels p i = min (p i).1 (p i).2 := rfl

@[simp]
theorem occupations_apply (m : Profile) (j : Levels) (i : ℕ) :
    occupations m j i = (j i + (m i).toNat, j i + (-m i).toNat) := rfl

theorem total_cover (m : Profile) {S : Finset ℕ} (h : m.support ⊆ S) :
    total m = ∑ i ∈ S, ((i : ℤ) + 1) * m i := by
  apply Finset.sum_subset h
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, mul_zero]

theorem momentum_eq_total (p : Pattern) {S : Finset ℕ} (h : p.support ⊆ S) :
    Mode.momentum S p = (total (chargeProfile p) : ℝ) := by
  have hs : (chargeProfile p).support ⊆ p.support := Finsupp.support_mapRange
  rw [Mode.momentum, total_cover _ (hs.trans h)]
  simp only [chargeProfile_apply, Int.cast_sum, Int.cast_mul, Int.cast_add, Int.cast_one,
    Int.cast_sub, Int.cast_natCast]

theorem physical_momentum (p : Physical) {S : Finset ℕ} (h : p.val.support ⊆ S) :
    Mode.momentum S p.val = 0 := by
  rw [momentum_eq_total p.val h, ← momentum_eq_total p.val (Finset.Subset.refl _)]
  exact p.property

@[simp]
theorem occupations_recover (p : Pattern) :
    occupations (chargeProfile p) (pairLevels p) = p := by
  apply Finsupp.ext
  intro i
  rw [occupations_apply, chargeProfile_apply, pairLevels_apply]
  apply Prod.ext <;> simp only <;> omega

@[simp]
theorem occupations_charge (m : Profile) (j : Levels) :
    chargeProfile (occupations m j) = m := by
  apply Finsupp.ext
  intro i
  rw [chargeProfile_apply, occupations_apply]
  simp only
  omega

@[simp]
theorem occupations_levels (m : Profile) (j : Levels) :
    pairLevels (occupations m j) = j := by
  apply Finsupp.ext
  intro i
  rw [pairLevels_apply, occupations_apply]
  simp only
  omega

def decode : Physical ≃ Neutral × Levels where
  toFun p := (⟨chargeProfile p.val, by
    have hp := p.property
    rw [momentum_eq_total p.val (Finset.Subset.refl _)] at hp
    exact_mod_cast hp⟩, pairLevels p.val)
  invFun x := ⟨occupations x.1.val x.2, by
    rw [momentum_eq_total _ (Finset.Subset.refl _), occupations_charge, x.1.property,
      Int.cast_zero]⟩
  left_inv p := Subtype.ext (occupations_recover p.val)
  right_inv x := Prod.ext (Subtype.ext (occupations_charge x.1.val x.2))
    (occupations_levels x.1.val x.2)

@[simp]
theorem decode_profile (p : Physical) (i : ℕ) :
    (decode p).1.val i = ((p.val i).1 : ℤ) - (p.val i).2 := rfl

@[simp]
theorem decode_levels (p : Physical) (i : ℕ) :
    (decode p).2 i = min (p.val i).1 (p.val i).2 := rfl

@[simp]
theorem decode_symm_apply (m : Neutral) (j : Levels) (i : ℕ) :
    (decode.symm (m,j)).val i =
      (j i + (m.val i).toNat, j i + (-m.val i).toNat) := rfl

/-- Two excess positive quanta in the first mode cancel one negative
quantum in the second under the common translation. -/
def mixedNeutral : Neutral :=
  ⟨Finsupp.single 0 2 + Finsupp.single 1 (-1), by
    have hs : (Finsupp.single 0 2 + Finsupp.single 1 (-1) : Profile).support ⊆ {0, 1} := by
      apply Finsupp.support_add.trans
      rw [Finsupp.support_single_ne_zero _ (by norm_num),
        Finsupp.support_single_ne_zero _ (by norm_num)]
      intro i
      simp [or_comm]
    rw [total_cover _ hs]
    norm_num [Finsupp.single_apply]⟩

theorem mixedNeutral_apply (i : ℕ) :
    mixedNeutral.val i = if i = 0 then 2 else if i = 1 then -1 else 0 := by
  by_cases h : i = 0
  · subst i
    norm_num [mixedNeutral, Finsupp.single_apply]
  · by_cases h' : i = 1
    · subst i
      norm_num [mixedNeutral, Finsupp.single_apply]
    · simp [mixedNeutral, h, h']

theorem mixedNeutral_ne_zero : mixedNeutral.val ≠ 0 := by
  intro h
  have hh := mixedNeutral_apply 0
  norm_num [h] at hh

#print axioms chargeProfile
#print axioms pairLevels
#print axioms occupations
#print axioms chargeProfile_apply
#print axioms pairLevels_apply
#print axioms occupations_apply
#print axioms total_cover
#print axioms momentum_eq_total
#print axioms physical_momentum
#print axioms occupations_recover
#print axioms occupations_charge
#print axioms occupations_levels
#print axioms decode
#print axioms decode_profile
#print axioms decode_levels
#print axioms decode_symm_apply
#print axioms mixedNeutral
#print axioms mixedNeutral_apply
#print axioms mixedNeutral_ne_zero

end ADM.Gowdy.VolumeUV.Charged
