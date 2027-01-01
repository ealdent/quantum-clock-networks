import GowdyVolumeTwoMinEigen

/-! # No common kernel after admissible subtraction

The fixed and full spectral floors coincide. The two forms may be
subtracted by different admissible cuts. Positivity at the other time
is strict on every nonzero vector in the first kernel.
-/
noncomputable section
namespace ADM.Gowdy.VolumeTwoMin
open VolumeRotor VolumeMoving
open VolumeGraph (Lattice fixed square square_inner spacing spacing_pos)
open VolumeSubtract (Cut ground ground_lower)
open VolumeMin (modulus modulus_norm)
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

section CutForm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {B : VolumeProp.Model E}

private theorem zero_nonpos (d : Cut B) {t : ℝ} {x : E}
    (h : d.model.C t x = 0) : (⟪x,d.model.C t x⟫_ℂ).re ≤ 0 := by
  rw [h,inner_zero_right,Complex.zero_re]

theorem cut_min (d : Cut B) {t : ℝ} {x : E} (h : (⟪x,d.model.C t x⟫_ℂ).re ≤ 0) :
    (⟪x,B.C t x⟫_ℂ).re ≤ ground B t * ‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx]
  letI : Nontrivial E := ⟨x,0,hx⟩
  rw [d.form] at h
  exact (sub_nonpos.mp h).trans
    (mul_le_mul_of_nonneg_right (VolumeSubtract.maximal B d t) (sq_nonneg _))

end CutForm

variable {N m : ℕ} [NeZero N] [NeZero m] {δ η hbar : ℝ}
local notation "A" => lattice N m δ η hbar
local notation "w" => uniform (Config N m)

theorem to_full {t : ℝ} {x : fixed A}
    (h : (⟪x,(physical A).C t x⟫_ℂ).re ≤ ground (physical A) t * ‖x‖^2) :
    (⟪x.val,C A t x.val⟫_ℂ).re ≤ ground (model A) t * ‖x.val‖^2 := by
  rw [VolumeMin.moving_ground_eq,← physical_C]
  exact h

theorem physical_min (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0)
    {a b : ℝ} (hab : a ≠ b) {x : fixed A}
    (ha : (⟪x,(physical A).C a x⟫_ℂ).re ≤ ground (physical A) a * ‖x‖^2)
    (hb : (⟪x,(physical A).C b x⟫_ℂ).re ≤ ground (physical A) b * ‖x‖^2) : x = 0 :=
  Subtype.ext (full_min hN hm hη hh hab (to_full ha) (to_full hb))

theorem full_disjoint (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0)
    {a b : ℝ} (hab : a ≠ b) (d e : Cut (model A)) {x : Space N m}
    (ha : d.model.C a x = 0) (hb : e.model.C b x = 0) : x = 0 := by
  apply full_min (δ:=δ) hN hm hη hh hab
  · apply cut_min d
    rw [ha,inner_zero_right,Complex.zero_re]
  apply cut_min e
  rw [hb,inner_zero_right,Complex.zero_re]

theorem forms_disjoint (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0)
    {a b : ℝ} (hab : a ≠ b) (d e : Cut (physical A)) {x : fixed A}
    (ha : (⟪x,d.model.C a x⟫_ℂ).re ≤ 0) (hb : (⟪x,e.model.C b x⟫_ℂ).re ≤ 0) :
    x = 0 :=
  physical_min hN hm hη hh hab (cut_min d ha) (cut_min e hb)

theorem positive_other (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0)
    {a b : ℝ} (hab : a ≠ b) (d e : Cut (physical A)) {x : fixed A}
    (ha : d.model.C a x = 0) (hx : x ≠ 0) : 0 < (⟪x,e.model.C b x⟫_ℂ).re := by
  apply lt_of_not_ge
  exact fun hb => hx (forms_disjoint (δ:=δ) hN hm hη hh hab d e
    (zero_nonpos d ha) hb)

theorem disjoint (hN : 3 ≤ N) (hm : 3 ≤ m) (hη : η ≠ 0) (hh : hbar ≠ 0)
    {a b : ℝ} (hab : a ≠ b) (d : Cut (physical A)) {x : fixed A}
    (ha : d.model.C a x = 0) (hb : d.model.C b x = 0) : x = 0 :=
  forms_disjoint (δ:=δ) hN hm hη hh hab d d (zero_nonpos d ha) (zero_nonpos d hb)

#print axioms cut_min
#print axioms to_full
#print axioms physical_min
#print axioms full_disjoint
#print axioms forms_disjoint
#print axioms positive_other
#print axioms disjoint
end ADM.Gowdy.VolumeTwoMin
