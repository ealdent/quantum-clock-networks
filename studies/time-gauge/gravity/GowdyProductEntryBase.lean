import GowdyProductSlot
import GowdyProductLocal

/-! # A single-site matrix unit on the completed product

Polarization of the local reflections gives the bounded operator without
choosing a basis or assuming that the one-site space is separable.
-/
noncomputable section
namespace ADM.Gowdy.Product
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def diagonalEntry (h : Vacuum H) (n : ℕ) (v : H) : Space h →L[ℂ] Space h :=
  ((‖v‖:ℂ)^2 / 2) • ((site h n (mirror v)).toLinearIsometry.toContinuousLinearMap + 1)

private theorem diagonal_slot (h : Vacuum H) (n : ℕ) (v : H) (f : Word h) (x : H) :
    diagonalEntry h n v (slot f n x) = ⟪v,x⟫_ℂ • slot f n v := by
  change ((‖v‖:ℂ)^2 / 2) • (site h n (mirror v) (slot f n x) + slot f n x) = _
  by_cases hv : v = 0
  · simp [hv]
  have hn : (‖v‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  rw [site_slot,← map_add,mirror,Submodule.reflection_singleton_apply,sub_add_cancel,
    two_smul,← two_smul ℂ,smul_smul,map_smul,smul_smul]
  congr 1
  field_simp
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hn)

/-- The rank-one operator `|v⟩⟨w|` acting in slot `n` and the identity elsewhere. -/
def entry (h : Vacuum H) (n : ℕ) (v w : H) : Space h →L[ℂ] Space h :=
  (4:ℂ)⁻¹ • ((diagonalEntry h n (v+w) - diagonalEntry h n (v-w)) +
    Complex.I • (diagonalEntry h n (v + Complex.I • w) -
      diagonalEntry h n (v - Complex.I • w)))

theorem entry_slot (h : Vacuum H) (n : ℕ) (v w : H) (f : Word h) (x : H) :
    entry h n v w (slot f n x) = ⟪w,x⟫_ℂ • slot f n v := by
  simp only [entry,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,diagonal_slot]
  apply ext_inner_left ℂ
  intro y
  simp only [map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_smul_left,
    inner_add_right,inner_sub_right,inner_smul_right,Complex.conj_I]
  linear_combination ((⟪v,x⟫_ℂ * ⟪y,slot f n w⟫_ℂ -
    ⟪w,x⟫_ℂ * ⟪y,slot f n v⟫_ℂ) / 2) * Complex.I_sq

theorem entry_ket (h : Vacuum H) (n : ℕ) (v w : H) (f : Word h) :
    entry h n v w (ket f) = ⟪w,f.val n⟫_ℂ • slot f n v := by
  rw [← slot_self f n,entry_slot]

#print axioms entry
#print axioms entry_slot
#print axioms entry_ket

end ADM.Gowdy.Product
