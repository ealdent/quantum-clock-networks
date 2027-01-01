import GowdyVolumeUVSum
import GowdyProductSlot

/-! # A unitary excitation at a single oscillator

The local operator exchanges exactly the first two number states
and fixes all other coordinates.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

private def flipLevels (x : Oscillator) : Oscillator :=
  ⟨fun j => x (Equiv.swap 0 1 j), by
    apply memℓp_gen
    exact (Memℓp.summable (by norm_num) (lp.memℓp x)).comp_injective (Equiv.swap 0 1).injective⟩

private theorem flipLevels_self (x : Oscillator) : flipLevels (flipLevels x) = x := by
  apply lp.ext
  funext j
  change x (Equiv.swap 0 1 (Equiv.swap 0 1 j)) = _
  rw [Equiv.swap_apply_self]

def R : Product.Op Oscillator where
  toFun := flipLevels
  invFun := flipLevels
  left_inv := flipLevels_self
  right_inv := flipLevels_self
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖flipLevels x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [oscillator_norm_sq, oscillator_norm_sq]
    exact (Equiv.swap 0 1).tsum_eq (fun j => ‖x j‖^2)

theorem R_apply (x : Oscillator) (j : ℕ) : R x j = x (Equiv.swap 0 1 j) := rfl

theorem R_zero : R (ket 0) = ket 1 := by
  apply lp.ext
  funext j
  have he : Equiv.swap (0:ℕ) 1 j = 0 ↔ j = 1 := by
    rw [Equiv.apply_eq_iff_eq_symm_apply]
    simp
  simp only [R_apply, ket_apply, he]

theorem R_self (x : Oscillator) : R (R x) = x := flipLevels_self x

theorem R_one : R (ket 1) = ket 0 := by rw [← R_zero, R_self]

def excite (n : ℕ) : Product.Op Radiation := Product.site ground n R

theorem excite_apply (n : ℕ) :
    excite n Ω = Product.slot (Product.reference ground) n (ket 1) := by
  have he : Product.slot (Product.reference ground) n (ket 0) = Ω :=
    Product.slot_self (Product.reference ground) n
  rw [excite, ← he, Product.site_slot, R_zero]

theorem excite_norm (n : ℕ) : ‖excite n Ω‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, vacuum_unit]

#print axioms R
#print axioms R_apply
#print axioms R_zero
#print axioms R_self
#print axioms R_one
#print axioms excite
#print axioms excite_apply
#print axioms excite_norm

end ADM.Gowdy.VolumeUV
