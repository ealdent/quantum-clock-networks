import ShapeSectorScale
import MellinClockBase
import OrderFamilyLeading

/-! # The linear matter excitation on the shape sector

The leading joint grades are (-3+12j, 1). The scalar energy offset is
fixed by the complex specialization of the shape exponent. -/
noncomputable section
namespace ADM.Quantum.Response.Order.Family
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1200000

local notation "v₀" => region.calculus.value

theorem excited_balance (B : Theory) :
    Complex.I * (rateH B.c:ℂ) * (((-3:ℤ):ℂ) + ((12:ℤ):ℂ) * Mellin.alpha B.m (rateH B.c)) / 3 =
      ((-B.m:ℝ):ℂ) := by
  have h : (rateH B.c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr B.speed
  rw [Mellin.alpha]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

def excited (B : Theory) : Sector B where
  start := -3
  step := 12
  α := Mellin.alpha B.m (rateH B.c)
  offset := -B.m
  balance := excited_balance B
  space := tower invariantRatio
  index := tower_family_index _ _
  scale := shape_sweep (-3)
  scalar := shape_spin
  normal := tower_family_op invariantRatio B
  spatial := tower_family_D invariantRatio
  kinetic := tower_family_scalarK invariantRatio

theorem excited_base (B : Theory) (j : ℕ) :
    (excited B).base j = 12*(j:ℤ)-3 := by
  change -3 + 12*(j:ℤ) = _
  ring

theorem excited_pure (B : Theory) (N : R) : Pure (excited B) 0 1 (insertion N) := by
  refine ⟨tower_insertions N, fun j => ?_⟩
  rw [excited_base,add_zero]
  exact insertion_joint N j

theorem excited_spatial (X : Vec R) : act (D X) (insertion 1) = 0 :=
  funext fun j => insertion_spatial j X

#print axioms excited_balance
#print axioms excited
#print axioms excited_pure
#print axioms excited_spatial

end ADM.Quantum.Response.Order.Family
