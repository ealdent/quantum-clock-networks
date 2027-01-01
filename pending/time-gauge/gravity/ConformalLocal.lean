import ConformalLie
import ConformalMixed

/-! # Each polarization kills every ultralocal density

Only the restriction of ultralocality to conformal velocities is needed.
This weaker property permits, for instance, derivatives of the scalar.
-/
noncomputable section
namespace ADM.Quantum.Conformal
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000


def NoGrad (a : L) : Prop := ∀ f : L, Z f a = f * Z 1 a

theorem noGrad_of_ultralocal {a : L} (ha : Ultralocal a) : NoGrad a := by
  intro f
  apply region.extForm
  intro z
  have e : region.atPoint z (field f) =
      Contact.fieldMult J (region.read z f) (region.atPoint z (field 1)) := by
    rw [read_field,read_field,map_one]
    funext j
    rcases j with _ | ⟨i,k⟩
    · exact (mul_zero (region.read z f)).symm
    · change 2 * region.read z f * (g z).q i k = region.read z f * (2 * 1 * (g z).q i k)
      ring
  rw [read_Z,e,ha,map_mul,read_Z]

private theorem cancel_scale {A : Type} [CommRing A] (x y p q : A)
    (he : x - (p*q + y) = (0-p)*q) : x = y := by
  linear_combination he

theorem NoGrad.scale {a : L} (ha : NoGrad a) : NoGrad (Z 1 a) := by
  intro f
  have e := bracket f 1 a
  rw [ha f,Z_mul,ha (Z f 1 - Z 1 f),show Z f 1 = 0 from
    by simpa only [constR,map_one] using Z_const f 1] at e
  exact cancel_scale _ _ _ _ e

theorem NoGrad.polar_zero {a : L} (ha : NoGrad a) (f h : L) : polar f h a = 0 := by
  rw [polar,ha h,Z_mul,ha.scale f,ha.scale (f*h),ha (Z f h)]
  ring

theorem NoGrad.extract_zero {a : L} (ha : NoGrad a) : extract a = 0 := by
  rw [extract_eq,ha.polar_zero]

theorem NoGrad.mix_zero {a : L} (ha : NoGrad a) : mix a = 0 := by
  rw [mix_eq,ha.polar_zero]

theorem polar_ultralocal (f h : L) {a : L} (ha : Ultralocal a) : polar f h a = 0 :=
  (noGrad_of_ultralocal ha).polar_zero f h

theorem extract_ultralocal {a : L} (ha : Ultralocal a) : extract a = 0 :=
  (noGrad_of_ultralocal ha).extract_zero

theorem mix_ultralocal {a : L} (ha : Ultralocal a) : mix a = 0 :=
  (noGrad_of_ultralocal ha).mix_zero

#print axioms noGrad_of_ultralocal
#print axioms NoGrad.scale
#print axioms NoGrad.polar_zero
#print axioms polar_ultralocal
#print axioms extract_ultralocal
#print axioms mix_ultralocal
end ADM.Quantum.Conformal
