import RetardedLocal

/-! # The double smearing difference

It kills all coefficients depending only on the product of the two
densities and all terms with just one spatial derivative of a density.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


def pol (a b f g : R) (Y : R → R → L) : L :=
  Y (a*f) (b*g) + Y (b*f) (a*g) - Y (a*b*f) g - Y f (a*b*g)

variable (a b f g : R)

theorem pol_swap (Y : R → R → L) :
    pol a b f g (fun x y => Y y x) = pol a b g f Y := by
  unfold pol
  ring

theorem pol_add (Y Y' : R → R → L) :
    pol a b f g (fun x y => Y x y + Y' x y) = pol a b f g Y + pol a b f g Y' := by
  unfold pol
  ring

theorem pol_sub (Y Y' : R → R → L) :
    pol a b f g (fun x y => Y x y - Y' x y) = pol a b f g Y - pol a b f g Y' := by
  unfold pol
  ring

theorem pol_mul (p : L) (Y : R → R → L) :
    pol a b f g (fun x y => p * Y x y) = p * pol a b f g Y := by
  unfold pol
  ring

theorem pol_joint (Y : R → L) : pol a b f g (fun x y => Y (x*y)) = 0 := by
  simp only [pol]
  rw [show a*f*(b*g) = a*b*f*g by ring,show b*f*(a*g) = a*b*f*g by ring,
    show f*(a*b*g) = a*b*f*g by ring]
  ring

theorem pol_B (p r : L) :
    pol a b f g (fun x y => B (c x * p) (c y * r)) =
      2 * c f * c g * p * r * B (c a) (c b) := by
  simp only [pol,c_mul,B_mul_r,B_symm]
  ring

theorem pol_B_first (p r : L) :
    pol a b f g (fun x y => c x * B (c y * p) r) = 0 := by
  simp only [pol,c_mul,B_mul_l]
  ring

theorem pol_B_second (p r : L) :
    pol a b f g (fun x y => c y * B (c x * p) r) = 0 := by
  rw [pol_swap a b f g (fun x y => c x * B (c y * p) r),pol_B_first]

theorem pol_lap (p : L) :
    pol a b f g (fun x y => c x * lap (c y * p)) =
      -(2 * c f * c g * p * B (c a) (c b)) := by
  simp only [pol,c_mul,lap_mul,B_mul_r,B_symm]
  ring

theorem pol_lap_swap (p : L) :
    pol a b f g (fun x y => c y * lap (c x * p)) =
      -(2 * c f * c g * p * B (c a) (c b)) := by
  rw [pol_swap a b f g (fun x y => c x * lap (c y * p)), pol_lap]
  ring

#print axioms pol_B
#print axioms pol_lap
#print axioms pol_B_second
#print axioms pol_joint
end ADM.Quantum.Retarded
