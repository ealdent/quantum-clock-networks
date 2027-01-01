import ADMIntrinsic

/-! # Integrated atoms and the pure kinetic generator

All operators act on the existing complex vector space of polynomial
functions of the metric and scalar. The constant function belongs to
this space. Multiplication here is by an integrated real expression.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 780000

def seed : Wave := Positivity.unit region.calculus.value
def atom (a : L) : Wave := Positivity.atom region.calculus.value a
def mult (a : L) : Module.End ℂ Wave := Positivity.mult region.calculus.value a
def br (A B : Module.End ℂ Wave) := A * B - B * A
def gravK (N : R) : Module.End ℂ Wave :=
  Calculus.H region.locality (region.normal (kernel N) 0)

variable (N : R) (X : Vec R) (c : ℝ) (a b : L) (ψ : Wave) (z : Q)

theorem br_apply (A B : Module.End ℂ Wave) (p : Wave) : br A B p = A (B p) - B (A p) := rfl
theorem seed_apply : seed.val z = 1 := Positivity.unit_apply _ _
theorem atom_apply : (atom a).val z = (region.calculus.value z a : ℂ) :=
  Positivity.atom_apply _ _ _
theorem mult_apply : (mult a ψ).val z = (region.calculus.value z a : ℂ) * ψ.val z :=
  Positivity.mult_apply _ _ _ _
theorem mult_seed : mult a seed = atom a := Positivity.mult_unit _ _

theorem value_zero : region.calculus.value z 0 = 0 := by
  change avg (region.read z 0) = 0
  rw [map_zero, map_zero]

theorem value_add : region.calculus.value z (a+b) =
    region.calculus.value z a + region.calculus.value z b := by
  change avg (region.read z (a+b)) = avg (region.read z a) + avg (region.read z b)
  rw [map_add, map_add]

theorem value_smul : region.calculus.value z (c • a) = c * region.calculus.value z a := by
  change avg (region.read z (c • a)) = c * avg (region.read z a)
  rw [map_smul, map_smul, smul_eq_mul]

theorem atom_zero : atom 0 = 0 := by
  apply Subtype.ext
  funext q
  change (atom 0).val q = 0
  rw [atom_apply, value_zero, Complex.ofReal_zero]

theorem atom_add : atom (a+b) = atom a + atom b := by
  apply Subtype.ext
  funext q
  rw [Submodule.coe_add, Pi.add_apply, atom_apply, atom_apply, atom_apply, value_add,
    Complex.ofReal_add]

theorem atom_smul : atom (c • a) = c • atom a := by
  apply Subtype.ext
  funext q
  rw [Submodule.coe_smul_of_tower, Pi.smul_apply, atom_apply, atom_apply, value_smul,
    Complex.ofReal_mul, Complex.real_smul]

def atomLinear : L →ₗ[ℝ] Wave where
  toFun := atom
  map_add' := atom_add
  map_smul' := atom_smul

theorem mult_zero : mult 0 = 0 := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext q
  change (mult 0 p).val q = 0
  rw [mult_apply, value_zero, Complex.ofReal_zero, zero_mul]

theorem mult_add : mult (a+b) = mult a + mult b := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext q
  rw [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply, mult_apply, mult_apply, mult_apply,
    value_add, Complex.ofReal_add, add_mul]

theorem mult_smul : mult (c • a) = c • mult a := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext q
  rw [LinearMap.smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, mult_apply, mult_apply,
    value_smul, Complex.ofReal_mul, Complex.real_smul, mul_assoc]

def multLinear : L →ₗ[ℝ] Module.End ℂ Wave where
  toFun := mult
  map_add' := mult_add
  map_smul' := mult_smul

theorem mult_comm : mult a * mult b = mult b * mult a := by
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext q
  rw [Module.End.mul_apply, Module.End.mul_apply, mult_apply, mult_apply, mult_apply, mult_apply,
    mul_left_comm]

theorem gravK_seed : gravK N seed = 0 := by
  apply Subtype.ext
  funext q
  rw [gravK, seed, Positivity.unit, Calculus.H_wave]
  change Domain.amp _ _ _ q = 0
  simp [Domain.amp, value_zero]

theorem gravK_atom : gravK N (atom a) = 0 := by
  apply Subtype.ext
  funext q
  rw [gravK, atom, Positivity.atom, Calculus.H_wave]
  change Domain.amp _ _ _ q = 0
  simp [Domain.amp, value_zero]

theorem D_seed : D X seed = 0 := by
  apply Subtype.ext
  funext q
  rw [D, seed, Positivity.unit, Calculus.D_wave]
  change -Complex.I * Domain.amp _ _ _ q = 0
  simp [Domain.amp]

#print axioms atomLinear
#print axioms multLinear
#print axioms mult_comm
#print axioms gravK_seed
#print axioms gravK_atom
#print axioms D_seed
end ADM.Quantum.HJ
