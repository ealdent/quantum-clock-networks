import TorusShearLiftBracket

/-! # An exact shear momentum from one ordinary normal on the polynomial wave domain -/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

def shiftA (A : Tensor R) := region.shift (prescribed A)
def flux (a : L) := region.shift (X a)

theorem shiftA_X (A : Tensor R) (z : Q) :
    (shiftA A).X z = pack (A,0) := fixed_at z A

theorem shiftA_dX (A : Tensor R) (z : Q) (v : Fields J) :
    (shiftA A).dX z v = 0 :=
  funext fun j => region.velocity_const z v (pack (A,0) j)

theorem shiftA_value (A : Tensor R) (z : Q) (a : L) :
    region.calculus.value z ((shiftA A).S a) = avg (region.velocity z a (pack (A,0))) := by
  rw [(shiftA A).value,shiftA_X,region.euler]
  rfl

theorem flux_X (a : L) (z : Q) : (flux a).X z = step a z := X_at z a

section Abstract
variable {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- H and both momenta are in action units with ℏ = 1. -/
def rate (K F : Op D) := (1/2:ℂ) • move K F

def generate (K F B C : Op D) :=
  (4/7:ℂ) • (move (rate K F) (rate K B) - (3:ℂ) • rate K C)
end Abstract

def momentum (u : Interaction) (Λ : ℝ) (A : Tensor R) :=
  generate (H u Λ 1) (mult squareDensity) (mult (inverse A)) (mult (density A))

theorem rate_wave (u : Interaction) (Λ : ℝ) (a : L) :
    rate (H u Λ 1) (mult a) = Calculus.D (flux a) := by
  rw [rate,flux_derivative a (flux a) (flux_X a) u Λ]
  module

theorem D_combo (s t u : region.calculus.Shift) (r k : ℝ)
    (h : ∀ z, s.X z = r • t.X z + k • u.X z) :
    Calculus.D s = (r:ℂ) • Calculus.D t + (k:ℂ) • Calculus.D u := by
  apply LinearMap.ext
  intro p
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  apply Subtype.ext
  funext z
  have e (q : Poly L) : Poly.ev (region.calculus.value z) (Poly.delta s.S q) =
      r * Poly.ev (region.calculus.value z) (Poly.delta t.S q) +
        k * Poly.ev (region.calculus.value z) (Poly.delta u.S q) := by
    rw [region.calculus.delta_value z _ _ (s.value z),
      region.calculus.delta_value z _ _ (t.value z),region.calculus.delta_value z _ _ (u.value z),
      h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,Calculus.D_wave,
    Calculus.D_wave,Calculus.D_wave]
  change -Complex.I * Domain.amp _ _ _ z =
    r * (-Complex.I * Domain.amp _ _ _ z) + k * (-Complex.I * Domain.amp _ _ _ z)
  simp only [Domain.amp,e,Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem flux_bracket (hA : ADM.Sym A) :
    move (Calculus.D (flux squareDensity)) (Calculus.D (flux (inverse A))) =
      (3:ℂ) • Calculus.D (flux (density A)) + (7/4:ℂ) • Calculus.D (shiftA A) := by
  let t := region.shift (fun j => (3:ℝ) • X (density A) j + (7/4:ℝ) • prescribed A j)
  have e (z : Q) : t.X z = (3:ℝ) • (flux (density A)).X z + (7/4:ℝ) • (shiftA A).X z := by
    funext j
    exact (map_add (region.read z) _ _).trans (congrArg₂ (· + ·)
      (map_smul (region.read z) (3:ℝ) (X (density A) j))
      (map_smul (region.read z) (7/4:ℝ) (prescribed A j)))
  have b (z : Q) : (flux (inverse A)).dX z ((flux squareDensity).X z) -
      (flux squareDensity).dX z ((flux (inverse A)).X z) = t.X z := by
    rw [e,flux_X,flux_X,flux_X,shiftA_X]
    exact field_bracket z hA
  rw [move_swap,move,Calculus.DD _ _ t b,smul_smul,Complex.I_mul_I,D_combo _ _ _ _ _ e]
  push_cast
  module

/-- No restriction on the potential, cosmological constant or base metric. -/
theorem momentum_eq (u : Interaction) (Λ : ℝ) (hA : ADM.Sym A) :
    momentum u Λ A = Calculus.D (shiftA A) := by
  rw [momentum,generate,rate_wave,rate_wave,rate_wave,flux_bracket hA]
  module

theorem momentum_read (u : Interaction) (Λ : ℝ) (hA : ADM.Sym A) (a : L) :
    move (momentum u Λ A) (mult a) = mult ((shiftA A).S a) := by
  rw [momentum_eq u Λ hA,shift_read]

theorem momentum_commute (u : Interaction) (Λ : ℝ) (hA : ADM.Sym A) (hB : ADM.Sym B) :
    move (momentum u Λ A) (momentum u Λ B) = 0 := by
  let t := region.shift (fun _ => 0)
  have e (z : Q) : t.X z = (0:ℝ) • (shiftA A).X z := by
    rw [zero_smul]
    exact funext fun _ => map_zero (region.read z)
  have b (z : Q) : (shiftA A).dX z ((shiftA B).X z) -
      (shiftA B).dX z ((shiftA A).X z) = t.X z := by
    rw [e,zero_smul,shiftA_dX,shiftA_dX,sub_zero]
  rw [momentum_eq u Λ hA,momentum_eq u Λ hB,move,Calculus.DD _ _ t b,shift_scale _ _ _ e,
    Complex.ofReal_zero,zero_smul,smul_zero,smul_zero]

#print axioms shiftA_value
#print axioms flux_bracket
#print axioms momentum_eq
#print axioms momentum_read
#print axioms momentum_commute

end ADM.Quantum.ShearLift
