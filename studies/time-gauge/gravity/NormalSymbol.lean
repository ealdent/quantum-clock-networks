import NormalHalfSymbol
import NormalAct
import HJTilt

/-! # The minimum double-commutator test on any one pair of local densities -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

variable {D : Type*} [AddCommGroup D] [Module ℂ D]

/-- Only the values on the designated integral rays are relevant.
No algebra or positivity is required on all the other rays. -/
structure Labels (M : L → Op D) : Prop where
  unit : M 1 = 1
  same : ∀ a b : L, ∀ r : ℝ,
    (∀ z, region.calculus.value z a = r * region.calculus.value z b) →
      M a = (r:ℂ) • M b

def Principal (K : Op D) (M : L → Op D) (a b : L) : Prop :=
  move (move K (M a)) (M b) = (2:ℂ) • M (Γ a b)

variable {M : L → Op D} {K : Op D} {a b : L}

theorem Principal.rate (p : Principal K M a b) (l : Labels M) (r : ℝ) (c : L)
    (he : ∀ z, region.calculus.value z (Γ a b) = r * region.calculus.value z c) :
    move (move K (M a)) (M b) = (2*(r:ℂ)) • M c := by
  rw [p,l.same _ _ _ he,smul_smul]

theorem Principal.constant (p : Principal K M a b) (l : Labels M) (r : ℝ)
    (he : ∀ z, region.calculus.value z (Γ a b) = r) :
    move (move K (M a)) (M b) = (2*(r:ℂ)) • (1 : Op D) := by
  rw [← l.unit]
  apply p.rate l
  intro z
  rw [he]
  change _ = _ * avg (region.read z 1)
  rw [map_one,avg_one,mul_one]

theorem wave_labels : Labels mult := by
  constructor
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext z
    rw [mult_apply]
    change (avg (region.read z 1) : ℂ) * _ = x.val z
    rw [map_one,avg_one,Complex.ofReal_one,one_mul]
  · intro a b r h
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext z
    rw [LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
      mult_apply,h,mult_apply,Complex.ofReal_mul,mul_assoc]

theorem wave_principal (u : Interaction) (r : ℝ) (a b : L) :
    Principal (H u r 1) mult a b := by
  have h : move (mult (normal u r 1).U) (mult a) = 0 := by
    change Complex.I • br (mult (normal u r 1).U) (mult a) = 0
    rw [br_mult,smul_zero]
  have g (X Y : Op Wave) : move X Y = Complex.I • br X Y := rfl
  rw [Principal,H_base,add_move,h,add_zero,g (gravK 1) (mult a),smul_move,g,gravK_double,
    smul_smul,Complex.I_mul_I,smul_smul]
  norm_num [Γ]

#print axioms Principal.rate
#print axioms Principal.constant
#print axioms wave_labels
#print axioms wave_principal
end ADM.Quantum.NormalField
