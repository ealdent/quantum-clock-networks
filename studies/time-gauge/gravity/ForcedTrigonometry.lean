import ForcedPrincipal
import ForcedOrder

/-! # Polarization with two circular profiles per direction

Summing sine and cosine removes second powers of the lapses. For
two directions the only weights needed are products of their first
harmonics, constants included. -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ Weight Algebraic
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1050000

def Harmonic (i : I) (f : R) := f = 1 ∨ f = sn i ∨ f = cs i

theorem harmonic_bound {i : I} {f : R} (h : Harmonic i f) (x : Point) :
    (eval x f)^2 ≤ 1 := by
  have e := congrArg (eval x) (circle i)
  simp only [map_add,map_pow,map_one] at e
  rcases h with rfl | rfl | rfl
  · rw [map_one,one_pow]
  · linarith [sq_nonneg (eval x (cs i))]
  · linarith [sq_nonneg (eval x (sn i))]

def Window (i j : I) (N : R) :=
  N = 1 ∨ ∃ f g : R, Harmonic i f ∧ Harmonic j g ∧ f*g ≠ 1 ∧ N = 1+1+f*g

theorem window_positive {i j : I} {N : R} (h : Window i j N) : Forward N := by
  intro x
  rcases h with rfl | ⟨f,g,hf,hg,_,rfl⟩
  · rw [map_one]
    exact one_pos
  rw [map_add,map_add,map_one,map_mul]
  nlinarith [harmonic_bound hf x,harmonic_bound hg x,sq_nonneg (eval x f + eval x g)]

variable (u : Interaction) (Λ : ℝ) (z : Q)

theorem mom_add (a b : R) :
    potMom u Λ z (a+b) = potMom u Λ z a + potMom u Λ z b := by
  have e : potentialDensity u Λ (a+b) = potentialDensity u Λ a + potentialDensity u Λ b := by
    rw [potentialDensity,potentialDensity,potentialDensity,map_add,add_mul]
  have d (f : R) : potMom u Λ z f =
      unpackLinear (momentumAt z (ofLabel (potentialDensity u Λ f))) := by
    rw [momentumAt_label]
    rfl
  rw [d,d,d,e,map_add,map_add,map_add]

abbrev Covectors := Q → Symbol.Field R

def finger (f : R) : Covectors := fun q => f • potMom u Λ q f

def diagonal (i : I) : Covectors :=
  (finger u Λ 1 - finger u Λ (sn i) - finger u Λ (cs i)) +
  (finger u Λ 1 - finger u Λ (sn i) - finger u Λ (cs i))

theorem diagonal_eq (i : I) :
    diagonal u Λ i z = axis_principal (g z) i 1 := by
  have e : sn i * sn i + cs i * cs i = 1 := by
    simpa only [pow_two] using circle i
  have s := mom_add u Λ z (sn i * sn i) (cs i * cs i)
  rw [e] at s
  have t := congrArg (fun x : R => x • potMom u Λ z 1) e
  dsimp only at t
  rw [add_smul,one_smul] at t
  rw [axis_principal,← diff2_potMom u Λ z,← diff2_potMom u Λ z]
  simp only [diagonal,finger,Pi.add_apply,Pi.sub_apply,one_smul,diff2,mul_one]
  nth_rw 1 [s]
  nth_rw 1 [← t]
  abel

#print axioms harmonic_bound
#print axioms window_positive
#print axioms mom_add
#print axioms diagonal_eq
end ADM.Quantum.Forced
