import Formal.ClockLampLimitFive

/-!
The exact lamp probability is a squared five-term Fourier
amplitude. The free-energy origin contributes only a common
phase that disappears on taking the norm.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LampLimit
open Readout Resonance Register Offset Apparatus Grouped

open Spectrum HiddenBit Arithmetic
open scoped ComplexConjugate
open Stationary Storage Selection
variable {X : Type} [Fintype X] {F K P : Operator X} {e : ℝ}
variable (D : HiddenBit.Block F K P e) (B : Bands K levels) (s : SymmetricOp K)

include s

theorem projected (α β : ℂ) (a b t : ℝ) :
    P (flow B a b t (Density.desired D α β)) =
      (rotation (-b) t * pulse (amplitudes α β) (LampLimit.dial five a t)) •
        Density.startWord D := by
  simp only [Stationary.flow,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    pulse,mul_sum,Finset.sum_smul]
  symm
  refine Fintype.sum_of_injective idx2 injective _ _ ?_ ?_
  · intro j d
    rw [Density.points D B s,vanish D B s d,smul_zero,map_zero,smul_zero]
  intro i
  rw [coefficient D B s,mul_smul,mul_comm (amplitudes _ _ _),mul_smul,
    LampLimit.dial,neg_add,Density.add,mul_smul]
  rfl

theorem probability (p : Sharp P) (α β : ℂ) (a b t : ℝ) :
    mean P (flow B a b t (Density.desired D α β)) =
      Complex.normSq (pulse (amplitudes α β) (LampLimit.dial five a t)) := by
  rw [p.probability,projected D B s]
  have m (z : ℂ) : weight (z • Density.startWord D) = Complex.normSq z := by
    exact (weight_scale _ z).trans (by rw [Density.start_weight,mul_one])
  rw [m,Complex.normSq_mul,Complex.normSq_eq_norm_sq (rotation _ _),
    Density.mod_one,one_pow,one_mul]

def restrict {A : Type} [Fintype A] {a : ℝ} (R : FiniteDial.Rule levels a A) :
    FiniteDial.Rule five a A :=
  ⟨R.time,R.prob,R.positive,R.total,fun _ _ h => R.zero _ _ (injective.ne h)⟩

end ClockNetwork.LampLimit
