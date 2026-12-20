import Formal.ClockExchangeReadCopies

/-!
A matrix element between swapped basis pairs loses all
dependence on the common origin. Its imaginary part
changes sign upon reversing the relative delay.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

def angle (F : Z → ℝ) (s : ℝ) (i j : Z) := (F i-F j)*s
def flux (F : Z → ℝ) (s : ℝ) (ρ : Mat Z) (i j : Z) :=
  sin (angle F s i j) * ‖ρ i j‖^2

omit [Fintype Z] in
theorem entry (F : Z → ℝ) (ρ : Mat Z) (t : ℝ) (i j : Z) :
    shifted F ρ t i j = ToneRead.spin (angle F t i j) * ρ i j := by
  rw [shifted,rotate,phase,phase,angle,sub_mul,sub_eq_add_neg,ToneRead.add,
    ToneRead.conj_spin,mul_right_comm]

omit [Fintype Z] in
theorem diagonal (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) (f : Bool) (i j : Z) :
    twins F ρ t s f (i,j) (i,j) = ρ i i * ρ j j := by
  simp [twins,entry,angle,ToneRead.spin,rotation]

open scoped ComplexOrder in
theorem exchange (F : Z → ℝ) (h : State ρ) (t s : ℝ) (f : Bool) (i j : Z) :
    twins F ρ t s f (j,i) (i,j) =
      ToneRead.spin (ToneRead.signed f (angle F s i j)) * (‖ρ i j‖^2:ℝ) := by
  have p : ρ j i = conj (ρ i j) := (h.positive.isHermitian.apply j i).symm
  have e : angle F t j i + angle F (t + ToneRead.signed f s) i j =
      ToneRead.signed f (angle F s i j) := by
    cases f <;> simp [ToneRead.signed,angle] <;> ring
  rw [twins,Matrix.kronecker_apply,entry,entry,mul_mul_mul_comm,← ToneRead.add,e,p,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]

theorem antisymmetric (F : Z → ℝ) (h : State ρ) (t s : ℝ) (i j : Z) :
    twins F ρ t s true (j,i) (i,j) - twins F ρ t s false (j,i) (i,j) =
      2*Complex.I*(flux F s ρ i j : ℂ) := by
  rw [exchange _ h,exchange _ h]
  apply Complex.ext <;> simp [ToneRead.signed,flux,Complex.mul_re,Complex.mul_im,
    -Complex.ofReal_sin,-Complex.ofReal_pow,
    (ToneRead.components _).1,(ToneRead.components _).2]
  ring

end ClockNetwork.ExchangeRead
