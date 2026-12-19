import Formal.ClockApparatusProduct

/-!
A finite ancillary reference may have any Hamiltonian,
energy coherence and size. The observed effect must result
from a joint test conserving total energy on every input.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open scoped ComplexConjugate
open Witness Selection

structure Reference (Y : Type) [Fintype Y] where
  law : Operator Y
  herm : SymmetricOp law
  state : Y → ℂ
  normalized : weight state = 1

namespace Reference
variable (r : Reference Y)
def center := mean r.law r.state
def variance := Witness.error r.law r.center r.state
theorem nonnegative : 0 ≤ r.variance := error_nn ..

theorem centered : dot r.state (miss r.law r.center r.state) = 0 := by
  rw [Witness.miss,dot_sub_r,dot_scale_r,dot_self,r.normalized,Complex.ofReal_one,mul_one,
    center,mean,Complex.re_eq_add_conj,dual,← r.herm]
  ring

def realizes (H M : Operator X) :=
  ∃ T : Operator (X × Y), Effect T ∧ Commute (joined H r.law) T ∧
    ∀ u, mean T (product u r.state) = mean M u

theorem penalty (H M : Operator X) (s : SymmetricOp H) (e : ℝ)
    (u v : X → ℂ) (a : weight u = 1) (b : weight v = 1) (z : dot u v = 0)
    {C : ℝ} (x : Witness.error H e u ≤ C) (y : Witness.error H e v ≤ C) (w : r.realizes H M) :
    (dot u (miss H e v)).re ^ 2 ≤
      2*(C+r.variance)*(1 - mean M u + mean M v) := by
  obtain ⟨T,h,k,f⟩ := w
  have j (p : X → ℂ) (hp : weight p = 1) (g : Witness.error H e p ≤ C) :
      Witness.error (joined H r.law) (e+r.center) (product p r.state) ≤ C+r.variance := by
    rw [centered_product _ _ _ _ _ _ hp r.normalized r.centered]
    exact add_le_add g le_rfl
  have l := limitation _ _ _ _ h (joined_sym H r.law s r.herm) k (j u a x) (j v b y)
  rw [orth_product _ _ _ _ _ _ _ r.normalized z,f,f,mass_product,a,r.normalized,one_mul] at l
  exact l

end Reference

end ClockNetwork.Apparatus
