import Formal.ClockExchangeLimitTicks

/-!
A positive sum of states has squared Hilbert–Schmidt norm at least its diagonal contribution. Equality means every off-diagonal entry is zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TickLimit
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open QuadraticLadder (diagonalMass)
open BinarySign (mat op)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {ρ σ : Mat Z} {U : I → Mat Z}
variable {A B : Mat Z} {H F : Z → ℝ} {s t : ℝ} {m d r : ℕ} {i j : I} {x y : Z}
variable {T : Operator Z} {M : I → Operator Z}


def pinned (A : Mat Z) := Matrix.diagonal (fun i => A i i)

theorem split (h : A.IsHermitian) :
    purity A = ∑ p : Z × Z, ExchangeLimit.mass A p := by
  simp only [purity,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Complex.re_sum,
    Fintype.sum_prod_type,ExchangeLimit.mass]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [show A y x = conj (A x y) from (h.apply y x).symm,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem least (h : A.IsHermitian) :
    diagonalMass A ≤ purity A ∧ (diagonalMass A = purity A ↔ A = pinned A) := by
  have u (p : Z × Z) (_ : p ∈ (univ : Finset (Z × Z))) :
      (if p.1 = p.2 then ExchangeLimit.mass A p else 0) ≤ ExchangeLimit.mass A p :=
    by split;exact le_rfl;exact sq_nonneg _
  rw [split h,ExchangeLimit.expand]
  refine ⟨sum_le_sum u,?_⟩
  rw [sum_eq_sum_iff_of_le u]
  constructor
  · intro g
    ext x y : 1
    by_cases b : x = y
    · subst y;simp [pinned]
    have e := g (x,y) (mem_univ _)
    simp only [if_neg b,ExchangeLimit.mass] at e
    rw [pinned,Matrix.diagonal_apply_ne _ b]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp e.symm)
  rintro e ⟨x,y⟩ _
  by_cases b : x = y
  · rw [if_pos b]
  have l : A x y = 0 := by
    calc
      _ = pinned A x y := congrArg (fun T : Mat Z => T x y) e
      _ = 0 := Matrix.diagonal_apply_ne _ b
  simp [ExchangeLimit.mass,b,l]

end ClockNetwork.TickLimit
