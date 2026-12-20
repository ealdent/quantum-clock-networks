import Formal.ClockTickLimitNecessary

/-!
In a saturated perfectly separated list, the sum acts as the same diagonal operator on every reading. Coherence is possible only between equally populated labels.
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


def inverse (U : I → Mat Z) : Mat Z := Matrix.diagonal (fun x => (sumState U x x)⁻¹)
def block (U : I → Mat Z) (i : I) := inverse U * U i

theorem square (g : Apart U) (i : I) :
    sumState U * U i = U i * U i ∧ U i * sumState U = U i * U i := by
  rw [sumState,sum_mul,mul_sum]
  exact ⟨sum_eq_single_of_mem i (mem_univ _) fun j _ e => g j i e,
    sum_eq_single_of_mem i (mem_univ _) fun j _ e => g i j e.symm⟩

theorem common (g : Apart U) (b : sumState U = pinned (sumState U))
    (i : I) {x y : Z} (v : U i x y ≠ 0) : sumState U x x = sumState U y y := by
  have e := (square g i).1.trans (square g i).2.symm
  rw [b] at e
  have t := congrArg (fun A : Mat Z => A x y) e
  dsimp only [pinned] at t
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (U i x y)] at t
  exact mul_right_cancel₀ v t

theorem same_population (p : 0 < Fintype.card I) (h : Readings ρ U) (g : Apart U)
    (q : purity ρ ≤ (Fintype.card I:ℝ)*diagonalMass ρ)
    (i : I) {x y : Z} (v : U i x y ≠ 0) : ρ x x = ρ y y := by
  have r := common g (tight h g q) i v
  rw [diagonal h,diagonal h] at r
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr p.ne') r

theorem commute (g : Apart U) (b : sumState U = pinned (sumState U)) (i : I) :
    inverse U * U i = U i * inverse U := by
  ext x y : 1
  rw [inverse,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases e : U i x y = 0
  · rw [e,mul_zero,zero_mul]
  rw [common g b i e,mul_comm]

theorem symmetric (h : Readings ρ U) (g : Apart U) (b : sumState U = pinned (sumState U))
    (i : I) : (block U i).IsHermitian := by
  have r : (inverse U).IsHermitian := by
    ext x y
    by_cases v : x = y
    · subst y
      have u : conj (sumState U x x) = sumState U x x := (sum_hermitian h).apply _ _
      simp [inverse,u]
    simp [inverse,Matrix.diagonal_apply_ne _ v,Matrix.diagonal_apply_ne _ (Ne.symm v)]
  change (block U i).conjTranspose = _
  rw [block,Matrix.conjTranspose_mul,r.eq,(h.state i).positive.isHermitian.eq,commute g b]

end ClockNetwork.TickLimit
