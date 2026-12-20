import Formal.ClockTickLimitOperational

/-!
A level-by-level test can rule out a tick count allowed by the total purity. It applies even if the phase settings were chosen independently.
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


def row (ρ : Mat Z) (x : Z) := ∑ y, ‖ρ x y‖^2

theorem energy (h : A.IsHermitian) (x : Z) : row A x = ((A*A) x x).re := by
  rw [Matrix.mul_apply,Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [show A y x = conj (A x y) from (h.apply y x).symm,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem rows (h : Readings ρ U) (g : Apart U) (x : Z) :
    (Fintype.card I:ℝ)^2 * ‖ρ x x‖^2 ≤ ∑ i, row (U i) x := by
  have k : sumState U * sumState U = ∑ i, U i * U i := by
    conv_lhs => rhs;rw [sumState]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => (square g i).1
  have b : ‖sumState U x x‖^2 ≤ row (sumState U) x :=
    single_le_sum (f:=fun j => ‖sumState U x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ x)
  rw [energy (sum_hermitian h),k,Matrix.sum_apply,Complex.re_sum,diagonal h,norm_mul,
    Complex.norm_natCast,mul_pow] at b
  exact b.trans_eq (sum_congr rfl fun i _ => (energy (h.state i).positive.isHermitian x).symm)

theorem level (p : 0 < Fintype.card I) (h : State ρ)
    (z : I → Z → ℂ) (u : ∀ i, UnitPhases (z i))
    (g : Reads M (fun i => rotate (z i) ρ)) (x : Z) :
    (Fintype.card I:ℝ)*‖ρ x x‖^2 ≤ row ρ x := by
  have r := shift_list h z u
  have q := rows r (apart r g) x
  have e (i : I) : row (rotate (z i) ρ) x = row ρ x := by
    simp [row,rotate,show ∀ j, ‖z i j‖ = 1 from u i]
  simp only [e,sum_const,card_univ,nsmul_eq_mul,sq (Fintype.card I:ℝ),mul_assoc] at q
  exact le_of_mul_le_mul_left q (Nat.cast_pos.mpr p)

theorem pure (v : Z → ℂ) (a : weight v = 1) (x : Z) :
    row (ray v) x = ‖v x‖^2 := by
  have q : (∑ j, ‖v j‖^2) = 1 := by
    simpa only [weight,Complex.normSq_eq_norm_sq] using a
  simp [row,ray,Matrix.vecMulVec_apply,mul_pow,← mul_sum,q]

theorem population (p : 0 < Fintype.card I) (v : Z → ℂ) (a : weight v = 1)
    (z : I → Z → ℂ) (u : ∀ i, UnitPhases (z i))
    (g : Reads M (fun i => rotate (z i) (ray v))) (x : Z) :
    (Fintype.card I:ℝ)*‖v x‖^2 ≤ 1 := by
  have h : State (ray v) := ⟨ray_psd v,by rw [trace_ray,a,Complex.ofReal_one]⟩
  have e := level p h z u g x
  rw [pure v a] at e
  have w : ‖ray v x x‖ = ‖v x‖^2 := by simp [ray,Matrix.vecMulVec_apply,sq]
  rw [w,sq (‖v x‖^2),← mul_assoc] at e
  by_cases n : v x = 0
  · simp [n]
  exact le_of_mul_le_mul_right (e.trans_eq (one_mul _).symm)
    (pow_pos (norm_pos_iff.mpr n) 2)

end ClockNetwork.TickLimit
