import ClockFlow.CostRows
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! A basis-free test with a specified line and one static cost, solved
in the eigenbasis of a cost with spectrum 0,...,N-1. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset
open scoped ComplexConjugate

abbrev Op (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
variable {N : ℕ}

def comm (K X : Op N) := K*X-X*K

def Axis (K P X : Op N) (w : ℝ) :=
  0 < w ∧ X.IsHermitian ∧ X * P = P ∧ comm K (comm K X) = ((w:ℂ)^2) • X

def cost (N : ℕ) : Op N := diagonal fun i => (i.val:ℂ)
def flat (N : ℕ) : Op N := Matrix.of fun _ _ => (N:ℂ)⁻¹

theorem flat_test (p : 0 < N) (X : Op N) :
    X * flat N = flat N ↔ ∀ i, ∑ j, X i j = 1 := by
  have c : (N:ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr p.ne')
  constructor
  · intro h i
    have e := congrArg (fun M : Op N => M i ⟨0,p⟩) h
    simp only [mul_apply,flat,of_apply,← sum_mul] at e
    exact mul_right_cancel₀ c (e.trans (one_mul _).symm)
  intro h
  ext i j
  simp only [mul_apply,flat,of_apply,← sum_mul,h,one_mul]

theorem comm_cost (X : Op N) (i j : Fin N) :
    comm (cost N) X i j = ((i.val:ℂ)-j.val)*X i j := by
  rw [comm,cost,sub_apply,diagonal_mul,mul_diagonal]
  ring

theorem gap_test (X : Op N) (w : ℝ) :
    comm (cost N) (comm (cost N) X) = ((w:ℂ)^2) • X ↔
    ∀ i j, X i j ≠ 0 → (i.val:ℝ)+w=j.val ∨ (j.val:ℝ)+w=i.val := by
  constructor
  · intro h i j nz
    have e := congrArg (fun M : Op N => M i j) h
    simp only [comm_cost,smul_apply,smul_eq_mul,← mul_assoc,← pow_two] at e
    have z : ((i.val:ℝ)-j.val)^2=w^2 := Complex.ofReal_injective (by
      simpa only [Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_natCast] using
        mul_right_cancel₀ nz e)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp z with a|a
    · right; linarith
    left; linarith
  intro h
  ext i j
  simp only [comm_cost,smul_apply,smul_eq_mul,← mul_assoc,← pow_two]
  by_cases q : X i j = 0
  · simp [q]
  have z : ((i.val:ℝ)-j.val)^2=w^2 := by
    rcases h i j q with a|a
    · rw [show (i.val:ℝ)-j.val= -w by linarith,neg_sq]
    rw [show (i.val:ℝ)-j.val=w by linarith]
  have g := congrArg (Complex.ofReal) z
  simp only [Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_natCast] at g
  rw [g]

theorem quantized {X : Op N} {w : ℝ} (p : 0 < N) (h : Axis (cost N) (flat N) X w) :
    ∃ d : ℕ, w=d ∧ ∃ F : Pattern d N, F.x = X := by
  obtain ⟨q,s,e,z⟩ := h
  have row := (flat_test p X).mp e
  have gap := (gap_test X w).mp z
  obtain ⟨j,nz⟩ : ∃ j, X ⟨0,p⟩ j ≠ 0 := by
    by_contra! f
    have one := row ⟨0,p⟩
    simp [f] at one
  have r : w = j.val := by
    have k := gap ⟨0,p⟩ j nz
    simp only [Nat.cast_zero,zero_add] at k
    rcases k with a|a
    · exact a
    linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have d : 0 < j.val := by exact_mod_cast (r ▸ q : (0:ℝ)<j.val)
  refine ⟨j.val,r,⟨X,d,fun a b => (s.apply a b).symm,row,?_⟩,rfl⟩
  intro a b g
  have u := gap a b g
  rw [r] at u
  exact_mod_cast u

end ClockFlow.Rungs
