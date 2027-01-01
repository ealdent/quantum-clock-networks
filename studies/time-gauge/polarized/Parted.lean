import Offaxis

/- **Metrics on a circle that split.** This file has the splitting of `Least` with matrices. A constant change of the directions keeps it. -/
namespace Parted
open Least Offaxis
open Filter Topology MeasureTheory
open scoped ComplexConjugate Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The metric on the circle splits into a constant matrix `g` and an analytic matrix `Y` with the analytic inverse `X`. -/
structure Cut (M : ℝ → Matrix ι ι ℂ) (g : Matrix ι ι ℂ) (Y X : ℂ → Matrix ι ι ℂ) : Prop where
  splits : ∀ θ, M θ = (Y (rim θ))ᴴ * g * Y (rim θ)
  good : ∀ a b, Good fun z => Y z a b
  back : ∀ a b, Good fun z => X z a b
  start : Y 0 = 1
  start' : X 0 = 1
  inverse : ∀ θ, Y (rim θ) * X (rim θ) = 1

variable {M : ℝ → Matrix ι ι ℂ} {g : Matrix ι ι ℂ} {Y X : ℂ → Matrix ι ι ℂ}

theorem Cut.split (h : Cut M g Y X) : Split (fun θ a b => M θ a b) (fun a b => g a b) (fun z a b => Y z a b) fun z a b => X z a b where
  splits θ a b := by
    simp only [h.splits, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  good := h.good
  back := h.back
  start u := by simp [h.start, Matrix.one_apply]
  start' u := by simp [h.start', Matrix.one_apply]
  inverse θ u := by
    funext a
    have := congrFun (congrArg (fun A : Matrix ι ι ℂ => A *ᵥ u) (h.inverse θ)) a
    simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at this
    simpa [Matrix.mulVec, dotProduct] using this

omit [DecidableEq ι] in
/-- A product with constant matrices is analytic, if the matrix is. -/
theorem good_turn {F : ℂ → Matrix ι ι ℂ} (h : ∀ a b, Good fun z => F z a b) (A B : Matrix ι ι ℂ) (a b : ι) : Good fun z => (A * F z * B) a b := by
  simp only [Matrix.mul_apply]
  exact Good.sum fun d _ => (Good.sum fun c _ => (Good.const _).mul (h c d)).mul (Good.const _)

/-- **A change of the directions keeps the splitting**, if it keeps right angles and changes all lengths by one factor. -/
theorem Cut.turn (h : Cut M g Y X) {T S : Matrix ι ι ℂ} (one : T * S = 1) (one' : S * T = 1) {k : ℂ} (k0 : k ≠ 0) (hT : Tᴴ = k • S) : Cut (fun θ => T * M θ * S) (T * g * S) (fun z => T * Y z * S) fun z => T * X z * S := by
  have hS : Sᴴ = k⁻¹ • T := by
    have e : Tᴴ * Sᴴ = 1 := by rw [← Matrix.conjTranspose_mul, one', Matrix.conjTranspose_one]
    rw [hT, Matrix.smul_mul] at e
    calc Sᴴ = T * (S * Sᴴ) := by rw [← Matrix.mul_assoc, one, Matrix.one_mul]
      _ = k⁻¹ • (T * (k • (S * Sᴴ))) := by rw [Matrix.mul_smul, smul_smul, inv_mul_cancel₀ k0, one_smul]
      _ = _ := by rw [e, Matrix.mul_one]
  refine ⟨fun θ => ?_, good_turn h.good T S, good_turn h.back T S, by rw [h.start, Matrix.mul_one, one], by rw [h.start', Matrix.mul_one, one], fun θ => ?_⟩
  · rw [h.splits, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hT, hS]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ k0, one_smul]
    calc _ = T * ((Y (rim θ))ᴴ * g * Y (rim θ)) * S := rfl
      _ = T * (Y (rim θ))ᴴ * (S * T) * g * (S * T) * Y (rim θ) * S := by rw [one']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  · calc _ = T * Y (rim θ) * (S * T) * X (rim θ) * S := by simp only [Matrix.mul_assoc]
      _ = T * (Y (rim θ) * X (rim θ)) * S := by rw [one']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [h.inverse, Matrix.mul_one, one]

/-- The change from the circular directions to the old ones. -/
noncomputable def back : Matrix Bool Bool ℂ := fun a b => if a then (if b then -Complex.I else Complex.I) else 1
noncomputable def forth : Matrix Bool Bool ℂ := fun a b => if b then (if a then Complex.I / 2 else -(Complex.I / 2)) else 1 / 2

theorem back_forth : back * forth = 1 := by
  have := Complex.I_mul_I
  ext a b
  cases a <;> cases b <;> simp only [Matrix.mul_apply, Fintype.sum_bool, back, forth, Matrix.one_apply, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false]
  · ring
  · ring
  · ring
  · linear_combination -this

theorem forth_back : forth * back = 1 := by
  have := Complex.I_mul_I
  ext a b
  cases a <;> cases b <;> simp only [Matrix.mul_apply, Fintype.sum_bool, back, forth, Matrix.one_apply, if_true, Bool.false_eq_true, Bool.true_eq_false, if_false]
  · linear_combination -this / 2
  · linear_combination this / 2
  · linear_combination this / 2
  · linear_combination -this / 2

theorem back_star : backᴴ = (2 : ℂ) • forth := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.conjTranspose_apply, back, forth] <;> ring

/-- The matrix with the entries `c, η, conj η, c` in the circular directions. -/
theorem turned_entries (F : Matrix Bool Bool ℂ) (a b : Bool) : (back * F * forth) a b = match a, b with
    | false, false => 1 / 2 * (F false false + F false true + F true false + F true true)
    | false, true => Complex.I / 2 * (F false true + F true true - F false false - F true false)
    | true, false => Complex.I / 2 * (F false false + F false true - F true false - F true true)
    | true, true => 1 / 2 * (F false false + F true true - F false true - F true false) := by
  have := Complex.I_sq
  cases a <;> cases b <;> simp only [Matrix.mul_apply, Fintype.sum_bool, back, forth, if_true, Bool.false_eq_true, if_false]
  · ring
  · ring
  · ring
  · linear_combination -(1 / 2 : ℂ) * (F true true - F false true + F false false - F true false) * this

#print axioms Cut.split
#print axioms good_turn
#print axioms Cut.turn
#print axioms back_forth
#print axioms forth_back
#print axioms back_star
#print axioms turned_entries
end Parted
