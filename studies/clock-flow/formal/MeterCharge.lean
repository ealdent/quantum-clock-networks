import ClockFlow.FluxRay
import Mathlib.Data.Fintype.Option

/-! A charge is a real label on a basis. Equality of input
and output charges is imposed on matrix entries without a clock. -/
noncomputable section
namespace ClockFlow.Meter
open Matrix Finset Flux
open scoped ComplexConjugate
variable {I J K : Type*} {e : I → ℝ} {f : J → ℝ} {g : K → ℝ}

def Across (e : I → ℝ) (f : J → ℝ) (U : Matrix J I ℂ) :=
  ∀ j i, U j i ≠ 0 → f j = e i

theorem Across.entry {U : Matrix J I ℂ} (a : Across e f U) {j : J} {i : I}
    (n : f j ≠ e i) : U j i = 0 := by
  by_contra t
  exact n (a j i t)

theorem Across.sub {U V : Matrix J I ℂ} (a : Across e f U) (b : Across e f V) :
    Across e f (U-V) := by
  intro j i h
  by_contra n
  exact h (by rw [sub_apply,a.entry n,b.entry n,sub_zero])

theorem Across.adjoint {U : Matrix J I ℂ} (a : Across e f U) : Across f e Uᴴ := by
  intro i j h
  by_contra n
  exact h (by rw [conjTranspose_apply,a.entry (Ne.symm n),star_zero])

theorem Across.one [DecidableEq I] (e : I → ℝ) : Across e e (1 : Obs I) := by
  intro j i h
  by_cases k : j=i
  · rw [k]
  exact False.elim (h (one_apply_ne k))

theorem Across.mul [Fintype J] {U : Matrix J I ℂ} {V : Matrix K J ℂ}
    (a : Across f g V) (b : Across e f U) : Across e g (V*U) := by
  intro k i h
  by_contra n
  apply h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro j _
  by_cases t : g k = f j
  · rw [b.entry (show f j ≠ e i from fun u => n (t.trans u)),mul_zero]
  rw [a.entry t,zero_mul]

def energy [DecidableEq I] (e : I → ℝ) := diagonal (fun i => (e i : ℂ))

theorem commute [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {U : Matrix J I ℂ} : Across e f U ↔ energy f * U = U * energy e := by
  constructor
  · intro h
    ext j i : 1
    rw [energy,energy,diagonal_mul,mul_diagonal]
    by_cases n : U j i = 0
    · simp [n]
    rw [h j i n,mul_comm]
  intro h j i n
  have t := congrArg (fun V : Matrix J I ℂ => V j i) h
  simp only [energy,diagonal_mul,mul_diagonal] at t
  rw [mul_comm (U j i)] at t
  exact Complex.ofReal_injective (mul_right_cancel₀ n t)

theorem silent [Fintype I] [DecidableEq I] (p : I → ℝ)
    {B C : Obs I} (h : Across e e B) (a : B.IsHermitian) (b : C.IsHermitian) (z : B*C=0) :
    flux (area p e) B C = 0 := by
  rw [trace_formula p e a b]
  have t : B * energy e = energy e * B := (commute.mp h).symm
  unfold energy at t
  rw [t,Matrix.mul_assoc _ B C,z,mul_zero,zero_mul,trace_zero,Complex.zero_im,mul_zero]

end ClockFlow.Meter
