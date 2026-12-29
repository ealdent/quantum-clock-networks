import SignalInfo.GMT.Gibbs

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

/-- The trace of a power can be rotated without any invertibility assumption. -/
theorem traceSwapPow (X Y : CMat E) (k : ℕ) :
    ((X * Y)^k).trace = ((Y * X)^k).trace := by
  cases k with
  | zero => simp
  | succ n =>
    rw [pow_succ,← Matrix.mul_assoc,mul_pow_mul,trace_mul_cycle,pow_succ']

/-- Squared Hilbert--Schmidt norm, used without taking square roots. -/
def hsSquare (X : CMat E) : ℝ := (Xᴴ * X).trace.re

omit [DecidableEq E] in
theorem hsSquareNonneg (X : CMat E) : 0 ≤ hsSquare X :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

omit [DecidableEq E] in
theorem hsSquareZero {X : CMat E} : hsSquare X = 0 ↔ X = 0 := by
  have h := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).2
  refine ⟨fun z => trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext z h.symm),?_⟩
  rintro rfl
  simp [hsSquare]

theorem traceSkew (X : CMat E) :
    hsSquare (X - Xᴴ) = 2 * ((Xᴴ * X).trace.re - (X^2).trace.re) := by
  have e : (Xᴴ * Xᴴ).trace.re = (X * X).trace.re := by
    rw [← conjTranspose_mul,trace_conjTranspose,Complex.star_def,Complex.conj_re]
  simp only [hsSquare,conjTranspose_sub,conjTranspose_conjTranspose,Matrix.sub_mul,
    Matrix.mul_sub,trace_sub,Complex.sub_re,trace_mul_comm X Xᴴ,e,sq]
  ring

theorem traceCross {X Y : CMat E} (h : X.IsHermitian) (k : Y.IsHermitian) :
    2 * (X*Y).trace.re ≤ (X^2).trace.re + (Y^2).trace.re := by
  have b := hsSquareNonneg (X-Y)
  simp only [hsSquare,conjTranspose_sub,h.eq,k.eq,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re,trace_mul_comm Y X] at b
  rw [sq,sq]
  linarith

theorem traceCircle (X : CMat E) (m : ℕ) :
    (((X^2)ᴴ * X^2)^m).trace = (((X * Xᴴ) * (Xᴴ * X))^m).trace := by
  rw [sq,conjTranspose_mul,← Matrix.mul_assoc,traceSwapPow _ X,← Matrix.mul_assoc,← Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

theorem dyadicSandwichTrace {X Y : CMat E} (x : X.IsHermitian) (y : Y.IsHermitian) (m : ℕ) :
    (((X*Y)ᴴ * (X*Y))^m).trace = ((X^2 * Y^2)^m).trace := by
  rw [conjTranspose_mul,x.eq,y.eq,Matrix.mul_assoc,traceSwapPow Y]
  simp only [sq,Matrix.mul_assoc]

def TracePowerBound (E : Type) [Fintype E] [DecidableEq E] (k : ℕ) : Prop :=
  ∀ X : CMat E, ((X^2)^(2^k)).trace.re ≤ ((Xᴴ * X)^(2^k)).trace.re

theorem traceProductStep {k : ℕ} (d : TracePowerBound E k)
    {X Y : CMat E} (x : X.IsHermitian) (y : Y.IsHermitian) :
    ((X * Y)^(2^(k+1))).trace.re ≤ ((X^2 * Y^2)^(2^k)).trace.re := by
  rw [pow_succ' 2 k, pow_mul,← dyadicSandwichTrace x y]
  exact d _

/-- Simultaneous induction: bound the even power of an arbitrary
matrix, then successively double the powers of two Hermitian factors. -/
theorem dyadicBounds (k : ℕ) :
    TracePowerBound E k ∧ ∀ X Y : CMat E, X.IsHermitian → Y.IsHermitian →
      ((X * Y)^(2^k)).trace.re ≤ (X^(2^k) * Y^(2^k)).trace.re := by
  induction k with
  | zero =>
    refine ⟨fun X => ?_,by simp⟩
    simp only [pow_zero,pow_one]
    linarith only [traceSkew X,hsSquareNonneg (X-Xᴴ)]
  | succ k ih =>
    obtain ⟨d,r⟩ := ih
    constructor
    · intro X
      rw [pow_succ' 2 k,pow_mul,pow_mul]
      have h := d (X^2)
      rw [traceCircle] at h
      have x := (posSemidef_self_mul_conjTranspose X).isHermitian
      have y := (posSemidef_conjTranspose_mul_self X).isHermitian
      refine h.trans ((r _ _ x y).trans ?_)
      have e := traceCross (x.pow (2^k)) (y.pow (2^k))
      rw [← pow_mul,← pow_mul,traceSwapPow X Xᴴ,mul_comm (2^k) 2,pow_mul] at e
      linarith
    intro X Y x y
    refine (traceProductStep d x y).trans ?_
    rw [pow_succ' 2 k,pow_mul,pow_mul]
    exact r _ _ (x.pow _) (y.pow _)

end SignalRead.Extension
