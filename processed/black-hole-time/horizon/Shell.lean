import Mathlib.Tactic.Abel
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Undated sectors and comparison tests. The probability parameter is
   a weight in a state. No ordered labels are used in the hypotheses. -/
noncomputable section
open Finset
namespace HorizonShell

section RingIdentities
variable {A : Type} [Ring A] {K : Type} [Fintype K]

/-- The Heisenberg image of a test commuting with every record projector. -/
theorem invisible (P : K → A) (F : A) (complete : ∑ j, P j = 1)
    (idem : ∀ j, P j * P j = P j) (comm : ∀ j, P j * F = F * P j) :
    ∑ j, P j * F * P j = F := by
  calc
    _ = ∑ j, F * P j := sum_congr rfl fun j _ => by
      rw [comm, mul_assoc, idem]
    _ = F := by rw [← mul_sum, complete, mul_one]

/-- Each outcome of a local instrument preserves block diagonality on
    the remote side, even if the apparatus already carries correlations. -/
theorem selective (H R : A) (Kra adj : K → A)
    (hr : H * R = R * H)
    (ha : ∀ j, H * Kra j = Kra j * H) (hb : ∀ j, H * adj j = adj j * H) :
    H * (∑ j, Kra j * R * adj j) = (∑ j, Kra j * R * adj j) * H := by
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun j _ => by
    rw [← mul_assoc, ← mul_assoc, ha, mul_assoc (Kra j) H, hr,
        ← mul_assoc (Kra j) R, mul_assoc, hb, ← mul_assoc]

/-- At a fixed total energy, a cross-mass block connects distinct exterior
    energies. Its pinching into a common exterior energy sector vanishes. -/
theorem disjoint (E F Q X : A) (support : E * X * F = X)
    (outside : Q * E = 0 ∨ F * Q = 0) : Q * X * Q = 0 := by
  rw [← support]
  rcases outside with h | h
  · rw [← mul_assoc Q (E*X), ← mul_assoc Q E, h, zero_mul, zero_mul, zero_mul]
  · rw [mul_assoc Q, mul_assoc (E*X), h, mul_zero, mul_zero]

/-- The sum over both outcomes of a projective measurement agrees with
    a uniform mixture of identity and conjugation by a reflection. -/
theorem fluctuation (P Q R : A) (complete : P + Q = 1) :
    R + (P-Q)*R*(P-Q) = (P*R*P + Q*R*Q) + (P*R*P + Q*R*Q) := by
  have h : (P+Q) * R * (P+Q) = R := by rw [complete, one_mul, mul_one]
  conv => lhs; lhs; rw [← h]
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  abel
end RingIdentities

/-- The dephasing axis has longitudinal component z and perpendicular
    length x. Its induced coherence from a diagonal state has magnitude
    |s*x*z|/2 for signed population difference s. -/
theorem tilt (s x z : ℝ) (h : x^2 + z^2 = 1) : |s*x*z| / 2 ≤ |s| / 4 := by
  have m : |x*z| ≤ 1/2 := by
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (x+z)]
    · nlinarith [sq_nonneg (x-z)]
  rw [mul_assoc, abs_mul]
  linarith only [mul_le_mul_of_nonneg_left m (abs_nonneg s)]

theorem tilt_tight (s x : ℝ) (h : x^2 = 1/2) : |s*x*x|/2 = |s|/4 := by
  rw [mul_assoc, ← sq, h, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

/-- An individual nonzero-frequency harmonic separates two conditional
    states if its coefficient is nonzero and the two phases differ. -/
theorem harmonic {F : Type} [Field F] (c u v : F) (different : u ≠ v) :
    c*u = c*v ↔ c = 0 := by
  constructor
  · intro h
    by_contra hc
    exact different (mul_left_cancel₀ hc h)
  · intro h
    simp [h]

variable {K : Type} [Fintype K]

/-- For a resolved binary shell, real variables b_j represent the
    magnitudes of the off-diagonal entries in positive effects.
    The determinant test and completeness bound total conditional contrast. -/
theorem binary_upper (p q b : K → ℝ) (P : ∀ k, 0 ≤ p k) (Q : ∀ k, 0 ≤ q k)
    (hp : ∑ k, p k = 1) (hq : ∑ k, q k = 1) (h : ∀ k, b k ^ 2 ≤ p k * q k) :
    ∑ k, b k ≤ 1 := by
  calc
    _ ≤ ∑ k, (p k+q k) / 2 := by
      refine sum_le_sum fun k _ => ?_
      have z : 0 ≤ p k+q k := add_nonneg (P k) (Q k)
      nlinarith only [sq_nonneg (p k-q k), h k, z]
    _ = 1 := by simp_rw [div_eq_mul_inv]; rw [← sum_mul, sum_add_distrib, hp, hq]; norm_num

/-- In a block with r equally weighted words, testing a single coherent
    ray against the diagonal mixture gains at most (r-1) times atom mass.
    a denotes acceptance on that ray, b the sum on the orthogonal directions. -/
theorem block_optimum (r w a b : K → ℝ)
    (norm : ∑ k, w k * r k = 1) (hw : ∀ k, 0 ≤ w k)
    (hr : ∀ k, 1 ≤ r k) (ha : ∀ k, 0 ≤ a k ∧ a k ≤ 1)
    (hb : ∀ k, 0 ≤ b k ∧ b k ≤ r k - 1) :
    |∑ k, w k * (r k * a k - (a k + b k))| ≤ 1 - ∑ k, w k := by
  have h : ∀ k, |r k * a k - (a k + b k)| ≤ r k-1 := by
    intro k
    rw [abs_le]
    have g := mul_nonneg (sub_nonneg.mpr (hr k)) (ha k).1
    have j := mul_nonneg (sub_nonneg.mpr (hr k)) (sub_nonneg.mpr (ha k).2)
    constructor
    · nlinarith only [g,(hb k).2]
    · nlinarith only [j,(hb k).1]
  calc
    _ ≤ ∑ k, |w k * (r k * a k - (a k + b k))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, w k * (r k-1) := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (hw k)]
      exact mul_le_mul_of_nonneg_left (h k) (hw k)
    _ = _ := by simp_rw [mul_sub, mul_one]; rw [sum_sub_distrib, norm]

theorem block_attained (r w : K → ℝ) (norm : ∑ k, w k * r k = 1) :
    (∑ k, w k * (r k * 1 - (1+0))) = 1 - ∑ k, w k := by
  simp_rw [mul_one, add_zero, mul_sub, mul_one]
  rw [sum_sub_distrib, norm]

theorem pair_gain (p q : ℝ) (h : p+q=1) :
    1 - (p^2 + p*q + q^2) = p*q := by
  nlinarith only [congrArg (fun t : ℝ => t^2) h]

#print axioms invisible
#print axioms selective
#print axioms disjoint
#print axioms fluctuation
#print axioms tilt
#print axioms tilt_tight
#print axioms harmonic
#print axioms binary_upper
#print axioms block_optimum
#print axioms block_attained
#print axioms pair_gain
end HorizonShell
