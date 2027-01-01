import DustWeight

/-!
# Square and cube of the formal radial weight

For the square, a coefficient weighted by its total degree can be
split between the two equal factors. Apply the weight recurrence on
one leg and use symmetry again. This gives the two-step geometric
recurrence. Multiplying once more then gives the cubic identity.
All products here are finite antidiagonal sums in a real algebra.
-/
noncomputable section
namespace ADM.DustSeries
open Finset
variable {A : Type} [CommRing A] [Algebra ℝ A]

def square (B : A) (n : ℕ) : A :=
  ∑ p ∈ antidiagonal n, weight B p.1 * weight B p.2

@[simp] theorem square_zero (B : A) : square B 0 = 1 := by
  simp [square]

@[simp] theorem square_one (B : A) : square B 1 = 0 := by
  rw [square, Finset.Nat.sum_antidiagonal_succ (n := 0)]
  simp

private def weighted (B : A) (n : ℕ) (r : ℝ) : A :=
  ∑ p ∈ antidiagonal n, ((p.1 : ℝ) + r) • (weight B p.1 * weight B p.2)

private theorem weighted_double (B : A) (n : ℕ) (r : ℝ) :
    weighted B n r + weighted B n r = ((n : ℝ) + 2*r) • square B n := by
  unfold weighted square
  conv_lhs =>
    rhs
    rw [← Finset.Nat.sum_antidiagonal_swap]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, mul_comm (weight B p.2) (weight B p.1),
    ← add_smul]
  rw [← Finset.mem_antidiagonal.mp hp, Nat.cast_add]
  congr 1
  ring

private theorem weighted_step (B : A) (n : ℕ) :
    weighted B (n+2) 0 = -B * weighted B n 1 := by
  rw [weighted, Finset.Nat.sum_antidiagonal_succ (n := n + 1),
    Finset.Nat.sum_antidiagonal_succ (n := n)]
  simp only [Nat.cast_zero, add_zero, zero_smul, weight_1, zero_mul, smul_zero, zero_add]
  rw [weighted, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change (↑(p.1 + 2 : ℕ) : ℝ) • (weight B (p.1 + 2) * weight B p.2) = _
  rw [Nat.cast_add, Nat.cast_ofNat, ← smul_mul_assoc, weight_step,
    neg_mul, neg_mul, smul_mul_assoc, mul_assoc, mul_smul_comm]

theorem square_step (B : A) (n : ℕ) : square B (n + 2) = -B * square B n := by
  have a := weighted_double B (n+2) 0
  have b := weighted_double B n 1
  rw [weighted_step, ← mul_add, b] at a
  simp only [Nat.cast_add, Nat.cast_ofNat, mul_zero, add_zero, mul_one, mul_smul_comm] at a
  exact smul_right_injective A (show (n : ℝ) + 2 ≠ 0 by positivity) a.symm

theorem weight_sq_succ_succ (B : A) (n : ℕ) :
    (∑ p ∈ antidiagonal (n+2), weight B p.1 * weight B p.2) =
      -B * (∑ p ∈ antidiagonal n, weight B p.1 * weight B p.2) :=
  square_step B n

theorem weight_sq (B : A) (n : ℕ) :
    (∑ p ∈ antidiagonal n, weight B p.1 * weight B p.2) =
      if n % 2 = 0 then (-B) ^ (n / 2) else 0 := by
  change square B n = _
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h _ =>
    rw [square_step, h, show (n + 2) % 2 = n % 2 by omega,
      show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ']
    split <;> simp

private def cube (B : A) (n : ℕ) : A :=
  ∑ p ∈ antidiagonal n, square B p.1 * weight B p.2

private theorem cube_step (B : A) (n : ℕ) :
    cube B (n + 2) = weight B (n + 2) + -B * cube B n := by
  rw [cube, Finset.Nat.sum_antidiagonal_succ (n := n + 1),
    Finset.Nat.sum_antidiagonal_succ (n := n), square_zero, square_one,
    one_mul, zero_mul, zero_add, cube, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [square_step, mul_assoc]

theorem weight_cube (B : A) (n : ℕ) :
    (∑ p ∈ antidiagonal n,
      (∑ t ∈ antidiagonal p.1, weight B t.1 * weight B t.2) * weight B p.2) =
      ((n : ℝ) + 1) • weight B n := by
  change cube B n = _
  induction n using Nat.twoStepInduction with
  | zero => simp [cube]
  | one =>
    rw [cube, Finset.Nat.sum_antidiagonal_succ (n := 0)]
    simp
  | more n h _ =>
    rw [cube_step, h, neg_mul, mul_smul_comm, ← weight_step,
      Nat.cast_add, Nat.cast_ofNat, add_smul ((n : ℝ) + 2) 1, one_smul, add_comm]

/-- The only nonzero degrees of 1 + B t² are zero and two. -/
def denominator (B : A) (n : ℕ) : A := if n = 0 then 1 else if n = 2 then B else 0

private theorem denominator_tail (B : A) (n : ℕ) :
    (∑ p ∈ antidiagonal n, square B p.1 * denominator B (p.2 + 2)) =
      square B n * B := by
  rw [Finset.sum_eq_single (n,0)]
  · simp [denominator]
  · intro p hp hne
    have he : p.2 ≠ 0 := by
      intro e
      apply hne
      exact Prod.ext (by simpa only [e, Nat.add_zero] using Finset.mem_antidiagonal.mp hp) e
    simp [denominator, he]
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr (Nat.add_zero _))).elim

/-- In every degree, w² (1 + B t²) is the unit series. -/
theorem weight_inverse (B : A) (n : ℕ) :
    (∑ p ∈ antidiagonal n,
      (∑ t ∈ antidiagonal p.1, weight B t.1 * weight B t.2) * denominator B p.2) =
      if n = 0 then 1 else 0 := by
  change (∑ p ∈ antidiagonal n, square B p.1 * denominator B p.2) = _
  match n with
  | 0 => simp [denominator]
  | 1 =>
    rw [Finset.Nat.sum_antidiagonal_succ' (n := 0)]
    simp [denominator]
  | n + 2 =>
    rw [Finset.Nat.sum_antidiagonal_succ' (n := n + 1),
      Finset.Nat.sum_antidiagonal_succ' (n := n), denominator_tail]
    simp only [denominator, square_step, if_true, mul_one, if_false, show (1 : ℕ) ≠ 2 by decide, Nat.succ_ne_zero,
      mul_zero, zero_add, neg_mul]
    rw [mul_comm (square B n), neg_add_cancel]

#print axioms square_step
#print axioms weight_sq_succ_succ
#print axioms weight_sq
#print axioms weight_cube
#print axioms weight_inverse
end ADM.DustSeries
