import Frontiers.path_capacity.extensions.MaskedTrace

/-! An energy-weighted bound on single-use bias from two positive squares. No rank restriction on the input states. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

variable {R Y P N : CMat (Fin d)}

theorem square (a : ℝ) (r : R.IsHermitian) (y : Y.IsHermitian)
    (p : P.PosSemidef) :
    a * value (Y*R + R*Y) P ≤ value (Y*Y) P + a^2 * value (R*R) P := by
  have h := product p (posSemidef_conjTranspose_mul_self (Y - a • R))
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,r.eq,y.eq] at h
  simp only [value,sub_mul,Matrix.mul_sub,smul_mul_assoc,mul_smul_comm,trace_sub,
    trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul] at h
  simp only [value,add_mul,trace_add,Complex.add_re]
  linarith only [h]

theorem two_squares (a : ℝ) (r : R.IsHermitian) (y : Y.IsHermitian)
    (p : P.PosSemidef) (n : N.PosSemidef) :
    a * value (Y*R + R*Y) (P-N) ≤
      value (Y*Y) (P+N) + a^2 * value (R*R) (P+N) := by
  have m := add_le_add (square a r y p) (square (-a) r y n)
  simp only [value,Matrix.mul_sub,Matrix.mul_add,trace_add,trace_sub,Complex.add_re,
    Complex.sub_re] at m ⊢
  linarith only [m]

/-- Any pair of normalized states whose sum has only equal-radius
entries and whose difference has only entries with radius sum ≥ π. -/
theorem estimate (y : Fin d → ℝ) (p : P.PosSemidef) (n : N.PosSemidef)
    (s : ∀ i j, (P+N) j i ≠ 0 → y i = y j)
    (t : ∀ i j, (P-N) j i ≠ 0 → π ≤ y i + y j)
    {L : ℝ} (lo : 0 ≤ L) (hi : value (radius y * radius y) (P+N) ≤ 2*L^2)
    (A : CMat (Fin d)) (h : A.IsHermitian) (k : value (A*A) (P+N) ≤ 2) :
    |π * value A (P-N)| ≤ 4*L := by
  let b := π * value A (P-N)
  have z := two_squares (b/4) (masked_star y A h) (radius_star y) p n
  rw [masked_value y A t] at z
  have q := (masked_cost y A h (p.add n) s).trans k
  have w := z.trans (add_le_add hi (mul_le_mul_of_nonneg_left q (sq_nonneg _)))
  change |b| ≤ 4*L
  change b/4*b ≤ 2*L^2+(b/4)^2*2 at w
  nlinarith only [w,sq_abs b,abs_nonneg b,lo]

end
end DateBit
