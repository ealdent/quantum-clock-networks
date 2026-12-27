import Frontiers.path_capacity.extensions.DateTranslate

/-! A second observable divides each usable coherence by its signed energy gap and rotates its phase by a quarter turn. The unused weight is represented separately. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

def taper (x : ℝ) := if π ≤ |x| then π/x else 0

theorem odd (x : ℝ) : taper (-x) = -taper x := by
  simp only [taper,abs_neg,div_neg_eq_neg_div]
  split <;> simp

theorem small (x : ℝ) : taper x ^ 2 ≤ 1 := by
  rw [← sq_abs]
  apply pow_le_one₀ (abs_nonneg _)
  unfold taper
  split
  · rename_i h
    rw [abs_div,abs_of_pos pi_pos]
    exact (div_le_one (pi_pos.trans_le h)).mpr h
  simp

theorem invert {x : ℝ} (h : π ≤ |x|) : x*taper x = π := by
  rw [taper,if_pos h,mul_div_cancel₀ _ (abs_pos.mp (pi_pos.trans_le h))]

variable (C : Clock d) (A : CMat (Fin d))

def probe := Matrix.of fun i j =>
  -Complex.I * (taper (C.energy i-C.energy j) : ℂ) * A i j

def remainder := Matrix.of fun i j =>
  (Real.sqrt (1-taper (C.energy i-C.energy j)^2):ℂ) * A i j

theorem probe_star (h : A.IsHermitian) : (probe C A).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  have u : starRingEnd ℂ (A j i) = A i j := h.apply i j
  simp only [probe,Matrix.of_apply,Complex.star_def,map_mul,map_neg,Complex.conj_I,
    Complex.conj_ofReal,u]
  rw [← neg_sub (C.energy i),odd,Complex.ofReal_neg]
  ring

theorem remainder_star (h : A.IsHermitian) : (remainder C A).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  have u : starRingEnd ℂ (A j i) = A i j := h.apply i j
  simp only [remainder,Matrix.of_apply,Complex.star_def,map_mul,Complex.conj_ofReal,u]
  rw [← neg_sub (C.energy i),odd,neg_sq]

end
end DateBit
