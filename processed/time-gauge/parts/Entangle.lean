import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/- The system has two parts with bases m and n. A vector of the pair is
   a matrix X with rows for the first part and columns for the second.
   A frame that respects the parts sends X to a * X * b with a and b
   unitary. `reduced X` is the state of the first part alone. -/
namespace Parts
open Matrix
open scoped Kronecker
variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [CommRing R] [StarRing R]

/-- State of the first part alone. -/
def reduced (X : Matrix m n R) : Matrix m m R := X * Xᴴ

omit [DecidableEq m] in
/-- A frame on the parts changes the state of the first part by a change
    of its basis only. -/
theorem reduced_local (a : Matrix m m R) (b : Matrix n n R) (X : Matrix m n R)
    (hb : b * bᴴ = 1) : reduced (a * X * b) = a * reduced X * aᴴ := by
  unfold reduced
  rw [conjTranspose_mul, conjTranspose_mul]
  calc a * X * b * (bᴴ * (Xᴴ * aᴴ)) = a * X * (b * bᴴ) * Xᴴ * aᴴ := by
        simp only [Matrix.mul_assoc]
    _ = a * (X * Xᴴ) * aᴴ := by rw [hb, Matrix.mul_one]; simp only [Matrix.mul_assoc]

omit [StarRing R] [DecidableEq m] [DecidableEq n] in
/-- The same change written on the vector of the pair: the frame is the
    Kronecker product of a with the transpose of b. -/
theorem frame_as_matrix (a : Matrix m m R) (b : Matrix n n R) (X : Matrix m n R) (i : m) (j : n) :
    ((a ⊗ₖ bᵀ) *ᵥ (fun p : m × n => X p.1 p.2)) (i, j) = (a * X * b) i j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The entanglement spectrum is the same in every description that
    respects the parts.** The characteristic polynomial of the first
    part's state does not change. -/
theorem spectrum_local (a : Matrix m m R) (b : Matrix n n R) (X : Matrix m n R)
    (ha : a * aᴴ = 1) (ha' : aᴴ * a = 1) (hb : b * bᴴ = 1) :
    (reduced (a * X * b)).charpoly = (reduced X).charpoly := by
  rw [reduced_local a b X hb]
  exact Matrix.charpoly_units_conj (⟨a, aᴴ, ha, ha'⟩ : (Matrix m m R)ˣ) (reduced X)

/-- The purity of the first part is the same as well. -/
theorem purity_local (a : Matrix m m R) (b : Matrix n n R) (X : Matrix m n R)
    (ha' : aᴴ * a = 1) (hb : b * bᴴ = 1) :
    trace (reduced (a * X * b) * reduced (a * X * b)) = trace (reduced X * reduced X) := by
  rw [reduced_local a b X hb]
  calc trace (a * reduced X * aᴴ * (a * reduced X * aᴴ))
      = trace (a * (reduced X * (aᴴ * a) * reduced X) * aᴴ) := by simp only [Matrix.mul_assoc]
    _ = trace (a * (reduced X * reduced X) * aᴴ) := by rw [ha', Matrix.mul_one]
    _ = trace (reduced X * reduced X) := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ha', Matrix.one_mul]

/-- The weight of the reading is unchanged too. -/
theorem weight_local (a : Matrix m m R) (b : Matrix n n R) (X : Matrix m n R)
    (ha' : aᴴ * a = 1) (hb : b * bᴴ = 1) :
    trace (reduced (a * X * b)) = trace (reduced X) := by
  rw [reduced_local a b X hb, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ha', Matrix.one_mul]

/-- **A history with changing entanglement cannot be stopped.** If two
    readings have different purity, no frames that respect the parts
    carry the two conditional vectors to one and the same vector. -/
theorem not_still (X Y : Matrix m n R)
    (ne : trace (reduced X * reduced X) ≠ trace (reduced Y * reduced Y)) :
    ¬ ∃ (a c : Matrix m m R) (b d : Matrix n n R),
        aᴴ * a = 1 ∧ b * bᴴ = 1 ∧ cᴴ * c = 1 ∧ d * dᴴ = 1 ∧ a * X * b = c * Y * d := by
  rintro ⟨a, c, b, d, ha, hb, hc, hd, e⟩
  apply ne
  rw [← purity_local a b X ha hb, ← purity_local c d Y hc hd, e]

/-! Two two-level parts and a dial with two readings. At reading 0 the
    parts are uncorrelated. At reading 1 they are entangled. Both
    conditional vectors have length one. -/

noncomputable def X0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
noncomputable def X1 : Matrix (Fin 2) (Fin 2) ℝ := !![3/5, 0; 0, 4/5]

theorem reduced_X0 : reduced X0 = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reduced, X0, Matrix.mul_apply, Fin.sum_univ_two]

theorem reduced_X1 : reduced X1 = !![9/25, 0; 0, 16/25] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reduced, X1, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

theorem weights : trace (reduced X0) = 1 ∧ trace (reduced X1) = 1 := by
  rw [reduced_X0, reduced_X1]
  constructor
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.trace_fin_two]; norm_num

theorem purities :
    trace (reduced X0 * reduced X0) = 1 ∧ trace (reduced X1 * reduced X1) = 337 / 625 := by
  rw [reduced_X0, reduced_X1]
  constructor
  · simp [Matrix.trace_fin_two]
  · simp [Matrix.trace_fin_two]; norm_num

/-- No description that respects the two parts makes this history still. -/
theorem changes :
    ¬ ∃ (a c b d : Matrix (Fin 2) (Fin 2) ℝ),
        aᴴ * a = 1 ∧ b * bᴴ = 1 ∧ cᴴ * c = 1 ∧ d * dᴴ = 1 ∧ a * X0 * b = c * X1 * d := by
  apply not_still
  rw [purities.1, purities.2]
  norm_num

/-- A frame that mixes the two parts does make it still. In the order
    00, 01, 10, 11 the two conditional vectors are (1, 0, 0, 0) and
    (3/5, 0, 0, 4/5), and this orthogonal matrix carries the second to
    the first. -/
noncomputable def mix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![3/5, 0, 0, 4/5; 0, 1, 0, 0; 0, 0, 1, 0; -4/5, 0, 0, 3/5]

theorem mix_orthogonal : mixᴴ * mix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mix, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem mix_stops : mix *ᵥ ![3/5, 0, 0, 4/5] = ![1, 0, 0, 0] := by
  ext i
  fin_cases i <;> simp [mix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num

#print axioms reduced_local
#print axioms frame_as_matrix
#print axioms spectrum_local
#print axioms purity_local
#print axioms weight_local
#print axioms not_still
#print axioms weights
#print axioms purities
#print axioms changes
#print axioms mix_orthogonal
#print axioms mix_stops
end Parts
