import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Real.Star
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Facts behind the negativity of the two rays. The negativity of a state
   of two parts is read from the spectrum of its transpose on one part.
   This file proves that the spectrum is the same in every frame that
   respects the parts, that for a Gaussian state the transpose amounts to
   reversing the sign of one part's commutators, and the identities used
   to set up the covariance between the two rays. No trace norm, field or
   limit of many modes is defined here. The numbers are in numerics.py. -/
namespace Negativity
open Matrix
open scoped Kronecker

/-! ### The transpose on one part -/

section shuffle
variable {m n R : Type*}

/-- Transpose on the second part only. -/
def ptr (M : Matrix (m × n) (m × n) R) : Matrix (m × n) (m × n) R :=
  fun x y => M (x.1, y.2) (y.1, x.2)

/-- Doing it twice does nothing. -/
theorem ptr_ptr (M : Matrix (m × n) (m × n) R) : ptr (ptr M) = M := rfl

/-- It keeps the trace, so a state of trace one stays of trace one. -/
theorem ptr_trace [Fintype m] [Fintype n] [AddCommMonoid R] (M : Matrix (m × n) (m × n) R) :
    (ptr M).trace = M.trace := rfl

/-- On a product it transposes the second factor. A product of states
    therefore stays a state: it has no negative part. -/
theorem ptr_kronecker [Mul R] (A : Matrix m m R) (B : Matrix n n R) :
    ptr (A ⊗ₖ B) = A ⊗ₖ Bᵀ := rfl

end shuffle

section frames
variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [CommRing R] [StarRing R]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
/-- It commutes with the adjoint, so it keeps a matrix Hermitian and its
    spectrum real. -/
theorem ptr_conjTranspose (M : Matrix (m × n) (m × n) R) : (ptr M)ᴴ = ptr Mᴴ := rfl

omit [DecidableEq m] [DecidableEq n] in
/-- A frame a ⊗ b on the state becomes the frame a ⊗ conj b on its partial
    transpose. -/
theorem ptr_local (a : Matrix m m R) (b : Matrix n n R) (M : Matrix (m × n) (m × n) R) :
    ptr ((a ⊗ₖ b) * M * (a ⊗ₖ b)ᴴ)
      = (a ⊗ₖ b.map star) * ptr M * (a ⊗ₖ b.map star)ᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [ptr, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.map_apply, Fintype.sum_prod_type, Finset.sum_mul, star_mul', star_star]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

omit [Fintype m] [DecidableEq m] in
/-- The conjugate of a unitary is unitary. -/
theorem conj_unitary (b : Matrix n n R) (h : b * bᴴ = 1) :
    b.map star * (b.map star)ᴴ = 1 := by
  ext i k
  have e := congrArg star (congrFun (congrFun h i) k)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_sum,
    star_mul', star_star] at e ⊢
  rw [e]
  by_cases hik : i = k <;> simp [Matrix.one_apply, hik]

/-- **The spectrum of the partial transpose is the same in every frame
    that respects the parts.** The negativity is a function of that
    spectrum, so it is fixed by the division alone. Unlike the statement
    in parts/Entangle.lean, the state here need not be pure. -/
theorem ptr_spectrum (a : Matrix m m R) (b : Matrix n n R) (M : Matrix (m × n) (m × n) R)
    (ha : a * aᴴ = 1) (hb : b * bᴴ = 1) :
    (ptr ((a ⊗ₖ b) * M * (a ⊗ₖ b)ᴴ)).charpoly = (ptr M).charpoly := by
  rw [ptr_local]
  have h1 : (a ⊗ₖ b.map star) * (a ⊗ₖ b.map star)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ha, conj_unitary b hb,
      Matrix.one_kronecker_one]
  have h2 : (a ⊗ₖ b.map star)ᴴ * (a ⊗ₖ b.map star) = 1 := Matrix.mul_eq_one_comm.mp h1
  exact Matrix.charpoly_units_conj
    (⟨_, _, h1, h2⟩ : (Matrix (m × n) (m × n) R)ˣ) (ptr M)

end frames

/-! ### Two two-level systems -/

section qubits
variable {R : Type*} [CommRing R]

/-- The vector α|00⟩ + β|11⟩. -/
def pairVec (α β : R) : Fin 2 × Fin 2 → R :=
  fun x => if x = (0, 0) then α else if x = (1, 1) then β else 0

/-- Its state, as a matrix. -/
def pairState (α β : R) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  fun x y => pairVec α β x * pairVec α β y

/-- |01⟩ - |10⟩. -/
def anti : Fin 2 × Fin 2 → R :=
  fun x => if x = (0, 1) then 1 else if x = (1, 0) then -1 else 0

/-- |01⟩ + |10⟩. -/
def symm : Fin 2 × Fin 2 → R :=
  fun x => if x = (0, 1) then 1 else if x = (1, 0) then 1 else 0

/-- The partial transpose of the state has the value -αβ. -/
theorem pair_negative (α β : R) :
    (ptr (pairState α β)).mulVec anti = (-(α * β)) • anti := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [ptr, pairState, pairVec, anti, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, mul_comm]

/-- It also has the value +αβ. With α² and β² on |00⟩ and |11⟩ that is
    the whole spectrum, and its absolute values sum to (|α| + |β|)². -/
theorem pair_positive (α β : R) :
    (ptr (pairState α β)).mulVec symm = (α * β) • symm := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [ptr, pairState, pairVec, symm, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, mul_comm]

end qubits

/-- For α = 3/5 and β = 4/5 the absolute values sum to 49/25, and the
    logarithmic negativity is 2 log (7/5). -/
theorem pair_log : Real.log ((3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2 + 2 * (3 / 5 * (4 / 5)))
    = 2 * Real.log (7 / 5) := by
  have e : (3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2 + 2 * (3 / 5 * (4 / 5)) = (7 / 5) ^ 2 := by norm_num
  rw [e, Real.log_pow]
  norm_num

/-! ### Gaussian states: the transpose reverses one part's commutators -/

section gaussian
variable {k l R : Type*} [Fintype k] [Fintype l] [DecidableEq k] [DecidableEq l] [CommRing R]

omit [DecidableEq l] in
/-- A reflection S of the second part that reverses its commutators
    carries the pair of commutator blocks with one sign reversed to the
    true pair. -/
theorem flip_congr (CA : Matrix k k R) (CB S : Matrix l l R) (h : S * CB * Sᵀ = -CB) :
    fromBlocks 1 0 0 S * fromBlocks CA 0 0 (-CB) * (fromBlocks 1 0 0 S)ᵀ
      = fromBlocks CA 0 0 CB := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [h]

/-- A diagonal matrix of signs is such a reflection whenever the
    commutators join only modes of opposite sign. -/
theorem sign_flip (σ : l → R) (C : Matrix l l R) (h : ∀ i j, σ i * σ j * C i j = -C i j) :
    diagonal σ * C * (diagonal σ)ᵀ = -C := by
  ext i j
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply,
    ← h i j]
  ring

/-- The symplectic values of a covariance G against commutators C are
    read from the zeros of det (C - x G). A change of the basis of modes
    multiplies that determinant by a constant. -/
theorem pencil_congr (S C G : Matrix k k R) (x : R) :
    (S * C * Sᵀ - x • (S * G * Sᵀ)).det = S.det ^ 2 * (C - x • G).det := by
  have e : S * C * Sᵀ - x • (S * G * Sᵀ) = S * (C - x • G) * Sᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- **Reversing the commutators of the second part gives the same values
    as reflecting its modes in the covariance.** The right side is what
    numerics.py computes; the left side is the reflected covariance
    against the true commutators. -/
theorem flip_pencil (CA : Matrix k k R) (CB S : Matrix l l R)
    (G : Matrix (k ⊕ l) (k ⊕ l) R) (x : R) (h : S * CB * Sᵀ = -CB) :
    (fromBlocks CA 0 0 CB - x • (fromBlocks 1 0 0 S * G * (fromBlocks 1 0 0 S)ᵀ)).det
      = S.det ^ 2 * (fromBlocks CA 0 0 (-CB) - x • G).det := by
  rw [← flip_congr CA CB S h, pencil_congr, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    one_mul]

end gaussian

/-- Commutators of the modes used on each ray: 1 / (q² - p²) between
    modes p and q of opposite parity, numbered from one. -/
def modeComm (N : ℕ) : Matrix (Fin N) (Fin N) ℚ :=
  fun i j => if (i.val + j.val) % 2 = 1
    then 1 / (((j.val : ℚ) + 1) ^ 2 - ((i.val : ℚ) + 1) ^ 2) else 0

/-- Mirroring the ray end for end, which sends mode p to (-1)^p times
    itself, reverses those commutators. -/
theorem mode_flip (N : ℕ) :
    diagonal (fun i : Fin N => (-1 : ℚ) ^ i.val) * modeComm N
        * (diagonal fun i : Fin N => (-1 : ℚ) ^ i.val)ᵀ = -modeComm N := by
  apply sign_flip
  intro i j
  unfold modeComm
  split_ifs with hodd
  · have e : (-1 : ℚ) ^ i.val * (-1) ^ j.val = -1 := by
      rw [← pow_add]
      exact Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
    rw [e]
    ring
  · simp

/-- For one position and momentum the reflection reverses the momentum. -/
theorem pair_flip :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 1; -1, 0] * (!![1, 0; 0, -1])ᵀ
      = -!![0, 1; -1, 0] := by
  decide

/-! ### The routine on a state whose answer is known -/

section squeezed
variable {R : Type*} [CommRing R]

/-- Covariance of two modes squeezed against each other, in the order
    position, momentum, position, momentum. -/
def sqCov (c s : R) : Matrix (Fin 4) (Fin 4) R :=
  !![c, 0, s, 0; 0, c, 0, -s; s, 0, c, 0; 0, -s, 0, c]

/-- The true commutators of the two modes. -/
def sqTrue : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- The commutators with the second mode's sign reversed. -/
def sqFlip : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- Difference of the positions. -/
def dq : Fin 4 → R := ![1, 0, -1, 0]

/-- Sum of the momenta. -/
def sp : Fin 4 → R := ![0, 1, 0, 1]

/-- Against the reversed commutators the difference of positions and the
    sum of momenta form one mode, on which the covariance is c - s. -/
theorem squeezed_mode (c s : R) :
    (sqCov c s).mulVec dq = (c - s) • dq ∧ (sqCov c s).mulVec sp = (c - s) • sp ∧
      (sqFlip : Matrix (Fin 4) (Fin 4) R).mulVec dq = -sp ∧
      (sqFlip : Matrix (Fin 4) (Fin 4) R).mulVec sp = dq := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    simp [sqCov, sqFlip, dq, sp, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- With the true commutators those two variables commute, so nothing
    stops both from being sharp. With the reversed ones they do not. -/
theorem epr_pair :
    dq ⬝ᵥ (sqTrue : Matrix (Fin 4) (Fin 4) R).mulVec sp = 0 ∧
      dq ⬝ᵥ (sqFlip : Matrix (Fin 4) (Fin 4) R).mulVec sp = 2 := by
  constructor
  · simp [sqTrue, dq, sp, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [sqFlip, dq, sp, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    norm_num

end squeezed

/-- For squeezing r the value c - s is exp (-2r) / 2. -/
theorem squeezed_value (r : ℝ) :
    Real.cosh (2 * r) / 2 - Real.sinh (2 * r) / 2 = Real.exp (-(2 * r)) / 2 := by
  rw [← Real.cosh_sub_sinh]
  ring

/-- Its contribution to the logarithmic negativity is 2r. -/
theorem squeezed_log (r : ℝ) : -Real.log (2 * (Real.exp (-(2 * r)) / 2)) = 2 * r := by
  have e : 2 * (Real.exp (-(2 * r)) / 2) = Real.exp (-(2 * r)) := by ring
  rw [e, Real.log_exp]
  ring

/-- A value below one half contributes a positive amount. -/
theorem term_pos (ν : ℝ) (h0 : 0 < ν) (h : ν < 1 / 2) : 0 < -Real.log (2 * ν) := by
  have := Real.log_neg (by positivity : (0 : ℝ) < 2 * ν) (by linarith)
  linarith

/-- A value of one half or more contributes nothing. -/
theorem term_none (ν : ℝ) (h : 1 / 2 ≤ ν) : max 0 (-Real.log (2 * ν)) = 0 := by
  have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * ν)
  exact max_eq_left (by linarith)

/-! ### The covariance between the two rays -/

/-- In the circle coordinate the rays are (-t, t) and its image under
    z ↦ -1/z. Carried back through that map, the distance between a point
    t x of the first and the image of t x' depends on x x' alone, up to a
    factor that the two derivatives in the kernel remove. -/
theorem pulled_kernel (t x x' : ℝ) (ht : t ≠ 0) (hx : x' ≠ 0) :
    t * x - -(1 / (t * x')) = (1 + t ^ 2 * x * x') / (t * x') := by
  field_simp
  ring

/-- The strength a = t² of that kernel in terms of the corner of the diamond. -/
theorem tan_half_sq (σ : ℝ) (h : Real.cos (σ / 2) ≠ 0) :
    Real.tan (σ / 2) ^ 2 = (1 - Real.cos σ) / (1 + Real.cos σ) := by
  have e : Real.cos σ = 2 * Real.cos (σ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  have p := Real.sin_sq_add_cos_sq (σ / 2)
  have e1 : 1 - Real.cos σ = 2 * Real.sin (σ / 2) ^ 2 := by rw [e]; linarith
  have e2 : 1 + Real.cos σ = 2 * Real.cos (σ / 2) ^ 2 := by rw [e]; ring
  rw [e1, e2, Real.tan_eq_sin_div_cos, div_pow]
  field_simp

/-- 1 + b x is a multiple of 1 + 2ρx + ρ², whose logarithm has the
    cosine series used for the entries. -/
theorem generating (ρ x : ℝ) :
    1 + 2 * ρ * x + ρ ^ 2 = (1 + ρ ^ 2) * (1 + 2 * ρ / (1 + ρ ^ 2) * x) := by
  have h : 1 + ρ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The ρ that belongs to a given b. -/
theorem rho_inverse (b : ℝ) (h : b ^ 2 ≤ 1) :
    2 * (b / (1 + Real.sqrt (1 - b ^ 2))) / (1 + (b / (1 + Real.sqrt (1 - b ^ 2))) ^ 2) = b := by
  have hr := Real.sqrt_nonneg (1 - b ^ 2)
  have hs : Real.sqrt (1 - b ^ 2) ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by linarith)
  have h1 : 1 + Real.sqrt (1 - b ^ 2) ≠ 0 := by positivity
  have e : 1 + (b / (1 + Real.sqrt (1 - b ^ 2))) ^ 2 = 2 / (1 + Real.sqrt (1 - b ^ 2)) := by
    rw [div_pow, eq_div_iff h1]
    field_simp
    nlinarith
  rw [e]
  field_simp

#print axioms ptr_ptr
#print axioms ptr_trace
#print axioms ptr_kronecker
#print axioms ptr_conjTranspose
#print axioms ptr_local
#print axioms conj_unitary
#print axioms ptr_spectrum
#print axioms pair_negative
#print axioms pair_positive
#print axioms pair_log
#print axioms flip_congr
#print axioms sign_flip
#print axioms pencil_congr
#print axioms flip_pencil
#print axioms mode_flip
#print axioms pair_flip
#print axioms squeezed_mode
#print axioms epr_pair
#print axioms squeezed_value
#print axioms squeezed_log
#print axioms term_pos
#print axioms term_none
#print axioms pulled_kernel
#print axioms tan_half_sq
#print axioms generating
#print axioms rho_inverse
end Negativity
