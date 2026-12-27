import Dilation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Log

/-!
# Programmable Quantum Measurements — Universal Lower Bound

Proves the unconditional lower bound `D = Ω(δ^{-q/2})` (`q = d^2 - ∑ r_j^2`) for universal
programmable rank-`r` projective measurements from `studies/frontiers/PROGRAMMING.md`,
without external tomography axioms:
1. Canonical block projections `canonProj` and off-block skew-Hermitian tangent coordinates
   `CoordIdx` of cardinality `paramDim d r = d^2 - ∑ r_j^2`.
2. Cayley transform `cayley X = (1 + X) * (1 - X)⁻¹` with exact finite-algebra unitary
   perturbation identities (no matrix exponential series needed).
3. `QueryCircuit` combinators (`unitCircuit`, `appendProbe`, `mapOut`, `appendRepeatProbe`)
   giving exact Markov-product Bernoulli distributions for adaptive uncontrolled forward queries.
4. Elementary finite-sum Chernoff–Hoeffding tail bound for i.i.d. Bernoulli trials.
5. `L`-stage adaptive coordinate zoom-in decoder with `O(2^L)` total queries distinguishing
   `N = (2^{L-2})^q` rank-`r` projective measurements with ideal success probability `≥ 3/4`.
6. Application of `one_use_dimension_bound` yielding `c ≤ D * (√δ)^q` for all `0 < δ ≤ δ₀`.
-/

noncomputable section
open Matrix Finset
open scoped ComplexOrder

namespace ProgMeas

/-! ### Section 1: Euclidean Operator-Norm Bounds (`opBound`) & Cayley Transform -/

/-- Matrix operator-norm upper bound `‖A *ᵥ v‖₂ ≤ M * ‖v‖₂` (squared form, `M ≥ 0`). -/
def OpBound {d : ℕ} (A : Mat (Fin d)) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ v : Fin d → ℂ, normSq (A.mulVec v) ≤ M ^ 2 * normSq v

lemma opBound_mono {d : ℕ} {A : Mat (Fin d)} {M₁ M₂ : ℝ}
    (h : OpBound A M₁) (hle : M₁ ≤ M₂) : OpBound A M₂ :=
  ⟨h.1.trans hle, fun v => (h.2 v).trans <|
    mul_le_mul_of_nonneg_right (by nlinarith [h.1]) (normSq_nonneg v)⟩

lemma opBound_zero {d : ℕ} : OpBound (0 : Mat (Fin d)) 0 :=
  ⟨le_rfl, fun v => by simp [normSq]⟩

lemma opBound_unitary {d : ℕ} {U : Mat (Fin d)} (hU : Uᴴ * U = 1) : OpBound U 1 :=
  ⟨zero_le_one, fun v => by rw [one_pow, one_mul, normSq_isometry hU v]⟩

lemma opBound_mul {d : ℕ} {A B : Mat (Fin d)} {M₁ M₂ : ℝ}
    (hA : OpBound A M₁) (hB : OpBound B M₂) : OpBound (A * B) (M₁ * M₂) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← mulVec_mulVec]
  calc normSq (A.mulVec (B.mulVec v))
      ≤ M₁ ^ 2 * normSq (B.mulVec v) := hA.2 _
    _ ≤ M₁ ^ 2 * (M₂ ^ 2 * normSq v) := mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg M₁)
    _ = (M₁ * M₂) ^ 2 * normSq v := by ring

lemma opBound_smul {d : ℕ} (c : ℂ) {A : Mat (Fin d)} {M : ℝ}
    (hA : OpBound A M) : OpBound (c • A) (‖c‖ * M) := by
  refine ⟨mul_nonneg (norm_nonneg c) hA.1, fun v => ?_⟩
  have h1 : normSq ((c • A).mulVec v) = ‖c‖ ^ 2 * normSq (A.mulVec v) := by
    unfold normSq
    simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum]
  rw [h1, mul_pow]
  calc ‖c‖ ^ 2 * normSq (A.mulVec v)
      ≤ ‖c‖ ^ 2 * (M ^ 2 * normSq v) := mul_le_mul_of_nonneg_left (hA.2 v) (sq_nonneg _)
    _ = ‖c‖ ^ 2 * M ^ 2 * normSq v := by ring

lemma opBound_neg {d : ℕ} {A : Mat (Fin d)} {M : ℝ} (hA : OpBound A M) : OpBound (-A) M := by
  have h := opBound_smul (-1 : ℂ) hA
  simpa using h

lemma opBound_add {d : ℕ} {A B : Mat (Fin d)} {M₁ M₂ : ℝ}
    (hA : OpBound A M₁) (hB : OpBound B M₂) : OpBound (A + B) (M₁ + M₂) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  have htri : Real.sqrt (normSq ((A + B).mulVec v)) ≤
      Real.sqrt (normSq (A.mulVec v)) + Real.sqrt (normSq (B.mulVec v)) := by
    have heq : (A + B).mulVec v = A.mulVec v - (-B.mulVec v) := by
      ext i; simp [add_mulVec, sub_neg_eq_add]
    have hneg : normSq (-B.mulVec v) = normSq (B.mulVec v) := by simp [normSq]
    have h := sqrt_normSq_sub_le (A.mulVec v) 0 (-B.mulVec v)
    simp only [sub_zero, zero_sub, normSq] at h
    have h0 : normSq (A.mulVec v - (-B.mulVec v)) = normSq ((A + B).mulVec v) := by rw [heq]
    have h1 : Real.sqrt (normSq (A.mulVec v - (-B.mulVec v))) ≤
        Real.sqrt (normSq (A.mulVec v - 0)) + Real.sqrt (normSq (0 - (-B.mulVec v))) :=
      sqrt_normSq_sub_le (A.mulVec v) 0 (-B.mulVec v)
    simpa [heq] using h1
  have hsA : Real.sqrt (normSq (A.mulVec v)) ≤ M₁ * Real.sqrt (normSq v) := by
    calc Real.sqrt (normSq (A.mulVec v))
        ≤ Real.sqrt (M₁ ^ 2 * normSq v) := Real.sqrt_le_sqrt (hA.2 v)
      _ = M₁ * Real.sqrt (normSq v) := by rw [Real.sqrt_mul (sq_nonneg M₁), Real.sqrt_sq hA.1]
  have hsB : Real.sqrt (normSq (B.mulVec v)) ≤ M₂ * Real.sqrt (normSq v) := by
    calc Real.sqrt (normSq (B.mulVec v))
        ≤ Real.sqrt (M₂ ^ 2 * normSq v) := Real.sqrt_le_sqrt (hB.2 v)
      _ = M₂ * Real.sqrt (normSq v) := by rw [Real.sqrt_mul (sq_nonneg M₂), Real.sqrt_sq hB.1]
  have hsum : Real.sqrt (normSq ((A + B).mulVec v)) ≤ (M₁ + M₂) * Real.sqrt (normSq v) := by
    linarith
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsum
  rw [Real.mul_self_sqrt (normSq_nonneg _)] at hsq
  calc normSq ((A + B).mulVec v)
      ≤ ((M₁ + M₂) * Real.sqrt (normSq v)) * ((M₁ + M₂) * Real.sqrt (normSq v)) := hsq
    _ = (M₁ + M₂) ^ 2 * (Real.sqrt (normSq v) * Real.sqrt (normSq v)) := by ring
    _ = (M₁ + M₂) ^ 2 * normSq v := by rw [Real.mul_self_sqrt (normSq_nonneg _)]

lemma opBound_sub {d : ℕ} {A B : Mat (Fin d)} {M₁ M₂ : ℝ}
    (hA : OpBound A M₁) (hB : OpBound B M₂) : OpBound (A - B) (M₁ + M₂) := by
  rw [sub_eq_add_neg]; exact opBound_add hA (opBound_neg hB)

/-- Frobenius norm bounds operator norm (`OpBound A (√(∑ i j, ‖A i j‖^2))`). -/
lemma opBound_frob {d : ℕ} (A : Mat (Fin d)) :
    OpBound A (Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2)) := by
  refine ⟨Real.sqrt_nonneg _, fun v => ?_⟩
  rw [Real.sq_sqrt (sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _)]
  unfold normSq
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  -- Cauchy-Schwarz on row i: ‖∑ j, A i j * v j‖^2 ≤ (∑ j, ‖A i j‖^2) * (∑ j, ‖v j‖^2)
  have hcs : (∑ j : Fin d, ‖A i j‖ * ‖v j‖) ^ 2 ≤
      (∑ j : Fin d, ‖A i j‖ ^ 2) * (∑ j : Fin d, ‖v j‖ ^ 2) :=
    sum_mul_sq_le_sq_mul_sq univ (fun j => ‖A i j‖) (fun j => ‖v j‖)
  have hnorm : ‖(A.mulVec v) i‖ ≤ ∑ j : Fin d, ‖A i j‖ * ‖v j‖ := by
    simp only [mulVec, dotProduct]
    calc ‖∑ j : Fin d, A i j * v j‖
        ≤ ∑ j : Fin d, ‖A i j * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin d, ‖A i j‖ * ‖v j‖ := sum_congr rfl fun j _ => norm_mul _ _
  have hsq : ‖(A.mulVec v) i‖ ^ 2 ≤ (∑ j : Fin d, ‖A i j‖ * ‖v j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact hsq.trans hcs

lemma opBound_coord {d : ℕ} {A : Mat (Fin d)} {M : ℝ} (hA : OpBound A M)
    (v : Fin d → ℂ) (hv : normSq v = 1) (a : Fin d) :
    ‖(A.mulVec v) a‖ ≤ M := by
  have h1 : ‖(A.mulVec v) a‖ ^ 2 ≤ normSq (A.mulVec v) :=
    single_le_sum (f := fun i => ‖(A.mulVec v) i‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
  have h2 : ‖(A.mulVec v) a‖ ^ 2 ≤ M ^ 2 := by
    have := hA.2 v; rw [hv, mul_one] at this; linarith
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hA.1] at h3

/-! ### Cayley Transform of Skew-Hermitian Matrices -/

lemma normSq_one_sub_skew {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) (v : Fin d → ℂ) :
    normSq ((1 - X).mulVec v) = normSq v + normSq (X.mulVec v) := by
  have hC : ((normSq ((1 - X).mulVec v) : ℝ) : ℂ) = ((normSq v + normSq (X.mulVec v) : ℝ) : ℂ) := by
    push_cast
    rw [ofReal_normSq, ofReal_normSq, ofReal_normSq]
    have hmul : (1 - X)ᴴ * (1 - X) = 1 + Xᴴ * X := by
      rw [conjTranspose_sub, conjTranspose_one, hX, sub_neg_eq_add]
      rw [add_mul, mul_sub, mul_sub]
      simp only [one_mul, mul_one, neg_mul]
      abel
    calc star ((1 - X).mulVec v) ⬝ᵥ (1 - X).mulVec v
        = star v ⬝ᵥ ((1 - X)ᴴ * (1 - X)).mulVec v := by
          rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
      _ = star v ⬝ᵥ (1 + Xᴴ * X).mulVec v := by rw [hmul]
      _ = star v ⬝ᵥ v + star v ⬝ᵥ (Xᴴ * X).mulVec v := by
          rw [add_mulVec, one_mulVec, dotProduct_add]
      _ = star v ⬝ᵥ v + star (X.mulVec v) ⬝ᵥ X.mulVec v := by
          congr 1; symm; rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
  exact Complex.ofReal_injective hC

lemma one_sub_skew_isUnit {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) :
    IsUnit (1 - X) := by
  have hinj : Function.Injective (Matrix.mulVecLin (1 - X)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : normSq ((1 - X).mulVec v) = 0 := by
      change normSq (Matrix.mulVecLin (1 - X) v) = 0
      rw [hv]; simp [normSq]
    rw [normSq_one_sub_skew hX v] at h0
    have hv0 : normSq v = 0 := by linarith [normSq_nonneg v, normSq_nonneg (X.mulVec v)]
    ext i
    have hi : ‖v i‖ ^ 2 ≤ 0 := by
      calc ‖v i‖ ^ 2 ≤ normSq v :=
            single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
        _ = 0 := hv0
    have hni : ‖v i‖ = 0 := by nlinarith [norm_nonneg (v i)]
    exact norm_eq_zero.mp hni
  have hdet : (1 - X).det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hv_ne (hinj (by rw [map_zero]; exact hv0))
  exact (Matrix.isUnit_iff_isUnit_det (1 - X)).mpr (isUnit_iff_ne_zero.mpr hdet)

/-- Inverse `(1 - X)⁻¹` for skew-Hermitian `X`. -/
def invOneSub {d : ℕ} (X : Mat (Fin d)) : Mat (Fin d) := (1 - X)⁻¹

lemma one_sub_mul_invOneSub {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) :
    (1 - X) * invOneSub X = 1 :=
  Matrix.mul_nonsing_inv (1 - X) ((Matrix.isUnit_iff_isUnit_det (1 - X)).mp (one_sub_skew_isUnit hX))

lemma invOneSub_mul_one_sub {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) :
    invOneSub X * (1 - X) = 1 :=
  Matrix.nonsing_inv_mul (1 - X) ((Matrix.isUnit_iff_isUnit_det (1 - X)).mp (one_sub_skew_isUnit hX))

lemma invOneSub_conjTranspose {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) :
    (invOneSub X)ᴴ = invOneSub (-X) := by
  have hneg : (-X)ᴴ = -(-X) := by rw [conjTranspose_neg, hX]
  have h1 : (1 - (-X)) * (invOneSub X)ᴴ = 1 := by
    have h := congrArg conjTranspose (invOneSub_mul_one_sub hX)
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hX] at h
    exact h
  calc (invOneSub X)ᴴ
      = invOneSub (-X) * ((1 - (-X)) * (invOneSub X)ᴴ) := by
        rw [← Matrix.mul_assoc, invOneSub_mul_one_sub hneg, one_mul]
    _ = invOneSub (-X) := by rw [h1, mul_one]

lemma opBound_invOneSub {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) :
    OpBound (invOneSub X) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  rw [one_pow, one_mul]
  let w := (invOneSub X).mulVec v
  have hw : (1 - X).mulVec w = v := by
    rw [mulVec_mulVec, one_sub_mul_invOneSub hX, one_mulVec]
  have h := normSq_one_sub_skew hX w
  rw [hw] at h
  linarith [normSq_nonneg (X.mulVec w)]

/-- Cayley transform `cayley X = (1 + X) * (1 - X)⁻¹` (unitary for all skew-Hermitian `X`). -/
def cayley {d : ℕ} (X : Mat (Fin d)) : Mat (Fin d) := (1 + X) * invOneSub X

lemma invOneSub_comm_one_add {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) :
    (1 + X) * invOneSub X = invOneSub X * (1 + X) := by
  have hcomm : (1 - X) * (1 + X) = (1 + X) * (1 - X) := by
    rw [sub_mul, add_mul, mul_add, mul_sub, mul_add, mul_sub, one_mul, mul_one, one_mul]; abel
  calc (1 + X) * invOneSub X
      = (invOneSub X * (1 - X)) * (1 + X) * invOneSub X := by
        rw [invOneSub_mul_one_sub hX, one_mul]
    _ = invOneSub X * ((1 - X) * (1 + X)) * invOneSub X := by simp only [Matrix.mul_assoc]
    _ = invOneSub X * ((1 + X) * (1 - X)) * invOneSub X := by rw [hcomm]
    _ = invOneSub X * (1 + X) * ((1 - X) * invOneSub X) := by simp only [Matrix.mul_assoc]
    _ = invOneSub X * (1 + X) := by rw [one_sub_mul_invOneSub hX, mul_one]

lemma cayley_unitary_left {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) :
    (cayley X)ᴴ * cayley X = 1 := by
  have hneg : (-X)ᴴ = -(-X) := by rw [conjTranspose_neg, hX]
  unfold cayley
  rw [conjTranspose_mul, conjTranspose_add, conjTranspose_one, hX, invOneSub_conjTranspose hX]
  rw [invOneSub_comm_one_add hX]
  calc invOneSub (-X) * (1 + -X) * (invOneSub X * (1 + X))
      = invOneSub (-X) * ((1 - X) * invOneSub X) * (1 + X) := by
        simp only [sub_eq_add_neg, Matrix.mul_assoc]
    _ = invOneSub (-X) * (1 - (-X)) := by
        rw [one_sub_mul_invOneSub hX, mul_one, sub_neg_eq_add]
    _ = 1 := invOneSub_mul_one_sub hneg

lemma cayley_unitary_right {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) :
    cayley X * (cayley X)ᴴ = 1 := by
  have hneg : (-X)ᴴ = -(-X) := by rw [conjTranspose_neg, hX]
  unfold cayley
  rw [conjTranspose_mul, conjTranspose_add, conjTranspose_one, hX, invOneSub_conjTranspose hX]
  calc (1 + X) * invOneSub X * (invOneSub (-X) * (1 + -X))
      = (1 + X) * (invOneSub X * (1 - X)) * invOneSub (-X) := by
        -- commute (1 - X) and invOneSub (-X) via invOneSub_comm_one_add on -X
        have hcomm := invOneSub_comm_one_add hneg
        have h1 : invOneSub (-X) * (1 + -X) = (1 + -X) * invOneSub (-X) := hcomm.symm
        rw [h1]; simp only [sub_eq_add_neg, Matrix.mul_assoc]
    _ = (1 - (-X)) * invOneSub (-X) := by
        rw [invOneSub_mul_one_sub hX, mul_one, sub_neg_eq_add]
    _ = 1 := one_sub_mul_invOneSub hneg

/-- Exact finite-algebra difference identity for Cayley transforms (no commutativity required!). -/
lemma cayley_conj_sub_one {d : ℕ} {X Y : Mat (Fin d)} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    (cayley Y)ᴴ * cayley X - 1 = (2 : ℂ) • (invOneSub (-Y) * (X - Y) * invOneSub X) := by
  have hnegY : (-Y)ᴴ = -(-Y) := by rw [conjTranspose_neg, hY]
  have h1 : invOneSub (-Y) * ((1 + Y) * (1 - X)) * invOneSub X = 1 := by
    calc invOneSub (-Y) * ((1 + Y) * (1 - X)) * invOneSub X
        = (invOneSub (-Y) * (1 - (-Y))) * ((1 - X) * invOneSub X) := by
          simp only [sub_neg_eq_add, Matrix.mul_assoc]
      _ = 1 := by rw [invOneSub_mul_one_sub hnegY, one_sub_mul_invOneSub hX, mul_one]
  have hmid : (1 - Y) * (1 + X) - (1 + Y) * (1 - X) = (2 : ℂ) • (X - Y) := by
    rw [sub_mul, add_mul, mul_add, mul_sub, mul_add, mul_sub]
    simp only [one_mul, mul_one, two_smul, smul_sub]
    abel
  unfold cayley
  rw [conjTranspose_mul, conjTranspose_add, conjTranspose_one, hY, invOneSub_conjTranspose hY]
  calc invOneSub (-Y) * (1 + -Y) * ((1 + X) * invOneSub X) - 1
      = invOneSub (-Y) * ((1 - Y) * (1 + X)) * invOneSub X -
          invOneSub (-Y) * ((1 + Y) * (1 - X)) * invOneSub X := by
        rw [h1]; simp only [sub_eq_add_neg, Matrix.mul_assoc]
    _ = invOneSub (-Y) * ((1 - Y) * (1 + X) - (1 + Y) * (1 - X)) * invOneSub X := by
        rw [← sub_mul, ← mul_sub]
    _ = (2 : ℂ) • (invOneSub (-Y) * (X - Y) * invOneSub X) := by
        rw [hmid, mul_smul_comm, smul_mul_assoc]

lemma invOneSub_sub_one {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) :
    invOneSub X - 1 = invOneSub X * X := by
  have h := invOneSub_mul_one_sub hX
  rw [mul_sub, mul_one] at h
  have h1 := eq_add_of_sub_eq h
  rw [add_comm] at h1
  exact sub_eq_iff_eq_add.mpr h1

/-- Exact second-order remainder bound for `(cayley Y)ᴴ * cayley X ≈ 1 + 2(X - Y)`. -/
lemma cayley_conj_linear_err {d : ℕ} {X Y : Mat (Fin d)} {M ε : ℝ}
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y)
    (hXM : OpBound X M) (hYM : OpBound Y M) (hXY : OpBound (X - Y) ε) :
    OpBound ((cayley Y)ᴴ * cayley X - (1 + (2 : ℂ) • (X - Y))) (4 * M * ε) := by
  have hnegY : (-Y)ᴴ = -(-Y) := by rw [conjTranspose_neg, hY]
  have hid : (cayley Y)ᴴ * cayley X - (1 + (2 : ℂ) • (X - Y)) =
      (2 : ℂ) • (-(invOneSub (-Y) * Y * (X - Y) * invOneSub X) +
        (X - Y) * invOneSub X * X) := by
    have hdiff := cayley_conj_sub_one hX hY
    have h1 : (cayley Y)ᴴ * cayley X - (1 + (2 : ℂ) • (X - Y)) =
        ((cayley Y)ᴴ * cayley X - 1) - (2 : ℂ) • (X - Y) := by abel
    rw [h1, hdiff, ← smul_sub]
    congr 1
    have hA : invOneSub (-Y) - 1 = -(invOneSub (-Y) * Y) := by
      rw [invOneSub_sub_one hnegY, mul_neg]
    have hB : invOneSub X - 1 = invOneSub X * X := invOneSub_sub_one hX
    calc invOneSub (-Y) * (X - Y) * invOneSub X - (X - Y)
        = (invOneSub (-Y) - 1) * (X - Y) * invOneSub X + (X - Y) * (invOneSub X - 1) := by
          simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
      _ = -(invOneSub (-Y) * Y * (X - Y) * invOneSub X) + (X - Y) * invOneSub X * X := by
          rw [hA, hB]; simp only [neg_mul, Matrix.mul_assoc]
  rw [hid]
  have hb1 : OpBound (-(invOneSub (-Y) * Y * (X - Y) * invOneSub X)) (M * ε) := by
    have h := opBound_neg (opBound_mul (opBound_mul (opBound_mul (opBound_invOneSub hnegY) hYM) hXY)
      (opBound_invOneSub hX))
    simpa [one_mul, mul_one] using h
  have hb2 : OpBound ((X - Y) * invOneSub X * X) (ε * M) := by
    have h := opBound_mul (opBound_mul hXY (opBound_invOneSub hX)) hXM
    simpa [mul_one] using h
  have hsum := opBound_smul (2 : ℂ) (opBound_add hb1 hb2)
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hnorm2] at hsum
  have hval : 2 * (M * ε + ε * M) = 4 * M * ε := by ring
  rwa [hval] at hsum

lemma cayley_conj_first_err {d : ℕ} {X Y : Mat (Fin d)} {ε : ℝ}
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (hXY : OpBound (X - Y) ε) :
    OpBound ((cayley Y)ᴴ * cayley X - 1) (2 * ε) := by
  have hnegY : (-Y)ᴴ = -(-Y) := by rw [conjTranspose_neg, hY]
  rw [cayley_conj_sub_one hX hY]
  have h := opBound_smul (2 : ℂ) (opBound_mul (opBound_mul (opBound_invOneSub hnegY) hXY)
    (opBound_invOneSub hX))
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  simpa [hnorm2, one_mul, mul_one] using h

/-- `n`-th power linearization bound for a unitary `R ≈ 1 + W`. -/
lemma unitary_pow_linear_err {d : ℕ} {R W : Mat (Fin d)} {a b : ℝ}
    (hR : Rᴴ * R = 1) (hRa : OpBound (R - 1) a) (hWa : OpBound W a)
    (hRW : OpBound (R - (1 + W)) b) (n : ℕ) :
    OpBound (R ^ n - (1 + (n : ℂ) • W)) ((n : ℝ) * b + (n : ℝ) ^ 2 * a ^ 2) := by
  induction n with
  | zero =>
    simpa using (opBound_zero (d := d))
  | succ n ih =>
    have hid : R ^ (n + 1) - (1 + ((n + 1 : ℕ) : ℂ) • W) =
        R * (R ^ n - (1 + (n : ℂ) • W)) + (R - (1 + W)) + (R - 1) * ((n : ℂ) • W) := by
      rw [pow_succ']
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, mul_sub, mul_add, sub_mul,
        mul_one, one_mul, mul_smul_comm, smul_sub]
      abel
    rw [hid]
    have h1 := opBound_mul (opBound_unitary hR) ih
    simp only [one_mul] at h1
    have h3 := opBound_mul hRa (opBound_smul (n : ℂ) hWa)
    have hnormn : ‖(n : ℂ)‖ = (n : ℝ) := by simp
    rw [hnormn] at h3
    have hcomb := opBound_add (opBound_add h1 hRW) h3
    refine opBound_mono hcomb ?_
    have ha : 0 ≤ a := hRa.1
    push_cast
    nlinarith [sq_nonneg a, Nat.cast_nonneg (α := ℝ) n]

/-! ### Section 2: Canonical Block Projections, Distinct Phases & Off-Block Coordinates -/

section Coordinates

variable {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d)

/-- Bijection between disjoint union `Σ j, Fin (r j)` and `Fin d`. -/
def blockEquiv : (Σ j : Fin m, Fin (r j)) ≃ Fin d :=
  Fintype.equivFinOfCardEq (by simp [hsum])

/-- Block label of basis index `a : Fin d`. -/
def blockOf (a : Fin d) : Fin m := ((blockEquiv r hsum).symm a).1

/-- Canonical block-diagonal rank-`r` projective measurement. -/
def canonProj (j : Fin m) : Mat (Fin d) :=
  diagonal fun a => if blockOf r hsum a = j then (1 : ℂ) else 0

lemma canonProj_isProjMeas : IsProjMeas r (canonProj r hsum) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [canonProj, isHermitian_diagonal_iff]
    intro a; split_ifs <;> simp
  · intro j
    ext a b
    simp only [canonProj, diagonal_mul_diagonal]
    by_cases hab : a = b
    · subst hab; simp only [diagonal_apply_eq]; split_ifs <;> simp
    · simp [diagonal_apply_ne _ hab]
  · intro i j hij
    ext a b
    simp only [canonProj, diagonal_mul_diagonal, zero_apply]
    by_cases hab : a = b
    · subst hab
      simp only [diagonal_apply_eq]
      by_cases h1 : blockOf r hsum a = i
      · simp [h1, hij]
      · simp [h1]
    · simp [diagonal_apply_ne _ hab]
  · ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp only [canonProj, diagonal_apply_eq, one_apply_eq]
      rw [sum_eq_single (blockOf r hsum a)]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · simp [canonProj, diagonal_apply_ne _ hab, one_apply_ne hab]
  · intro j
    simp only [canonProj, trace, diag_apply, diagonal_apply_eq]
    have hcard : (∑ a : Fin d, if blockOf r hsum a = j then (1 : ℂ) else 0) =
        ((univ.filter (fun a : Fin d => blockOf r hsum a = j)).card : ℂ) := by
      rw [sum_boole]
    rw [hcard]
    congr 1
    -- Count fiber via blockEquiv
    have hbij : (univ.filter (fun a : Fin d => blockOf r hsum a = j)).card = r j := by
      symm
      calc r j = (univ : Finset (Fin (r j))).card := by simp
        _ = (univ.filter (fun a : Fin d => blockOf r hsum a = j)).card := by
            refine Finset.card_bij (fun k _ => blockEquiv r hsum ⟨j, k⟩) ?_ ?_ ?_
            · intro k _; rw [mem_filter]; exact ⟨mem_univ _, by simp [blockOf]⟩
            · intro k₁ _ k₂ _ heq
              have hsig := (blockEquiv r hsum).injective heq
              exact eq_of_heq (Sigma.mk.inj hsig).2
            · intro a ha
              have hbj : ((blockEquiv r hsum).symm a).1 = j := (mem_filter.mp ha).2
              cases hs : (blockEquiv r hsum).symm a with
              | mk j' k' =>
                simp only [hs] at hbj
                subst hbj
                refine ⟨k', mem_univ _, ?_⟩
                change blockEquiv r hsum ⟨j', k'⟩ = a
                rw [← hs, Equiv.apply_symm_apply]
    exact hbij

/-- Ordered off-block index pairs `(a, b)` with `blockOf a < blockOf b`. -/
abbrev OffPair := { p : Fin d × Fin d // blockOf r hsum p.1 < blockOf r hsum p.2 }

/-- Real tangent coordinates of the flag manifold: `OffPair × Fin 2`. -/
abbrev CoordIdx := OffPair r hsum × Fin 2

lemma card_coordIdx : Fintype.card (CoordIdx r hsum) = paramDim d r := by
  have h1 : Fintype.card (CoordIdx r hsum) = 2 * Fintype.card (OffPair r hsum) := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  rw [h1]
  have hoff : Fintype.card (OffPair r hsum) =
      ∑ j : Fin m, ∑ k : Fin m, if j < k then r j * r k else 0 := by
    -- Reindex via blockEquiv × blockEquiv
    let e : (Σ j : Fin m, Fin (r j)) × (Σ k : Fin m, Fin (r k)) ≃ Fin d × Fin d :=
      Equiv.prodCongr (blockEquiv r hsum) (blockEquiv r hsum)
    have hcard : Fintype.card (OffPair r hsum) =
        (univ.filter fun p : (Σ j : Fin m, Fin (r j)) × (Σ k : Fin m, Fin (r k)) =>
          p.1.1 < p.2.1).card := by
      rw [Fintype.card_subtype]
      refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
      · intro p hp
        rw [mem_filter] at hp ⊢
        refine ⟨mem_univ _, ?_⟩
        simpa [e, blockOf] using hp.2
      · intro p₁ _ p₂ _ h; exact e.symm.injective h
      · intro q hq
        rw [mem_filter] at hq
        refine ⟨e q, ?_, by simp⟩
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        simpa [e, blockOf] using hq.2
    rw [hcard, Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    by_cases hjk : j < k
    · simp [hjk]
    · simp [hjk]
  rw [hoff, paramDim_eq_twice_cross r hsum]
  have hsplit : ∀ j k : Fin m,
      (if j ≠ k then r j * r k else 0) =
      (if j < k then r j * r k else 0) + (if k < j then r j * r k else 0) := by
    intro j k
    rcases lt_trichotomy j k with h | rfl | h
    · simp [h.ne, h, h.not_gt]
    · simp
    · simp [h.ne', h, h.not_gt]
  simp_rw [hsplit, sum_add_distrib]
  have hswap : (∑ j : Fin m, ∑ k : Fin m, if k < j then r j * r k else 0) =
      ∑ j : Fin m, ∑ k : Fin m, if j < k then r j * r k else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by split_ifs <;> ring
  rw [hswap, two_mul]

/-- Skew-Hermitian off-block basis matrix for coordinate `c : CoordIdx`. -/
def basisMat (c : CoordIdx r hsum) : Mat (Fin d) :=
  let a := c.1.val.1
  let b := c.1.val.2
  if c.2 = 0 then
    Matrix.of fun i j => (if i = a ∧ j = b then (1 : ℂ) else 0) - (if i = b ∧ j = a then 1 else 0)
  else
    Matrix.of fun i j => Complex.I * ((if i = a ∧ j = b then (1 : ℂ) else 0) + (if i = b ∧ j = a then 1 else 0))

lemma basisMat_skew (c : CoordIdx r hsum) : (basisMat r hsum c)ᴴ = -basisMat r hsum c := by
  have hne : c.1.val.1 ≠ c.1.val.2 := fun h => by
    have := c.1.property; rw [h] at this; exact lt_irrefl _ this
  ext i j
  unfold basisMat
  split_ifs with h0
  · simp only [conjTranspose_apply, neg_apply, of_apply, star_sub]
    by_cases h1 : i = c.1.val.1 ∧ j = c.1.val.2
    · rcases h1 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
    · by_cases h2 : i = c.1.val.2 ∧ j = c.1.val.1
      · rcases h2 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
      · have h1' : ¬ (j = c.1.val.1 ∧ i = c.1.val.2) := fun ⟨h3, h4⟩ => h2 ⟨h4, h3⟩
        have h2' : ¬ (j = c.1.val.2 ∧ i = c.1.val.1) := fun ⟨h3, h4⟩ => h1 ⟨h4, h3⟩
        simp [h1, h2, h1', h2']
  · simp only [conjTranspose_apply, neg_apply, of_apply, map_mul, Complex.star_def, Complex.conj_I,
      map_add]
    by_cases h1 : i = c.1.val.1 ∧ j = c.1.val.2
    · rcases h1 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
    · by_cases h2 : i = c.1.val.2 ∧ j = c.1.val.1
      · rcases h2 with ⟨rfl, rfl⟩; simp [hne, hne.symm]
      · have h1' : ¬ (j = c.1.val.1 ∧ i = c.1.val.2) := fun ⟨h3, h4⟩ => h2 ⟨h4, h3⟩
        have h2' : ¬ (j = c.1.val.2 ∧ i = c.1.val.1) := fun ⟨h3, h4⟩ => h1 ⟨h4, h3⟩
        simp [h1, h2, h1', h2']

/-- Linear map from real coordinate vectors `x : CoordIdx → ℝ` to skew-Hermitian off-block matrices. -/
def skewMat (x : CoordIdx r hsum → ℝ) : Mat (Fin d) :=
  ∑ c : CoordIdx r hsum, (x c : ℂ) • basisMat r hsum c

lemma skewMat_skew (x : CoordIdx r hsum → ℝ) : (skewMat r hsum x)ᴴ = -skewMat r hsum x := by
  unfold skewMat
  rw [conjTranspose_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, basisMat_skew, smul_neg]

lemma skewMat_sub (x y : CoordIdx r hsum → ℝ) :
    skewMat r hsum x - skewMat r hsum y = skewMat r hsum (fun c => x c - y c) := by
  unfold skewMat
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  push_cast; rw [sub_smul]

lemma skewMat_entry_off (x : CoordIdx r hsum → ℝ) (p : OffPair r hsum) :
    skewMat r hsum x p.val.1 p.val.2 = (x (p, 0) : ℂ) + Complex.I * (x (p, 1) : ℂ) := by
  have hne : p.val.1 ≠ p.val.2 := fun h => by
    have := p.property; rw [h] at this; exact lt_irrefl _ this
  have hnotgt : ¬ (blockOf r hsum p.val.2 < blockOf r hsum p.val.1) := lt_asymm p.property
  unfold skewMat
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  rw [sum_eq_single p]
  · rw [Fin.sum_univ_two]
    simp only [smul_apply, smul_eq_mul, basisMat, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, of_apply, and_self, hne, hne.symm, sub_zero, add_zero,
      mul_one, mul_comm (x (p, 1) : ℂ) Complex.I]
  · intro q _ hqp
    refine sum_eq_zero fun t _ => ?_
    simp only [smul_apply, smul_eq_mul, basisMat]
    have hnot1 : ¬ (p.val.1 = q.val.1 ∧ p.val.2 = q.val.2) := by
      rintro ⟨h1, h2⟩
      exact hqp (Subtype.ext (Prod.ext h1.symm h2.symm))
    have hnot2 : ¬ (p.val.1 = q.val.2 ∧ p.val.2 = q.val.1) := by
      rintro ⟨h1, h2⟩
      have hq := q.property
      rw [← h1, ← h2] at hq
      exact hnotgt hq
    split_ifs <;> simp [hnot1, hnot2]
  · simp

lemma skewMat_entry_diag_block (x : CoordIdx r hsum → ℝ) (a b : Fin d)
    (heq : blockOf r hsum a = blockOf r hsum b) :
    skewMat r hsum x a b = 0 := by
  unfold skewMat
  rw [Matrix.sum_apply]
  refine sum_eq_zero fun c _ => ?_
  have hlt := c.1.property
  have hnot1 : ¬ (a = c.1.val.1 ∧ b = c.1.val.2) := by
    rintro ⟨rfl, rfl⟩; exact lt_irrefl _ (heq ▸ hlt)
  have hnot2 : ¬ (a = c.1.val.2 ∧ b = c.1.val.1) := by
    rintro ⟨rfl, rfl⟩; exact lt_irrefl _ (heq ▸ hlt)
  simp only [smul_apply, smul_eq_mul, basisMat]
  split_ifs <;> simp [hnot1, hnot2]

/-- Frobenius bound on `skewMat x`: `OpBound (skewMat x) (√(2 * q) * B)` whenever `∀ c, |x c| ≤ B`. -/
lemma opBound_skewMat (x : CoordIdx r hsum → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hx : ∀ c, |x c| ≤ B) :
    OpBound (skewMat r hsum x) (Real.sqrt (2 * (paramDim d r : ℝ)) * B) := by
  refine opBound_mono (opBound_frob (skewMat r hsum x)) ?_
  have hsq : ∑ i : Fin d, ∑ j : Fin d, ‖skewMat r hsum x i j‖ ^ 2 ≤
      2 * (paramDim d r : ℝ) * B ^ 2 := by
    -- Split pairs (i, j) by blockOf i vs blockOf j
    have hsplit : ∀ i j : Fin d,
        ‖skewMat r hsum x i j‖ ^ 2 =
        (if blockOf r hsum i < blockOf r hsum j then ‖skewMat r hsum x i j‖ ^ 2 else 0) +
        (if blockOf r hsum j < blockOf r hsum i then ‖skewMat r hsum x i j‖ ^ 2 else 0) := by
      intro i j
      rcases lt_trichotomy (blockOf r hsum i) (blockOf r hsum j) with h | h | h
      · rw [if_pos h, if_neg h.not_gt, add_zero]
      · rw [skewMat_entry_diag_block r hsum x i j h, h, if_neg (lt_irrefl _)]
        rw [norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
      · rw [if_neg h.not_gt, if_pos h, zero_add]
    have hsum_split : ∑ i : Fin d, ∑ j : Fin d, ‖skewMat r hsum x i j‖ ^ 2 =
        (∑ i : Fin d, ∑ j : Fin d,
          if blockOf r hsum i < blockOf r hsum j then ‖skewMat r hsum x i j‖ ^ 2 else 0) +
        (∑ i : Fin d, ∑ j : Fin d,
          if blockOf r hsum j < blockOf r hsum i then ‖skewMat r hsum x i j‖ ^ 2 else 0) := by
      calc ∑ i : Fin d, ∑ j : Fin d, ‖skewMat r hsum x i j‖ ^ 2
          = ∑ i : Fin d, ∑ j : Fin d,
              ((if blockOf r hsum i < blockOf r hsum j then ‖skewMat r hsum x i j‖ ^ 2 else 0) +
               (if blockOf r hsum j < blockOf r hsum i then ‖skewMat r hsum x i j‖ ^ 2 else 0)) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsplit i j
        _ = _ := by simp_rw [sum_add_distrib]
    rw [hsum_split]
    have hskew_norm : ∀ i j : Fin d, ‖skewMat r hsum x j i‖ = ‖skewMat r hsum x i j‖ := by
      intro i j
      have h := congrFun (congrFun (skewMat_skew r hsum x) i) j
      simp only [conjTranspose_apply, neg_apply] at h
      have h1 : ‖star (skewMat r hsum x j i)‖ = ‖-(skewMat r hsum x i j)‖ := congrArg norm h
      simpa using h1
    have hsym : (∑ i : Fin d, ∑ j : Fin d,
          if blockOf r hsum j < blockOf r hsum i then ‖skewMat r hsum x i j‖ ^ 2 else 0) =
        ∑ i : Fin d, ∑ j : Fin d,
          if blockOf r hsum i < blockOf r hsum j then ‖skewMat r hsum x i j‖ ^ 2 else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hskew_norm]
    rw [hsym, ← two_mul]
    -- Bound the upper-triangle sum over OffPair
    have hupper : (∑ i : Fin d, ∑ j : Fin d,
          if blockOf r hsum i < blockOf r hsum j then ‖skewMat r hsum x i j‖ ^ 2 else 0) =
        ∑ p : OffPair r hsum, ((x (p, 0)) ^ 2 + (x (p, 1)) ^ 2) := by
      rw [← Fintype.sum_prod_type (f := fun p : Fin d × Fin d =>
        if blockOf r hsum p.1 < blockOf r hsum p.2 then ‖skewMat r hsum x p.1 p.2‖ ^ 2 else 0)]
      rw [← sum_filter]
      refine Finset.sum_bij (fun p _ => p.val) (fun p _ => mem_filter.mpr ⟨mem_univ _, p.property⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun q hq => ⟨⟨q, (mem_filter.mp hq).2⟩, mem_univ _, rfl⟩) (fun p _ => ?_) |>.symm
      rw [skewMat_entry_off]
      have hre : ((x (p, 0) : ℂ) + Complex.I * (x (p, 1) : ℂ)).re = x (p, 0) := by simp
      have him : ((x (p, 0) : ℂ) + Complex.I * (x (p, 1) : ℂ)).im = x (p, 1) := by simp
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq, sq]
    rw [hupper]
    have hbound : ∑ p : OffPair r hsum, ((x (p, 0)) ^ 2 + (x (p, 1)) ^ 2) ≤
        ∑ p : OffPair r hsum, (2 * B ^ 2) := by
      refine sum_le_sum fun p _ => ?_
      have h0 : (x (p, 0)) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx (p, 0)) 2
      have h1 : (x (p, 1)) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx (p, 1)) 2
      linarith
    have hcard_off : 2 * (Fintype.card (OffPair r hsum) : ℝ) = (paramDim d r : ℝ) := by
      have h := card_coordIdx r hsum
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm] at h
      exact_mod_cast h
    calc 2 * ∑ p : OffPair r hsum, ((x (p, 0)) ^ 2 + (x (p, 1)) ^ 2)
        ≤ 2 * ∑ _p : OffPair r hsum, (2 * B ^ 2) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = 2 * ((Fintype.card (OffPair r hsum) : ℝ) * (2 * B ^ 2)) := by simp
      _ = 2 * (2 * (Fintype.card (OffPair r hsum) : ℝ)) * B ^ 2 := by ring
      _ = 2 * (paramDim d r : ℝ) * B ^ 2 := by rw [hcard_off]
  calc Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖skewMat r hsum x i j‖ ^ 2)
      ≤ Real.sqrt (2 * (paramDim d r : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 * (paramDim d r : ℝ)) * Real.sqrt (B ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (2 * (paramDim d r : ℝ)) * B := by rw [Real.sqrt_sq hB]

/-- Distinct unit-circle roots of unity `z_j = exp(2π i j / m)`. -/
def rootPhase (m : ℕ) (j : Fin m) : ℂ :=
  Complex.exp (((2 * Real.pi * (j.val : ℝ) / (m : ℝ)) : ℝ) * Complex.I)

lemma rootPhase_norm (m : ℕ) (j : Fin m) : ‖rootPhase m j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma rootPhase_injective (m : ℕ) : Function.Injective (rootPhase m) := by
  intro j k hjk
  rw [rootPhase, rootPhase, Complex.exp_eq_exp_iff_exists_int] at hjk
  obtain ⟨n, hn⟩ := hjk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (Fin.pos j).ne' |>.trans_le le_rfl)
  -- Take imaginary parts
  have him : 2 * Real.pi * (j.val : ℝ) / (m : ℝ) =
      2 * Real.pi * (k.val : ℝ) / (m : ℝ) + (n : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hn
    have h2pi : ((2 * (Real.pi : ℂ)) * Complex.I) = (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [show (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by
      push_cast; ring] at hn
    have h' := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at h'
    exact h'
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : ((j.val : ℝ) - (k.val : ℝ)) / (m : ℝ) = (n : ℝ) := by
    have h1 : 2 * Real.pi * (((j.val : ℝ) - (k.val : ℝ)) / (m : ℝ)) =
        2 * Real.pi * (j.val : ℝ) / (m : ℝ) - 2 * Real.pi * (k.val : ℝ) / (m : ℝ) := by ring
    have : 2 * Real.pi * (((j.val : ℝ) - (k.val : ℝ)) / (m : ℝ)) = 2 * Real.pi * (n : ℝ) := by
      linarith
    exact mul_left_cancel₀ hpi this
  have hlt1 : |((j.val : ℝ) - (k.val : ℝ)) / (m : ℝ)| < 1 := by
    rw [abs_div, abs_of_pos hm_pos, div_lt_one hm_pos, abs_lt]
    have hj : (j.val : ℝ) < (m : ℝ) := by exact_mod_cast j.isLt
    have hk : (k.val : ℝ) < (m : ℝ) := by exact_mod_cast k.isLt
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  rw [hdiv] at hlt1
  have hn0 : n = 0 := by
    have h1 : |(n : ℤ)| < 1 := by exact_mod_cast hlt1
    exact Int.abs_lt_one_iff.mp h1
  subst hn0
  simp only [Int.cast_zero, div_eq_zero_iff, hm_pos.ne', or_false, sub_eq_zero] at hdiv
  exact Fin.ext (by exact_mod_cast hdiv)

/-- Conjugated canonical projective measurement `P_X j = cayley X * canonProj j * (cayley X)ᴴ`. -/
def conjProj (x : CoordIdx r hsum → ℝ) (j : Fin m) : Mat (Fin d) :=
  cayley (skewMat r hsum x) * canonProj r hsum j * (cayley (skewMat r hsum x))ᴴ

lemma conjProj_isProjMeas (x : CoordIdx r hsum → ℝ) : IsProjMeas r (conjProj r hsum x) := by
  let U := cayley (skewMat r hsum x)
  have hUl : Uᴴ * U = 1 := cayley_unitary_left (skewMat_skew r hsum x)
  have hUr : U * Uᴴ = 1 := cayley_unitary_right (skewMat_skew r hsum x)
  have hc := canonProj_isProjMeas r hsum
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change (U * canonProj r hsum j * Uᴴ)ᴴ = U * canonProj r hsum j * Uᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hc.1 j).eq,
      Matrix.mul_assoc]
  · intro j
    change (U * canonProj r hsum j * Uᴴ) * (U * canonProj r hsum j * Uᴴ) = _
    calc U * canonProj r hsum j * Uᴴ * (U * canonProj r hsum j * Uᴴ)
        = U * canonProj r hsum j * (Uᴴ * U) * canonProj r hsum j * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (canonProj r hsum j * canonProj r hsum j) * Uᴴ := by
          rw [hUl, mul_one]; simp only [Matrix.mul_assoc]
      _ = U * canonProj r hsum j * Uᴴ := by rw [hc.2.1 j]
  · intro i j hij
    change (U * canonProj r hsum i * Uᴴ) * (U * canonProj r hsum j * Uᴴ) = 0
    calc U * canonProj r hsum i * Uᴴ * (U * canonProj r hsum j * Uᴴ)
        = U * canonProj r hsum i * (Uᴴ * U) * canonProj r hsum j * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (canonProj r hsum i * canonProj r hsum j) * Uᴴ := by
          rw [hUl, mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hc.2.2.1 i j hij, mul_zero, zero_mul]
  · change ∑ j, U * canonProj r hsum j * Uᴴ = 1
    rw [← sum_mul, ← mul_sum, hc.2.2.2.1, mul_one, hUr]
  · intro j
    change (U * canonProj r hsum j * Uᴴ).trace = (r j : ℂ)
    rw [Matrix.trace_mul_cycle, hUl, one_mul, hc.2.2.2.2 j]

/-- Diagonal base phase unitary `U₀ = phaseUnitary (rootPhase m) canonProj`. -/
def basePhaseU : Mat (Fin d) :=
  diagonal fun a => rootPhase m (blockOf r hsum a)

lemma phaseUnitary_canonProj :
    phaseUnitary (rootPhase m) (canonProj r hsum) = basePhaseU r hsum := by
  ext a b
  unfold phaseUnitary canonProj basePhaseU
  rw [Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab
    simp only [smul_apply, smul_eq_mul, diagonal_apply_eq]
    rw [sum_eq_single (blockOf r hsum a)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · simp [diagonal_apply_ne _ hab]

lemma phaseUnitary_conjProj (x : CoordIdx r hsum → ℝ) :
    phaseUnitary (rootPhase m) (conjProj r hsum x) =
      cayley (skewMat r hsum x) * basePhaseU r hsum * (cayley (skewMat r hsum x))ᴴ := by
  unfold phaseUnitary conjProj
  rw [← phaseUnitary_canonProj r hsum]
  unfold phaseUnitary
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_smul_comm, smul_mul_assoc]

lemma basePhaseU_unitary_left : (basePhaseU r hsum)ᴴ * basePhaseU r hsum = 1 := by
  rw [← phaseUnitary_canonProj r hsum]
  exact (phaseUnitary_unitary (canonProj_isProjMeas r hsum) (rootPhase m) (rootPhase_norm m)).1

lemma basePhaseU_unitary_right : basePhaseU r hsum * (basePhaseU r hsum)ᴴ = 1 := by
  rw [← phaseUnitary_canonProj r hsum]
  exact (phaseUnitary_unitary (canonProj_isProjMeas r hsum) (rootPhase m) (rootPhase_norm m)).2

/-- Relative phase gap `ω p = conj(z_{block a}) * z_{block b} - 1` for off-block pair `p`. -/
def relPhaseGap (p : OffPair r hsum) : ℂ :=
  star (rootPhase m (blockOf r hsum p.val.1)) * rootPhase m (blockOf r hsum p.val.2) - 1

lemma relPhaseGap_ne_zero (p : OffPair r hsum) : relPhaseGap r hsum p ≠ 0 := by
  intro h0
  have h1 : star (rootPhase m (blockOf r hsum p.val.1)) * rootPhase m (blockOf r hsum p.val.2) = 1 :=
    sub_eq_zero.mp h0
  have h2 : rootPhase m (blockOf r hsum p.val.1) *
      (star (rootPhase m (blockOf r hsum p.val.1)) * rootPhase m (blockOf r hsum p.val.2)) =
      rootPhase m (blockOf r hsum p.val.1) := by rw [h1, mul_one]
  have hunit : rootPhase m (blockOf r hsum p.val.1) * star (rootPhase m (blockOf r hsum p.val.1)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, rootPhase_norm]
    norm_num
  rw [← mul_assoc, hunit, one_mul] at h2
  have heq := rootPhase_injective m h2
  exact (lt_irrefl _) (heq ▸ p.property)

/-- Residual unitary `R(x, y) = U₀ᴴ * cayley(Y)ᴴ * U(x) * cayley(Y)` for target `x` and estimate `y`. -/
def residualU (x y : CoordIdx r hsum → ℝ) : Mat (Fin d) :=
  (basePhaseU r hsum)ᴴ * (cayley (skewMat r hsum y))ᴴ *
    phaseUnitary (rootPhase m) (conjProj r hsum x) * cayley (skewMat r hsum y)

lemma residualU_unitary (x y : CoordIdx r hsum → ℝ) :
    (residualU r hsum x y)ᴴ * residualU r hsum x y = 1 := by
  let U₀ := basePhaseU r hsum
  let Ay := cayley (skewMat r hsum y)
  let Ux := phaseUnitary (rootPhase m) (conjProj r hsum x)
  have hU₀ : U₀ᴴ * U₀ = 1 := basePhaseU_unitary_left r hsum
  have hAy : Ayᴴ * Ay = 1 := cayley_unitary_left (skewMat_skew r hsum y)
  have hAyr : Ay * Ayᴴ = 1 := cayley_unitary_right (skewMat_skew r hsum y)
  have hUx : Uxᴴ * Ux = 1 :=
    (phaseUnitary_unitary (conjProj_isProjMeas r hsum x) (rootPhase m) (rootPhase_norm m)).1
  change (U₀ᴴ * Ayᴴ * Ux * Ay)ᴴ * (U₀ᴴ * Ayᴴ * Ux * Ay) = 1
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  calc Ayᴴ * (Uxᴴ * (Ay * (U₀ * (U₀ᴴ * (Ayᴴ * (Ux * Ay))))))
      = Ayᴴ * (Uxᴴ * (Ay * ((U₀ * U₀ᴴ) * (Ayᴴ * (Ux * Ay))))) := by simp only [Matrix.mul_assoc]
    _ = Ayᴴ * (Uxᴴ * ((Ay * Ayᴴ) * (Ux * Ay))) := by
        rw [basePhaseU_unitary_right r hsum, one_mul]; simp only [Matrix.mul_assoc]
    _ = Ayᴴ * ((Uxᴴ * Ux) * Ay) := by rw [hAyr, one_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hUx, one_mul, hAy]

/-- Probe unit vector `ϕ_c = (|a⟩ + ζ_c |b⟩) / √2` extracting coordinate `c` from `R(x, y)^n`. -/
def probePhase (c : CoordIdx r hsum) : ℂ :=
  let ω := relPhaseGap r hsum c.1
  if c.2 = 0 then star ω / (‖ω‖ : ℂ) else -Complex.I * star ω / (‖ω‖ : ℂ)

lemma probePhase_norm (c : CoordIdx r hsum) : ‖probePhase r hsum c‖ = 1 := by
  unfold probePhase
  set ω := relPhaseGap r hsum c.1
  have hω : ‖ω‖ ≠ 0 := norm_ne_zero_iff.mpr (relPhaseGap_ne_zero r hsum c.1)
  split_ifs
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr (relPhaseGap_ne_zero r hsum c.1)),
      norm_star, div_self hω]
  · rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_star,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr (relPhaseGap_ne_zero r hsum c.1)),
      div_self hω]

def probeVec (c : CoordIdx r hsum) : Fin d → ℂ :=
  let a := c.1.val.1
  let b := c.1.val.2
  fun i => ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    ((if i = a then (1 : ℂ) else 0) + probePhase r hsum c * (if i = b then (1 : ℂ) else 0))

lemma probeVec_normSq (c : CoordIdx r hsum) : normSq (probeVec r hsum c) = 1 := by
  have hne : c.1.val.1 ≠ c.1.val.2 := fun h => by
    have := c.1.property; rw [h] at this; exact lt_irrefl _ this
  unfold normSq probeVec
  have hterm : ∀ i : Fin d,
      ‖((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((if i = c.1.val.1 then (1 : ℂ) else 0) +
          probePhase r hsum c * (if i = c.1.val.2 then (1 : ℂ) else 0))‖ ^ 2 =
      if i = c.1.val.1 then (1 / 2 : ℝ) else if i = c.1.val.2 then (1 / 2 : ℝ) else 0 := by
    intro i
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow,
      one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    by_cases h1 : i = c.1.val.1
    · subst h1; simp [hne]
    · by_cases h2 : i = c.1.val.2
      · subst h2; simp [h1, probePhase_norm]
      · simp [h1, h2]
  simp_rw [hterm]
  rw [← add_sum_erase univ _ (mem_univ c.1.val.1)]
  simp only [↓reduceIte]
  rw [sum_eq_single c.1.val.2]
  · simp [hne.symm]; norm_num
  · intro i hi_mem hi
    have h1 : i ≠ c.1.val.1 := (mem_erase.mp hi_mem).1
    simp [h1, hi]
  · intro h; exact absurd (mem_erase.mpr ⟨hne.symm, mem_univ _⟩) h

/-- Exact linear-response probability formula for measuring `|a⟩` after `R(x, y)^n |ϕ_c⟩`. -/
lemma probe_prob_approx (x y : CoordIdx r hsum → ℝ) (c : CoordIdx r hsum) (n : ℕ)
    {r₀ ρ : ℝ} (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ ρ)
    (hx : ∀ c', |x c'| ≤ r₀) (hy : ∀ c', |y c'| ≤ r₀)
    (hxy : ∀ c', |x c' - y c'| ≤ ρ) :
    let q := (paramDim d r : ℝ)
    let M := Real.sqrt (2 * q) * r₀
    let ε := Real.sqrt (2 * q) * ρ
    let err_op := (n : ℝ) * (8 * M * ε + 4 * ε ^ 2) + (n : ℝ) ^ 2 * (4 * ε) ^ 2
    |‖((residualU r hsum x y ^ n).mulVec (probeVec r hsum c)) c.1.val.1‖ ^ 2 -
      (1 / 2 + 2 * (n : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c))| ≤
      (2 + 4 * (n : ℝ) * ε) * err_op + (1 / 2) * (4 * (n : ℝ) * ε) ^ 2 := by
  intro q M ε err_op
  let X := skewMat r hsum x
  let Y := skewMat r hsum y
  let Δ := X - Y
  let U₀ := basePhaseU r hsum
  let Q := (cayley Y)ᴴ * cayley X
  let W := (2 : ℂ) • (U₀ᴴ * Δ * U₀ - Δ)
  have hX : Xᴴ = -X := skewMat_skew r hsum x
  have hY : Yᴴ = -Y := skewMat_skew r hsum y
  have hXM : OpBound X M := opBound_skewMat r hsum x hr₀ hx
  have hYM : OpBound Y M := opBound_skewMat r hsum y hr₀ hy
  have hΔε : OpBound Δ ε := by
    change OpBound (skewMat r hsum x - skewMat r hsum y) _
    rw [skewMat_sub]; exact opBound_skewMat r hsum _ hρ hxy
  have hQ_eq : residualU r hsum x y = U₀ᴴ * Q * U₀ * Qᴴ := by
    unfold residualU
    rw [phaseUnitary_conjProj r hsum x]
    have hQh : Qᴴ = (cayley X)ᴴ * cayley Y := by
      simp only [Q, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hQh]
    simp only [Q, U₀, X, Y, Matrix.mul_assoc]
  -- Operator bounds on Q - 1, Qᴴ - 1, R - 1, W, R - (1 + W)
  have hQ1 : OpBound (Q - 1) (2 * ε) := cayley_conj_first_err hX hY hΔε
  have hQh_eq : Qᴴ = (cayley X)ᴴ * cayley Y := by
    simp only [Q, conjTranspose_mul, conjTranspose_conjTranspose]
  have hΔneg : OpBound (Y - X) ε := by
    have : Y - X = -Δ := by simp [Δ]
    rw [this]; exact opBound_neg hΔε
  have hQh1 : OpBound (Qᴴ - 1) (2 * ε) := by
    rw [hQh_eq]; exact cayley_conj_first_err hY hX hΔneg
  have hU₀l : U₀ᴴ * U₀ = 1 := basePhaseU_unitary_left r hsum
  have hU₀r : U₀ * U₀ᴴ = 1 := basePhaseU_unitary_right r hsum
  have hU₀_op : OpBound U₀ 1 := opBound_unitary hU₀l
  have hU₀h_op : OpBound U₀ᴴ 1 := opBound_unitary (by rw [conjTranspose_conjTranspose]; exact hU₀r)
  have hQh_op : OpBound Qᴴ 1 := by
    rw [hQh_eq]
    have h := opBound_mul (opBound_unitary (by rw [conjTranspose_conjTranspose]; exact cayley_unitary_right hX))
      (opBound_unitary (cayley_unitary_left hY))
    simpa using h
  have hR1 : OpBound (residualU r hsum x y - 1) (4 * ε) := by
    have hid : residualU r hsum x y - 1 = U₀ᴴ * (Q - 1) * U₀ * Qᴴ + (Qᴴ - 1) := by
      rw [hQ_eq, mul_sub, sub_mul, sub_mul, mul_one, hU₀l, one_mul]
      abel
    rw [hid]
    have h1 := opBound_mul (opBound_mul (opBound_mul hU₀h_op hQ1) hU₀_op) hQh_op
    simp only [one_mul, mul_one] at h1
    have h2 := opBound_add h1 hQh1
    rwa [show 2 * ε + 2 * ε = 4 * ε by ring] at h2
  have hW_op : OpBound W (4 * ε) := by
    have h1 := opBound_mul (opBound_mul hU₀h_op hΔε) hU₀_op
    simp only [one_mul, mul_one] at h1
    have h2 := opBound_smul (2 : ℂ) (opBound_sub h1 hΔε)
    have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hnorm2] at h2
    rwa [show 2 * (ε + ε) = 4 * ε by ring] at h2
  have hRW : OpBound (residualU r hsum x y - (1 + W)) (8 * M * ε + 4 * ε ^ 2) := by
    have hE1 : OpBound (Q - (1 + (2 : ℂ) • Δ)) (4 * M * ε) :=
      cayley_conj_linear_err hX hY hXM hYM hΔε
    have hE2 : OpBound (Qᴴ - (1 - (2 : ℂ) • Δ)) (4 * M * ε) := by
      rw [hQh_eq]
      have h := cayley_conj_linear_err hY hX hYM hXM hΔneg
      have hsub : 1 + (2 : ℂ) • (Y - X) = 1 - (2 : ℂ) • Δ := by
        simp only [Δ, smul_sub]; abel
      rwa [hsub] at h
    have hid : residualU r hsum x y - (1 + W) =
        U₀ᴴ * (Q - (1 + (2 : ℂ) • Δ)) * U₀ + (Qᴴ - (1 - (2 : ℂ) • Δ)) +
        U₀ᴴ * (Q - 1) * U₀ * (Qᴴ - 1) := by
      rw [hQ_eq]
      simp only [W, smul_sub, mul_sub, sub_mul, mul_add, add_mul, mul_one,
        mul_smul_comm, smul_mul_assoc]
      have h1 : U₀ᴴ * U₀ = 1 := hU₀l
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U₀ᴴ U₀, h1, one_mul]
      abel
    rw [hid]
    have hb1 := opBound_mul (opBound_mul hU₀h_op hE1) hU₀_op
    simp only [one_mul, mul_one] at hb1
    have hb3 := opBound_mul (opBound_mul (opBound_mul hU₀h_op hQ1) hU₀_op) hQh1
    simp only [one_mul, mul_one] at hb3
    have hcomb := opBound_add (opBound_add hb1 hE2) hb3
    refine opBound_mono hcomb ?_; ring_nf; linarith
  -- Apply unitary_pow_linear_err
  have hpow : OpBound (residualU r hsum x y ^ n - (1 + (n : ℂ) • W)) err_op :=
    unitary_pow_linear_err (residualU_unitary r hsum x y) hR1 hW_op hRW n
  -- Evaluate coordinate a = c.1.val.1 of (1 + n • W) *ᵥ probeVec c
  let a := c.1.val.1
  let b := c.1.val.2
  let ϕ := probeVec r hsum c
  have hne : a ≠ b := fun h => by
    have := c.1.property; dsimp only [a, b] at h; rw [h] at this; exact lt_irrefl _ this
  have hW_aa : W a a = 0 := by
    have hΔaa : Δ a a = 0 := by
      change (skewMat r hsum x - skewMat r hsum y) a a = 0
      rw [skewMat_sub]; exact skewMat_entry_diag_block r hsum _ a a rfl
    simp only [W, smul_apply, sub_apply, smul_eq_mul, U₀, basePhaseU, diagonal_conjTranspose,
      diagonal_mul, mul_diagonal, hΔaa, mul_zero]
    ring
  have hW_ab : W a b = 2 * relPhaseGap r hsum c.1 *
      ((x (c.1, 0) - y (c.1, 0) : ℝ) + Complex.I * (x (c.1, 1) - y (c.1, 1) : ℝ)) := by
    have hΔab : Δ a b = ((x (c.1, 0) - y (c.1, 0) : ℝ) : ℂ) +
        Complex.I * ((x (c.1, 1) - y (c.1, 1) : ℝ) : ℂ) := by
      change (skewMat r hsum x - skewMat r hsum y) a b = _
      rw [skewMat_sub, skewMat_entry_off]
    simp only [W, smul_apply, sub_apply, smul_eq_mul, U₀, basePhaseU, diagonal_conjTranspose,
      diagonal_mul, mul_diagonal, relPhaseGap, hΔab, Pi.star_apply]
    dsimp only [a, b]
    ring
  have hlin_val : ((1 + (n : ℂ) • W).mulVec ϕ) a =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + (n : ℂ) * probePhase r hsum c * W a b) := by
    rw [add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hϕa : ϕ a = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      simp [ϕ, probeVec, a, b, hne]
    have hWϕ : (W.mulVec ϕ) a = ((1 / Real.sqrt 2 : ℝ) : ℂ) * (probePhase r hsum c * W a b) := by
      simp only [mulVec, dotProduct, ϕ, probeVec]
      change ∑ j : Fin d, W a j * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((if j = a then (1 : ℂ) else 0) + probePhase r hsum c * (if j = b then 1 else 0))) = _
      have hsplit : ∀ j : Fin d,
          W a j * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            ((if j = a then (1 : ℂ) else 0) + probePhase r hsum c * (if j = b then 1 else 0))) =
          (if j = a then W a a * ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0) +
          (if j = b then W a b * (((1 / Real.sqrt 2 : ℝ) : ℂ) * probePhase r hsum c) else 0) := by
        intro j
        by_cases h1 : j = a
        · subst h1; rw [if_pos rfl, if_neg hne, if_pos rfl, if_neg hne]; ring
        · by_cases h2 : j = b
          · subst h2; rw [if_neg h1, if_pos rfl, if_neg h1, if_pos rfl]; ring
          · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
      simp_rw [hsplit, sum_add_distrib, hW_aa, zero_mul, ite_self, sum_const_zero, zero_add]
      rw [sum_eq_single b]
      · rw [if_pos rfl]; ring
      · intro j _ hjb; rw [if_neg hjb]
      · intro h; exact absurd (mem_univ b) h
    rw [hϕa, hWϕ]; ring
  -- Compute Re (probePhase c * W a b) = 2 * ‖relPhaseGap c.1‖ * (x c - y c)
  have hre_sig : (probePhase r hsum c * W a b).re =
      2 * ‖relPhaseGap r hsum c.1‖ * (x c - y c) := by
    set ω := relPhaseGap r hsum c.1
    have hω_pos : 0 < ‖ω‖ := norm_pos_iff.mpr (relPhaseGap_ne_zero r hsum c.1)
    have hstar : star ω * ω = ((‖ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hmul_ω : (star ω / (‖ω‖ : ℂ)) * ω = (‖ω‖ : ℂ) := by
      rw [div_mul_eq_mul_div, hstar, sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ (by exact_mod_cast hω_pos.ne')]
    rw [hW_ab]
    unfold probePhase
    rcases c with ⟨p, idx⟩
    dsimp only [ω] at hmul_ω ⊢
    fin_cases idx
    · change ((if (0 : Fin 2) = 0 then star (relPhaseGap r hsum p) / (‖relPhaseGap r hsum p‖ : ℂ)
          else -Complex.I * star (relPhaseGap r hsum p) / (‖relPhaseGap r hsum p‖ : ℂ)) *
        (2 * relPhaseGap r hsum p *
          (((x (p, 0) - y (p, 0) : ℝ) : ℂ) + Complex.I * ((x (p, 1) - y (p, 1) : ℝ) : ℂ)))).re =
        2 * ‖relPhaseGap r hsum p‖ * (x (p, 0) - y (p, 0))
      rw [if_pos rfl]
      have hprod : (star (relPhaseGap r hsum p) / (‖relPhaseGap r hsum p‖ : ℂ)) *
          (2 * relPhaseGap r hsum p *
            (((x (p, 0) - y (p, 0) : ℝ) : ℂ) + Complex.I * ((x (p, 1) - y (p, 1) : ℝ) : ℂ))) =
          2 * (‖relPhaseGap r hsum p‖ : ℂ) *
            (((x (p, 0) - y (p, 0) : ℝ) : ℂ) + Complex.I * ((x (p, 1) - y (p, 1) : ℝ) : ℂ)) := by
        calc _ = 2 * ((star (relPhaseGap r hsum p) / (‖relPhaseGap r hsum p‖ : ℂ)) * relPhaseGap r hsum p) *
              (((x (p, 0) - y (p, 0) : ℝ) : ℂ) + Complex.I * ((x (p, 1) - y (p, 1) : ℝ) : ℂ)) := by ring
          _ = _ := by rw [hmul_ω]
      rw [hprod]
      simp only [mul_add, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    · change ((if (1 : Fin 2) = 0 then star (relPhaseGap r hsum p) / (‖relPhaseGap r hsum p‖ : ℂ)
          else -Complex.I * star (relPhaseGap r hsum p) / (‖relPhaseGap r hsum p‖ : ℂ)) *
        (2 * relPhaseGap r hsum p *
          (((x (p, 0) - y (p, 0) : ℝ) : ℂ) + Complex.I * ((x (p, 1) - y (p, 1) : ℝ) : ℂ)))).re =
        2 * ‖relPhaseGap r hsum p‖ * (x (p, 1) - y (p, 1))
      rw [if_neg (by decide)]
      have hprod : (-Complex.I * star (relPhaseGap r hsum p) / (‖relPhaseGap r hsum p‖ : ℂ)) *
          (2 * relPhaseGap r hsum p *
            (((x (p, 0) - y (p, 0) : ℝ) : ℂ) + Complex.I * ((x (p, 1) - y (p, 1) : ℝ) : ℂ))) =
          2 * (‖relPhaseGap r hsum p‖ : ℂ) *
            (((x (p, 1) - y (p, 1) : ℝ) : ℂ) - Complex.I * ((x (p, 0) - y (p, 0) : ℝ) : ℂ)) := by
        calc _ = 2 * (-Complex.I) * ((star (relPhaseGap r hsum p) / (‖relPhaseGap r hsum p‖ : ℂ)) * relPhaseGap r hsum p) *
              (((x (p, 0) - y (p, 0) : ℝ) : ℂ) + Complex.I * ((x (p, 1) - y (p, 1) : ℝ) : ℂ)) := by ring
          _ = 2 * (-Complex.I) * (‖relPhaseGap r hsum p‖ : ℂ) *
              (((x (p, 0) - y (p, 0) : ℝ) : ℂ) + Complex.I * ((x (p, 1) - y (p, 1) : ℝ) : ℂ)) := by rw [hmul_ω]
          _ = _ := by ring_nf; rw [Complex.I_sq]; ring
      rw [hprod]
      simp only [mul_sub, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
  -- Compute ‖((1 + n • W) *ᵥ ϕ) a‖^2 exactly
  set z_lin : ℂ := (n : ℂ) * probePhase r hsum c * W a b
  have hlin_sq : ‖((1 + (n : ℂ) • W).mulVec ϕ) a‖ ^ 2 =
      1 / 2 + 2 * (n : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c) + (1 / 2) * ‖z_lin‖ ^ 2 := by
    rw [hlin_val, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hnorm1z : ‖(1 : ℂ) + z_lin‖ ^ 2 = 1 + 2 * z_lin.re + ‖z_lin‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]; ring
    rw [hnorm1z]
    have hz_re : z_lin.re = (n : ℝ) * (probePhase r hsum c * W a b).re := by
      simp only [z_lin, mul_assoc, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    rw [hz_re, hre_sig]; ring
  -- Bound ‖z_lin‖ ≤ 4 * n * ε
  have hz_bound : ‖z_lin‖ ≤ 4 * (n : ℝ) * ε := by
    have hWab : ‖W a b‖ ≤ 4 * ε := by
      have heb : normSq (Pi.single b (1 : ℂ) : Fin d → ℂ) = 1 := by
        unfold normSq; rw [sum_eq_single b]
        · simp
        · intro i _ hib; simp [Pi.single_eq_of_ne hib]
        · simp
      have h := opBound_coord hW_op (Pi.single b (1 : ℂ)) heb a
      simpa [mulVec, dotProduct, Pi.single_apply] using h
    calc ‖z_lin‖ = ‖(n : ℂ)‖ * ‖probePhase r hsum c‖ * ‖W a b‖ := by
          simp only [z_lin, norm_mul]
      _ = (n : ℝ) * 1 * ‖W a b‖ := by rw [Complex.norm_natCast, probePhase_norm]
      _ ≤ (n : ℝ) * 1 * (4 * ε) := by
          exact mul_le_mul_of_nonneg_left hWab (by positivity)
      _ = 4 * (n : ℝ) * ε := by ring
  -- Compare ‖(R^n *ᵥ ϕ) a‖^2 with ‖((1 + n W) *ᵥ ϕ) a‖^2
  let u := ((residualU r hsum x y ^ n).mulVec ϕ) a
  let v := ((1 + (n : ℂ) • W).mulVec ϕ) a
  have hu_le : ‖u‖ ≤ 1 := by
    have hRn : ∀ k : ℕ, (residualU r hsum x y ^ k)ᴴ * (residualU r hsum x y ^ k) = 1 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (residualU r hsum x y)ᴴ,
          residualU_unitary, one_mul, ih]
    exact opBound_coord (opBound_unitary (hRn n)) ϕ (probeVec_normSq r hsum c) a
  have hv_le : ‖v‖ ≤ 1 + 4 * (n : ℝ) * ε := by
    have h1nW : OpBound (1 + (n : ℂ) • W) (1 + (n : ℝ) * (4 * ε)) := by
      have h1 : OpBound (1 : Mat (Fin d)) 1 := opBound_unitary (by simp)
      have h2 := opBound_smul (n : ℂ) hW_op
      rw [Complex.norm_natCast] at h2
      exact opBound_add h1 h2
    have h := opBound_coord h1nW ϕ (probeVec_normSq r hsum c) a
    linarith
  have huv : ‖u - v‖ ≤ err_op := by
    have heq : u - v = ((residualU r hsum x y ^ n - (1 + (n : ℂ) • W)).mulVec ϕ) a := by
      simp [u, v, sub_mulVec]
    rw [heq]
    exact opBound_coord hpow ϕ (probeVec_normSq r hsum c) a
  have hsq_diff : |‖u‖ ^ 2 - ‖v‖ ^ 2| ≤ (2 + 4 * (n : ℝ) * ε) * err_op := by
    have hfac : |‖u‖ ^ 2 - ‖v‖ ^ 2| = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v)), mul_comm]
    rw [hfac]
    have h1 : |‖u‖ - ‖v‖| ≤ err_op := (abs_norm_sub_norm_le u v).trans huv
    have h2 : ‖u‖ + ‖v‖ ≤ 2 + 4 * (n : ℝ) * ε := by linarith
    have herr_nn : 0 ≤ err_op := hpow.1
    calc |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖)
        ≤ err_op * (2 + 4 * (n : ℝ) * ε) :=
          mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) herr_nn
      _ = (2 + 4 * (n : ℝ) * ε) * err_op := by ring
  have hquad : (1 / 2) * ‖z_lin‖ ^ 2 ≤ (1 / 2) * (4 * (n : ℝ) * ε) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_bound 2) (by norm_num)
  have htri : |‖u‖ ^ 2 - (1 / 2 + 2 * (n : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c))| ≤
      |‖u‖ ^ 2 - ‖v‖ ^ 2| + |‖v‖ ^ 2 - (1 / 2 + 2 * (n : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c))| :=
    abs_sub_le _ _ _
  have hv_err : |‖v‖ ^ 2 - (1 / 2 + 2 * (n : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c))| =
      (1 / 2) * ‖z_lin‖ ^ 2 := by
    change |‖((1 + (n : ℂ) • W).mulVec ϕ) a‖ ^ 2 - _| = _
    rw [hlin_sq]
    have : 1 / 2 + 2 * (n : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c) + (1 / 2) * ‖z_lin‖ ^ 2 -
        (1 / 2 + 2 * (n : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c)) = (1 / 2) * ‖z_lin‖ ^ 2 := by ring
    rw [this, abs_of_nonneg (by positivity)]
  rw [hv_err] at htri
  linarith

end Coordinates

/-! ### Section 3: Elementary Chernoff–Hoeffding Tail Bound for i.i.d. Bernoulli Trials -/

/-- Elementary bound `exp y ≤ 1 + y + y^2` for `|y| ≤ 1`. -/
lemma exp_le_one_add_add_sq {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 := by
  have hb := Real.exp_bound hy (n := 2) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat, div_one] at hb
  have h1 : Real.exp y - (1 + y) ≤ |y| ^ 2 * ((2 + 1) / (2 * 2)) := (abs_le.mp hb).2
  rw [sq_abs] at h1
  nlinarith [sq_nonneg y]

/-- Single-trial MGF bound for `Bernoulli(p)`: `𝔼[e^{λ(X - p)}] ≤ e^{λ^2 / 4}` for `0 ≤ λ ≤ 1`. -/
lemma bernoulli_mgf_le {p l : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (l * (-p)) ≤ Real.exp (l ^ 2 / 4) := by
  have h1 : |l * (1 - p)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hl0 (sub_nonneg.mpr hp1))]; nlinarith
  have h2 : |l * (-p)| ≤ 1 := by
    rw [mul_neg, abs_neg, abs_of_nonneg (mul_nonneg hl0 hp0)]; nlinarith
  have e1 := exp_le_one_add_add_sq h1
  have e2 := exp_le_one_add_add_sq h2
  have hcomb : p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (l * (-p)) ≤
      1 + l ^ 2 * (p * (1 - p)) := by
    have ha := mul_le_mul_of_nonneg_left e1 hp0
    have hb := mul_le_mul_of_nonneg_left e2 (sub_nonneg.mpr hp1)
    linarith [show p * (1 + l * (1 - p) + (l * (1 - p)) ^ 2) +
        (1 - p) * (1 + l * -p + (l * -p) ^ 2) = 1 + l ^ 2 * (p * (1 - p)) by ring]
  have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hle : 1 + l ^ 2 * (p * (1 - p)) ≤ 1 + l ^ 2 / 4 := by nlinarith [sq_nonneg l]
  exact hcomb.trans (hle.trans (by linarith [Real.add_one_le_exp (l ^ 2 / 4)]))

/-- Weight of a Boolean trial vector `b : Fin R → Bool` under i.i.d. `Bernoulli(p)`. -/
def bernWeight {R : ℕ} (p : ℝ) (b : Fin R → Bool) : ℝ :=
  ∏ i : Fin R, if b i then p else 1 - p

/-- Number of `true` outcomes in `b : Fin R → Bool`. -/
def hitCount {R : ℕ} (b : Fin R → Bool) : ℕ :=
  (univ.filter fun i : Fin R => b i = true).card

lemma bernWeight_nonneg {R : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Fin R → Bool) :
    0 ≤ bernWeight p b :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

lemma bernWeight_sum_mgf {R : ℕ} (p l : ℝ) :
    ∑ b : Fin R → Bool, bernWeight p b * Real.exp (l * ((hitCount b : ℝ) - (R : ℝ) * p)) =
      (p * Real.exp (l * (1 - p)) + (1 - p) * Real.exp (l * (-p))) ^ R := by
  have hterm : ∀ b : Fin R → Bool,
      bernWeight p b * Real.exp (l * ((hitCount b : ℝ) - (R : ℝ) * p)) =
      ∏ i : Fin R, ((if b i then p else 1 - p) * Real.exp (l * ((if b i then (1 : ℝ) else 0) - p))) := by
    intro b
    unfold bernWeight
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    congr 2
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 2
    unfold hitCount
    rw [Finset.card_filter]
    push_cast
    refine sum_congr rfl fun i _ => by cases b i <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin R) (v : Bool) =>
      (if v then p else 1 - p) * Real.exp (l * ((if v then (1 : ℝ) else 0) - p)))]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, zero_sub, prod_const, card_univ,
    Fintype.card_fin]

/-- Two-sided Chernoff–Hoeffding tail bound for `R` i.i.d. `Bernoulli(p)` trials:
`P(|hits / R - p| ≥ t) ≤ 2 * exp(-R * t^2)` for all `p ∈ [0, 1]` and `0 ≤ t ≤ 1/2`. -/
theorem bernoulli_hoeffding {R : ℕ} {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ |(hitCount b : ℝ) - (R : ℝ) * p|),
        bernWeight p b ≤
      2 * Real.exp (-(R : ℝ) * t ^ 2) := by
  -- Upper tail: hits - R p ≥ R t
  have hupper : ∀ (q : ℝ), 0 ≤ q → q ≤ 1 →
      ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * q),
          bernWeight q b ≤ Real.exp (-(R : ℝ) * t ^ 2) := by
    intro q hq0 hq1
    let l : ℝ := 2 * t
    have hl0 : 0 ≤ l := by linarith
    have hl1 : l ≤ 1 := by linarith
    have hmarkov : Real.exp (l * ((R : ℝ) * t)) *
        ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * q),
          bernWeight q b ≤
        ∑ b : Fin R → Bool, bernWeight q b * Real.exp (l * ((hitCount b : ℝ) - (R : ℝ) * q)) := by
      rw [mul_sum]
      calc ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * q),
              Real.exp (l * ((R : ℝ) * t)) * bernWeight q b
          ≤ ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * q),
              bernWeight q b * Real.exp (l * ((hitCount b : ℝ) - (R : ℝ) * q)) := by
            refine sum_le_sum fun b hb => ?_
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg hq0 hq1 b)
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hb).2 hl0)
        _ ≤ ∑ b : Fin R → Bool, bernWeight q b * Real.exp (l * ((hitCount b : ℝ) - (R : ℝ) * q)) :=
            sum_le_univ_sum_of_nonneg fun b =>
              mul_nonneg (bernWeight_nonneg hq0 hq1 b) (Real.exp_pos _).le
    have hmgf : ∑ b : Fin R → Bool, bernWeight q b * Real.exp (l * ((hitCount b : ℝ) - (R : ℝ) * q)) ≤
        Real.exp ((R : ℝ) * (l ^ 2 / 4)) := by
      rw [bernWeight_sum_mgf]
      have h1 := bernoulli_mgf_le hq0 hq1 hl0 hl1
      have hnn : 0 ≤ q * Real.exp (l * (1 - q)) + (1 - q) * Real.exp (l * (-q)) :=
        add_nonneg (mul_nonneg hq0 (Real.exp_pos _).le) (mul_nonneg (sub_nonneg.mpr hq1) (Real.exp_pos _).le)
      calc (q * Real.exp (l * (1 - q)) + (1 - q) * Real.exp (l * (-q))) ^ R
          ≤ (Real.exp (l ^ 2 / 4)) ^ R := pow_le_pow_left₀ hnn h1 R
        _ = Real.exp ((R : ℝ) * (l ^ 2 / 4)) := by rw [← Real.exp_nat_mul]
    have hcomb := hmarkov.trans hmgf
    have hpos : 0 < Real.exp (l * ((R : ℝ) * t)) := Real.exp_pos _
    calc ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * q),
            bernWeight q b
        ≤ Real.exp ((R : ℝ) * (l ^ 2 / 4)) / Real.exp (l * ((R : ℝ) * t)) :=
          (le_div_iff₀' hpos).mpr hcomb
      _ = Real.exp ((R : ℝ) * (l ^ 2 / 4) - l * ((R : ℝ) * t)) := (Real.exp_sub _ _).symm
      _ = Real.exp (-(R : ℝ) * t ^ 2) := by congr 1; simp only [l]; ring
  -- Lower tail via bit flip b ↦ !b and q = 1 - p
  have hcomp_hits : ∀ b : Fin R → Bool, hitCount (fun i => !(b i)) + hitCount b = R := by
    intro b
    unfold hitCount
    have hsum := Finset.filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin R)))
      (p := fun i => b i = true)
    have h1 : (univ.filter fun i : Fin R => (fun i => !(b i)) i = true) =
        univ.filter (fun i : Fin R => ¬(b i = true)) := by
      ext i; cases b i <;> simp
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    rw [h1]; omega
  have hlower :
      ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (R : ℝ) * p - (hitCount b : ℝ)),
          bernWeight p b ≤ Real.exp (-(R : ℝ) * t ^ 2) := by
    have hflip_eq :
        ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (R : ℝ) * p - (hitCount b : ℝ)),
          bernWeight p b =
        ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * (1 - p)),
          bernWeight (1 - p) b := by
      refine Finset.sum_bij (fun b _ => fun i => !(b i)) ?_ ?_ ?_ ?_
      · intro b hb
        rw [mem_filter] at hb ⊢
        refine ⟨mem_univ _, ?_⟩
        have hcompR : (hitCount (fun i => !(b i)) : ℝ) + (hitCount b : ℝ) = (R : ℝ) := by
          exact_mod_cast hcomp_hits b
        linarith [hb.2]
      · intro b₁ _ b₂ _ heq
        ext i
        have := congrFun heq i
        cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp_all
      · intro b hb
        rw [mem_filter] at hb
        refine ⟨fun i => !(b i), ?_, by ext i; simp⟩
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have hcompR : (hitCount (fun i => !(b i)) : ℝ) + (hitCount b : ℝ) = (R : ℝ) := by
          exact_mod_cast hcomp_hits b
        linarith [hb.2]
      · intro b _
        unfold bernWeight
        refine prod_congr rfl fun i _ => by cases h : b i <;> simp [h]
    rw [hflip_eq]
    exact hupper (1 - p) (by linarith) (by linarith)
  -- Union bound over upper + lower tails
  have hsub : univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ |(hitCount b : ℝ) - (R : ℝ) * p|) ⊆
      univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * p) ∪
      univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (R : ℝ) * p - (hitCount b : ℝ)) := by
    intro b hb
    rw [mem_filter] at hb
    rw [mem_union, mem_filter, mem_filter]
    rcases le_or_gt 0 ((hitCount b : ℝ) - (R : ℝ) * p) with h | h
    · left; refine ⟨mem_univ _, ?_⟩; rw [abs_of_nonneg h] at hb; exact hb.2
    · right; refine ⟨mem_univ _, ?_⟩; rw [abs_of_neg h] at hb; linarith [hb.2]
  have hunion_le :
      ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * p) ∪
            univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (R : ℝ) * p - (hitCount b : ℝ)),
          bernWeight p b ≤
      (∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * p),
            bernWeight p b) +
      (∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (R : ℝ) * p - (hitCount b : ℝ)),
            bernWeight p b) := by
    have h := Finset.sum_union_inter
      (s₁ := univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * p))
      (s₂ := univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (R : ℝ) * p - (hitCount b : ℝ)))
      (f := bernWeight p)
    have hnn : 0 ≤ ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * p) ∩
        univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (R : ℝ) * p - (hitCount b : ℝ)), bernWeight p b :=
      sum_nonneg fun b _ => bernWeight_nonneg hp0 hp1 b
    linarith
  calc ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ |(hitCount b : ℝ) - (R : ℝ) * p|),
          bernWeight p b
      ≤ ∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * p) ∪
            univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (R : ℝ) * p - (hitCount b : ℝ)),
          bernWeight p b :=
        sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => bernWeight_nonneg hp0 hp1 b
    _ ≤ (∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (hitCount b : ℝ) - (R : ℝ) * p),
            bernWeight p b) +
        (∑ b ∈ univ.filter (fun b : Fin R → Bool => (R : ℝ) * t ≤ (R : ℝ) * p - (hitCount b : ℝ)),
            bernWeight p b) := hunion_le
    _ ≤ Real.exp (-(R : ℝ) * t ^ 2) + Real.exp (-(R : ℝ) * t ^ 2) :=
        add_le_add (hupper p hp0 hp1) hlower
    _ = 2 * Real.exp (-(R : ℝ) * t ^ 2) := by ring

/-! ### Section 4: `QueryCircuit` Combinators (`unitCircuit`, `mapOut`, `appendProbe`, `appendRepeatProbe`) -/

/-- Trivial 1-query circuit with singleton output `PUnit` and `idealProb U () = 1`. -/
def unitCircuit (d : ℕ) [NeZero d] : QueryCircuit d 1 where
  Space _ := PUnit
  init := fun p => if p.2 = 0 then 1 else 0
  init_norm := by
    unfold normSq; rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_unique]
    rw [sum_eq_single (0 : Fin d)]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  K _ := 1
  K_iso _ := by simp
  Out := PUnit
  Rem := Fin d
  K_end := Matrix.of fun ⟨_, a⟩ ⟨_, b⟩ => if a = b then 1 else 0
  K_end_iso := by
    ext ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩
    simp only [mul_apply, conjTranspose_apply, of_apply, one_apply, Fintype.sum_prod_type,
      Fintype.sum_unique]
    rw [sum_eq_single a]
    · by_cases hab : a = b <;> simp [hab]
    · intro c _ hca; simp [hca]
    · simp

lemma unitCircuit_idealProb (d : ℕ) [NeZero d] {U : Mat (Fin d)} (hU : Uᴴ * U = 1) :
    (unitCircuit d).idealProb U () = 1 := by
  have hnorm : normSq ((unitCircuit d).idealFinal U) = 1 := by
    rw [QueryCircuit.idealFinal, normSq_isometry (unitCircuit d).K_end_iso,
      (unitCircuit d).idealState_norm hU]
  have h1 : normSq ((unitCircuit d).idealFinal U) = (unitCircuit d).idealProb U () := by
    unfold normSq QueryCircuit.idealProb
    rw [Fintype.sum_prod_type]
    change ∑ _x : PUnit, ∑ r : Fin d, ‖(unitCircuit d).idealFinal U ((), r)‖ ^ 2 = _
    simp only [Fintype.sum_unique]; rfl
  rw [← h1, hnorm]

/-- Classical post-processing on `C.Out` preserving query count `s`. -/
def mapOut {d s : ℕ} (C : QueryCircuit d s) {O' : Type} [Fintype O'] [DecidableEq O']
    (f : C.Out → O') : QueryCircuit d s where
  Space := C.Space
  fin := C.fin
  dec := C.dec
  init := C.init
  init_norm := C.init_norm
  K := C.K
  K_iso := C.K_iso
  Out := O'
  Rem := C.Out × C.Rem
  K_end := Matrix.of fun ⟨o', o, r⟩ x => if f o = o' then C.K_end (o, r) x else 0
  K_end_iso := by
    ext x₁ x₂
    simp only [mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]
    have h1 : ∀ o : C.Out, ∀ r : C.Rem,
        ∑ o' : O', star (if f o = o' then C.K_end (o, r) x₁ else 0) *
          (if f o = o' then C.K_end (o, r) x₂ else 0) =
        star (C.K_end (o, r) x₁) * C.K_end (o, r) x₂ := by
      intro o r
      rw [sum_eq_single (f o)]
      · simp
      · intro o' _ ho'; simp [Ne.symm ho']
      · simp
    conv_lhs => rw [sum_comm]; arg 2; ext o; rw [sum_comm]
    simp_rw [h1]
    have hK := congrFun (congrFun C.K_end_iso x₁) x₂
    simpa [mul_apply, conjTranspose_apply, Fintype.sum_prod_type] using hK

lemma mapOut_idealProb {d s : ℕ} (C : QueryCircuit d s) {O' : Type} [Fintype O'] [DecidableEq O']
    (f : C.Out → O') (U : Mat (Fin d)) (o' : O') :
    (mapOut C f).idealProb U o' = ∑ o ∈ univ.filter (fun o => f o = o'), C.idealProb U o := by
  have hstate : ∀ t : Fin (s + 1), (mapOut C f).idealState U t = C.idealState U t := by
    intro t
    induction t using Fin.induction with
    | zero => rfl
    | succ t ih =>
      change (mapOut C f).K t *ᵥ applyU U ((mapOut C f).idealState U t.castSucc) =
        C.K t *ᵥ applyU U (C.idealState U t.castSucc)
      rw [ih]; rfl
  unfold QueryCircuit.idealProb QueryCircuit.idealFinal
  rw [hstate (Fin.last s)]
  change ∑ p : C.Out × C.Rem, ‖((mapOut C f).K_end *ᵥ C.idealState U (Fin.last s)) (o', p)‖ ^ 2 = _
  rw [Fintype.sum_prod_type]
  simp only [mapOut, mulVec, dotProduct, of_apply]
  have hterm : ∀ o : C.Out,
      ∑ r : C.Rem, ‖∑ x, (if f o = o' then C.K_end (o, r) x else 0) * C.idealState U (Fin.last s) x‖ ^ 2 =
      if f o = o' then ∑ r : C.Rem, ‖∑ x, C.K_end (o, r) x * C.idealState U (Fin.last s) x‖ ^ 2 else 0 := by
    intro o; split_ifs <;> simp
  simp_rw [hterm]
  rw [← sum_filter]

/-- Workspace type for `appendProbe`: `C.Space t` for `t < s`, then `C.Out × C.Rem` for `t ≥ s`. -/
def appendSpace {d s : ℕ} (C : QueryCircuit d s) (n : ℕ) (t : Fin (s + n + 1)) : Type :=
  if h : t.val < s then C.Space ⟨t.val, by omega⟩ else C.Out × C.Rem

instance appendSpace_fintype {d s : ℕ} (C : QueryCircuit d s) (n : ℕ) (t : Fin (s + n + 1)) :
    Fintype (appendSpace C n t) := by
  unfold appendSpace; split_ifs <;> infer_instance

instance appendSpace_decidableEq {d s : ℕ} (C : QueryCircuit d s) (n : ℕ) (t : Fin (s + n + 1)) :
    DecidableEq (appendSpace C n t) := by
  unfold appendSpace; split_ifs <;> infer_instance

/-- Non-dependent equivalence `appendSpace C n t × Fin d ≃ C.Space ⟨t, _⟩ × Fin d` when `t < s`. -/
def appendEquivLt {d s : ℕ} (C : QueryCircuit d s) (n : ℕ) (t : Fin (s + n + 1)) (h : t.val < s) :
    appendSpace C n t × Fin d ≃ C.Space ⟨t.val, by omega⟩ × Fin d :=
  Equiv.prodCongr (Equiv.cast (by simp only [appendSpace, dif_pos h])) (Equiv.refl _)

/-- Non-dependent equivalence `appendSpace C n t × Fin d ≃ (C.Out × C.Rem) × Fin d` when `¬ t < s`. -/
def appendEquivGe {d s : ℕ} (C : QueryCircuit d s) (n : ℕ) (t : Fin (s + n + 1)) (h : ¬ t.val < s) :
    appendSpace C n t × Fin d ≃ (C.Out × C.Rem) × Fin d :=
  Equiv.prodCongr (Equiv.cast (by simp only [appendSpace, dif_neg h])) (Equiv.refl _)

/-- Initial state for `appendProbe` (`1 ≤ s`). -/
def appendInit {d s : ℕ} (C : QueryCircuit d s) (hs : 1 ≤ s) (n : ℕ) :
    appendSpace C n 0 × Fin d → ℂ :=
  fun x => C.init (appendEquivLt C n 0 (by simp; omega) x)

/-- Final measurement isometry for `appendProbe`. -/
def appendKend {d s : ℕ} (C : QueryCircuit d s) (n : ℕ)
    (A : C.Out → Mat (Fin d)) (a₀ : C.Out → Fin d) :
    Matrix ((C.Out × Bool) × (C.Rem × Fin d)) (appendSpace C n (Fin.last (s + n)) × Fin d) ℂ :=
  Matrix.of fun ⟨⟨o', b⟩, ⟨r', a⟩⟩ x =>
    let p := appendEquivGe C n (Fin.last (s + n)) (by simp) x
    if o' = p.1.1 ∧ r' = p.1.2 ∧ decide (a = a₀ p.1.1) = b then (A p.1.1)ᴴ a p.2 else 0

/-- Step isometry `K t` for `appendProbe` (`1 ≤ s`, `1 ≤ n`), defined entrywise in `ℂ`. -/
def appendK {d s : ℕ} (C : QueryCircuit d s) (n : ℕ)
    (A B : C.Out → Mat (Fin d)) (ϕ : C.Out → Fin d → ℂ)
    (t : Fin (s + n)) :
    Matrix (appendSpace C n t.succ × Fin d) (appendSpace C n t.castSucc × Fin d) ℂ :=
  Matrix.of fun y x =>
    if h1 : t.succ.val < s then
      C.K ⟨t.val, by simp at h1; omega⟩
        (appendEquivLt C n t.succ h1 y)
        (appendEquivLt C n t.castSucc (by simp at h1 ⊢; omega) x)
    else if h2 : t.castSucc.val < s then
      let p := appendEquivGe C n t.succ h1 y
      let hfin : (⟨t.val, by simp at h2; omega⟩ : Fin s).succ = Fin.last s :=
        Fin.ext (by simp at h1 h2 ⊢; omega)
      let Klast : Matrix (C.Space (Fin.last s) × Fin d)
          (C.Space ⟨t.val, by simp at h2; omega⟩ × Fin d) ℂ :=
        hfin ▸ C.K ⟨t.val, by simp at h2; omega⟩
      ((C.K_end * Klast) p.1 (appendEquivLt C n t.castSucc h2 x)) *
        ((A p.1.1).mulVec (ϕ p.1.1)) p.2
    else
      let q := appendEquivGe C n t.succ h1 y
      let p := appendEquivGe C n t.castSucc h2 x
      if q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 then B p.1.1 q.2 p.2 else 0

lemma appendK_iso {d s : ℕ} (C : QueryCircuit d s) (n : ℕ)
    (A B : C.Out → Mat (Fin d)) (ϕ : C.Out → Fin d → ℂ)
    (hA : ∀ o, (A o)ᴴ * A o = 1) (hB : ∀ o, (B o)ᴴ * B o = 1)
    (hϕ : ∀ o, normSq (ϕ o) = 1) (t : Fin (s + n)) :
    (appendK C n A B ϕ t)ᴴ * appendK C n A B ϕ t = 1 := by
  ext x₁ x₂
  simp only [mul_apply, conjTranspose_apply, appendK, of_apply]
  by_cases h1 : t.succ.val < s
  · have h2 : t.castSucc.val < s := by simp at h1 ⊢; omega
    simp only [dif_pos h1]
    let eOut := appendEquivLt C n t.succ h1
    let eIn := appendEquivLt C n t.castSucc h2
    rw [← Equiv.sum_comp eOut.symm]
    dsimp only [eOut]
    simp only [Equiv.apply_symm_apply]
    have hK := congrFun (congrFun (C.K_iso ⟨t.val, by simp at h1; omega⟩) (eIn x₁)) (eIn x₂)
    simp only [mul_apply, conjTranspose_apply, one_apply] at hK ⊢
    trans (if eIn x₁ = eIn x₂ then (1 : ℂ) else 0)
    · exact hK
    · by_cases hx : x₁ = x₂
      · subst hx; simp
      · simp [hx]
  · by_cases h2 : t.castSucc.val < s
    · simp only [dif_neg h1, dif_pos h2]
      let eOut := appendEquivGe C n t.succ h1
      let eIn := appendEquivLt C n t.castSucc h2
      have hfin : (⟨t.val, by simp at h2; omega⟩ : Fin s).succ = Fin.last s :=
        Fin.ext (by simp at h1 h2 ⊢; omega)
      let Klast : Matrix (C.Space (Fin.last s) × Fin d)
          (C.Space ⟨t.val, by simp at h2; omega⟩ × Fin d) ℂ :=
        hfin ▸ C.K ⟨t.val, by simp at h2; omega⟩
      have hKlast_iso : Klastᴴ * Klast = 1 := by
        dsimp only [Klast]
        have hgen : ∀ (a : Fin (s + 1)) (ha : (⟨t.val, by simp at h2; omega⟩ : Fin s).succ = a),
            let M0 : Matrix (C.Space a × Fin d)
              (C.Space (⟨t.val, by simp at h2; omega⟩ : Fin s).castSucc × Fin d) ℂ :=
              ha ▸ C.K ⟨t.val, by simp at h2; omega⟩
            M0ᴴ * M0 = 1 := by
          intro a ha; subst ha; exact C.K_iso _
        exact hgen (Fin.last s) hfin
      let M := C.K_end * Klast
      have hM_iso : Mᴴ * M = 1 := by
        simp only [M, conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc C.K_endᴴ C.K_end, C.K_end_iso, Matrix.one_mul, hKlast_iso]
      rw [← Equiv.sum_comp eOut.symm]
      dsimp only [eOut]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
      have hinner : ∀ o : C.Out, ∀ r : C.Rem,
          ∑ a : Fin d, star (M (o, r) (eIn x₁) * (A o).mulVec (ϕ o) a) *
              (M (o, r) (eIn x₂) * (A o).mulVec (ϕ o) a) =
          star (M (o, r) (eIn x₁)) * M (o, r) (eIn x₂) := by
        intro o r
        have hnorm : ∑ a : Fin d, star ((A o).mulVec (ϕ o) a) * (A o).mulVec (ϕ o) a = 1 := by
          have h := ofReal_normSq ((A o).mulVec (ϕ o))
          rw [normSq_isometry (hA o), hϕ o, Complex.ofReal_one] at h
          simpa [dotProduct] using h.symm
        calc ∑ a : Fin d, star (M (o, r) (eIn x₁) * (A o).mulVec (ϕ o) a) *
                (M (o, r) (eIn x₂) * (A o).mulVec (ϕ o) a)
            = star (M (o, r) (eIn x₁)) * M (o, r) (eIn x₂) *
                ∑ a : Fin d, star ((A o).mulVec (ϕ o) a) * (A o).mulVec (ϕ o) a := by
              rw [mul_sum]; refine sum_congr rfl fun a _ => ?_; rw [star_mul']; ring
          _ = star (M (o, r) (eIn x₁)) * M (o, r) (eIn x₂) := by rw [hnorm, mul_one]
      trans (∑ o : C.Out, ∑ r : C.Rem, ∑ a : Fin d,
          star (M (o, r) (eIn x₁) * (A o).mulVec (ϕ o) a) *
          (M (o, r) (eIn x₂) * (A o).mulVec (ϕ o) a))
      · refine sum_congr rfl fun o _ => sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
        simp only [M, mul_apply, Fintype.sum_prod_type, eIn]
        rfl
      simp_rw [hinner]
      have hM := congrFun (congrFun hM_iso (eIn x₁)) (eIn x₂)
      simp only [mul_apply, conjTranspose_apply, Fintype.sum_prod_type, one_apply] at hM ⊢
      rw [hM]
      by_cases hx : x₁ = x₂
      · subst hx; simp
      · simp [hx]
    · simp only [dif_neg h1, dif_neg h2]
      let eOut := appendEquivGe C n t.succ h1
      let eIn := appendEquivGe C n t.castSucc h2
      rw [← Equiv.sum_comp eOut.symm]
      dsimp only [eOut, eIn]
      simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
      rcases h₁ : appendEquivGe C n t.castSucc h2 x₁ with ⟨⟨o₁, r₁⟩, b₁⟩
      rcases h₂ : appendEquivGe C n t.castSucc h2 x₂ with ⟨⟨o₂, r₂⟩, b₂⟩
      have heq_iff : x₁ = x₂ ↔ (o₁ = o₂ ∧ r₁ = r₂ ∧ b₁ = b₂) := by
        constructor
        · intro h; subst h; rw [h₁] at h₂
          have h3 := Prod.mk.inj h₂; have h4 := Prod.mk.inj h3.1
          exact ⟨h4.1, h4.2, h3.2⟩
        · rintro ⟨rfl, rfl, rfl⟩; exact (appendEquivGe C n t.castSucc h2).injective (h₁.trans h₂.symm)
      by_cases ho : o₁ = o₂
      · subst ho
        by_cases hr : r₁ = r₂
        · subst hr
          rw [sum_eq_single o₁]
          · rw [sum_eq_single r₁]
            · simp only [and_self, ↓reduceIte]
              have h := congrFun (congrFun (hB o₁) b₁) b₂
              simp only [mul_apply, conjTranspose_apply, one_apply] at h ⊢
              rw [h]
              by_cases hb : b₁ = b₂
              · have hx : x₁ = x₂ := heq_iff.mpr ⟨rfl, rfl, hb⟩
                simp [hb, hx]
              · have hx : x₁ ≠ x₂ := fun h => hb (heq_iff.mp h).2.2
                simp [hb, hx]
            · intro r' _ hr'; simp [hr']
            · simp
          · intro o' _ ho'; simp [ho']
          · simp
        · have hx : x₁ ≠ x₂ := fun h => hr (heq_iff.mp h).2.1
          rw [one_apply_ne hx]
          refine sum_eq_zero fun o' _ => sum_eq_zero fun r' _ => sum_eq_zero fun a _ => ?_
          by_cases h' : r' = r₁
          · subst h'; simp [hr]
          · simp [h']
      · have hx : x₁ ≠ x₂ := fun h => ho (heq_iff.mp h).1
        rw [one_apply_ne hx]
        refine sum_eq_zero fun o' _ => sum_eq_zero fun r' _ => sum_eq_zero fun a _ => ?_
        by_cases h' : o' = o₁
        · subst h'; simp [ho]
        · simp [h']

/-- Append an adaptive `n`-query probe `(A o)ᴴ (B o * U)^n (A o) |ϕ o⟩` measuring `|a₀ o⟩`
onto any circuit `C : QueryCircuit d s` (`1 ≤ s`, `1 ≤ n`). -/
def appendProbe {d s : ℕ} (C : QueryCircuit d s) (hs : 1 ≤ s) (n : ℕ) (_hn : 1 ≤ n)
    (A B : C.Out → Mat (Fin d)) (ϕ : C.Out → Fin d → ℂ) (a₀ : C.Out → Fin d)
    (hA : ∀ o, (A o)ᴴ * A o = 1) (hAr : ∀ o, A o * (A o)ᴴ = 1)
    (hB : ∀ o, (B o)ᴴ * B o = 1) (hϕ : ∀ o, normSq (ϕ o) = 1) :
    QueryCircuit d (s + n) where
  Space := appendSpace C n
  init := appendInit C hs n
  init_norm := by
    unfold normSq appendInit
    have h := Equiv.sum_comp (appendEquivLt C n 0 (by simp; omega)) (fun x => ‖C.init x‖ ^ 2)
    simpa [normSq] using h.trans C.init_norm
  K := appendK C n A B ϕ
  K_iso := appendK_iso C n A B ϕ hA hB hϕ
  Out := C.Out × Bool
  Rem := C.Rem × Fin d
  K_end := appendKend C n A a₀
  K_end_iso := by
    ext x₁ x₂
    simp only [mul_apply, conjTranspose_apply, appendKend, of_apply, Fintype.sum_prod_type]
    let eIn := appendEquivGe C n (Fin.last (s + n)) (by simp)
    rcases h₁ : eIn x₁ with ⟨⟨o₁, r₁⟩, c₁⟩
    rcases h₂ : eIn x₂ with ⟨⟨o₂, r₂⟩, c₂⟩
    have heq_iff : x₁ = x₂ ↔ (o₁ = o₂ ∧ r₁ = r₂ ∧ c₁ = c₂) := by
      constructor
      · intro h; subst h; rw [h₁] at h₂
        have h3 := Prod.mk.inj h₂; have h4 := Prod.mk.inj h3.1
        exact ⟨h4.1, h4.2, h3.2⟩
      · rintro ⟨rfl, rfl, rfl⟩; exact eIn.injective (h₁.trans h₂.symm)
    by_cases ho : o₁ = o₂
    · subst ho
      by_cases hr : r₁ = r₂
      · subst hr
        rw [sum_eq_single o₁]
        · have hbool : ∀ a : Fin d,
              ∑ b : Bool, ∑ r' : C.Rem,
                star (if o₁ = o₁ ∧ r' = r₁ ∧ decide (a = a₀ o₁) = b then (A o₁)ᴴ a c₁ else 0) *
                (if o₁ = o₁ ∧ r' = r₁ ∧ decide (a = a₀ o₁) = b then (A o₁)ᴴ a c₂ else 0) =
              star ((A o₁)ᴴ a c₁) * (A o₁)ᴴ a c₂ := by
            intro a
            rw [sum_eq_single (decide (a = a₀ o₁))]
            · rw [sum_eq_single r₁]
              · simp
              · intro r' _ hr'; simp [hr']
              · simp
            · intro b _ hb; refine sum_eq_zero fun r' _ => by simp [Ne.symm hb]
            · simp
          calc ∑ b : Bool, ∑ r' : C.Rem, ∑ a : Fin d,
                  star (if o₁ = o₁ ∧ r' = r₁ ∧ decide (a = a₀ o₁) = b then (A o₁)ᴴ a c₁ else 0) *
                  (if o₁ = o₁ ∧ r' = r₁ ∧ decide (a = a₀ o₁) = b then (A o₁)ᴴ a c₂ else 0)
              = ∑ a : Fin d, ∑ b : Bool, ∑ r' : C.Rem,
                  star (if o₁ = o₁ ∧ r' = r₁ ∧ decide (a = a₀ o₁) = b then (A o₁)ᴴ a c₁ else 0) *
                  (if o₁ = o₁ ∧ r' = r₁ ∧ decide (a = a₀ o₁) = b then (A o₁)ᴴ a c₂ else 0) := by
                conv_lhs => arg 2; ext b; rw [sum_comm]
                rw [sum_comm]
            _ = ∑ a : Fin d, star ((A o₁)ᴴ a c₁) * (A o₁)ᴴ a c₂ := sum_congr rfl fun a _ => hbool a
            _ = (1 : Mat (appendSpace C n (Fin.last (s + n)) × Fin d)) x₁ x₂ := by
                have h := congrFun (congrFun (hAr o₁) c₁) c₂
                simp only [mul_apply, conjTranspose_apply, one_apply] at h ⊢
                simp only [star_star]
                rw [h]
                by_cases hc : c₁ = c₂
                · have hx : x₁ = x₂ := heq_iff.mpr ⟨rfl, rfl, hc⟩
                  rw [if_pos hc, if_pos hx]
                · have hx : x₁ ≠ x₂ := fun h => hc (heq_iff.mp h).2.2
                  rw [if_neg hc, if_neg hx]
        · intro o' _ ho'; refine sum_eq_zero fun b _ => sum_eq_zero fun r' _ =>
            sum_eq_zero fun a _ => by simp [ho']
        · simp
      · have hx : x₁ ≠ x₂ := fun h => hr (heq_iff.mp h).2.1
        rw [one_apply_ne hx]
        refine sum_eq_zero fun o' _ => sum_eq_zero fun b _ => sum_eq_zero fun r' _ =>
          sum_eq_zero fun a _ => ?_
        by_cases h' : r' = r₁
        · subst h'; simp [hr]
        · simp [h']
    · have hx : x₁ ≠ x₂ := fun h => ho (heq_iff.mp h).1
      rw [one_apply_ne hx]
      refine sum_eq_zero fun o' _ => sum_eq_zero fun b _ => sum_eq_zero fun r' _ =>
        sum_eq_zero fun a _ => ?_
      by_cases h' : o' = o₁
      · subst h'; simp [ho]
      · simp [h']

/-- Exact Markov product formula for `appendProbe.idealProb`. -/
theorem appendProbe_idealProb {d s : ℕ} (C : QueryCircuit d s) (hs : 1 ≤ s) (n : ℕ) (hn : 1 ≤ n)
    (A B : C.Out → Mat (Fin d)) (ϕ : C.Out → Fin d → ℂ) (a₀ : C.Out → Fin d)
    (hA : ∀ o, (A o)ᴴ * A o = 1) (hAr : ∀ o, A o * (A o)ᴴ = 1)
    (hB : ∀ o, (B o)ᴴ * B o = 1) (hϕ : ∀ o, normSq (ϕ o) = 1)
    {U : Mat (Fin d)} (hU : Uᴴ * U = 1) (o : C.Out) (b : Bool) :
    let P := appendProbe C hs n hn A B ϕ a₀ hA hAr hB hϕ
    let p_hit := ‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) (a₀ o)‖ ^ 2
    P.idealProb U (o, b) = C.idealProb U o * (if b then p_hit else 1 - p_hit) := by
  intro P p_hit
  -- Step 1: Identify P.idealState U t cleanly via scalar equalities in ℂ!
  have hstate : ∀ t : Fin (s + n + 1),
      (∀ (ht : t.val < s) (x : appendSpace C n t × Fin d),
        P.idealState U t x = C.idealState U ⟨t.val, by omega⟩ (appendEquivLt C n t ht x)) ∧
      (∀ (ht : ¬ t.val < s) (x : appendSpace C n t × Fin d),
        let p := appendEquivGe C n t ht x
        P.idealState U t x = C.idealFinal U p.1 * (((B p.1.1 * U) ^ (t.val - s) * A p.1.1).mulVec (ϕ p.1.1)) p.2) := by
    intro t
    induction t using Fin.induction with
    | zero =>
      constructor
      · intro ht x; rfl
      · intro ht; exfalso; simp at ht; omega
    | succ t ih =>
      constructor
      · intro h1 y
        have h2 : t.castSucc.val < s := by simp at h1 ⊢; omega
        have ht : t.val < s := by simpa using h2
        have ht1 : t.val < s + 1 := Nat.lt_succ_of_lt ht
        change ((appendK C n A B ϕ t).mulVec (applyU U (P.idealState U t.castSucc))) y = _
        simp only [mulVec, dotProduct, appendK, of_apply, dif_pos h1]
        let eIn := appendEquivLt C n t.castSucc h2
        rw [← Equiv.sum_comp eIn.symm]
        dsimp only [eIn]
        simp only [Equiv.apply_symm_apply]
        have happly : ∀ z : C.Space ⟨t.val, ht1⟩ × Fin d,
            applyU U (P.idealState U t.castSucc) ((appendEquivLt C n t.castSucc h2).symm z) =
            applyU U (C.idealState U ⟨t.val, ht1⟩) z := by
          intro ⟨w, a⟩
          simp only [applyU]
          refine sum_congr rfl fun c _ => ?_
          congr 1
          have hst := ih.1 h2 (((appendEquivLt C n t.castSucc h2).symm (w, a)).1, c)
          exact hst.trans (congrArg (C.idealState U ⟨t.val, ht1⟩) (by
            simp only [appendEquivLt, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
              Equiv.apply_symm_apply, Equiv.refl_apply]))
        simp_rw [happly]
        change ((C.K ⟨t.val, ht⟩).mulVec
          (applyU U (C.idealState U (⟨t.val, ht⟩ : Fin s).castSucc))) _ =
          C.idealState U (⟨t.val, ht⟩ : Fin s).succ _
        rfl
      · intro h1 y
        change ((appendK C n A B ϕ t).mulVec (applyU U (P.idealState U t.castSucc))) y = _
        simp only [mulVec, dotProduct, appendK, of_apply, dif_neg h1]
        by_cases h2 : t.castSucc.val < s
        · -- Seam: t.val + 1 = s
          have ht : t.val < s := by simpa using h2
          have ht1 : t.val < s + 1 := Nat.lt_succ_of_lt ht
          simp only [dif_pos h2]
          let eIn := appendEquivLt C n t.castSucc h2
          let p := appendEquivGe C n t.succ h1 y
          have hfin : (⟨t.val, ht⟩ : Fin s).succ = Fin.last s :=
            Fin.ext (by simp at h1 h2 ⊢; omega)
          let Klast : Matrix (C.Space (Fin.last s) × Fin d)
              (C.Space ⟨t.val, ht1⟩ × Fin d) ℂ :=
            hfin ▸ C.K ⟨t.val, ht⟩
          rw [← Equiv.sum_comp eIn.symm]
          dsimp only [eIn]
          simp only [Equiv.apply_symm_apply]
          have happly : ∀ z : C.Space ⟨t.val, ht1⟩ × Fin d,
              applyU U (P.idealState U t.castSucc) ((appendEquivLt C n t.castSucc h2).symm z) =
              applyU U (C.idealState U ⟨t.val, ht1⟩) z := by
            intro ⟨w, a⟩
            simp only [applyU]
            refine sum_congr rfl fun c _ => ?_
            congr 1
            have hst := ih.1 h2 (((appendEquivLt C n t.castSucc h2).symm (w, a)).1, c)
            exact hst.trans (congrArg (C.idealState U ⟨t.val, ht1⟩) (by
              simp only [appendEquivLt, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
                Equiv.apply_symm_apply, Equiv.refl_apply]))
          simp_rw [happly]
          have hsub0 : t.succ.val - s = 0 := by simp at h1 h2 ⊢; omega
          simp only [hsub0, pow_zero, one_mul]
          have hlast : C.idealFinal U p.1 =
              ∑ z, (C.K_end * Klast) p.1 z * applyU U (C.idealState U ⟨t.val, ht1⟩) z := by
            have hKlast : C.idealState U (Fin.last s) =
                Klast.mulVec (applyU U (C.idealState U ⟨t.val, ht1⟩)) := by
              dsimp only [Klast]
              have hstep : ∀ (a : Fin (s + 1)) (ha : (⟨t.val, ht⟩ : Fin s).succ = a),
                  C.idealState U a =
                    (ha ▸ C.K ⟨t.val, ht⟩ : Matrix (C.Space a × Fin d) _ ℂ).mulVec
                      (applyU U (C.idealState U ⟨t.val, ht1⟩)) := by
                intro a ha; subst ha; rfl
              exact hstep (Fin.last s) hfin
            rw [QueryCircuit.idealFinal, hKlast, mulVec_mulVec]; rfl
          rw [hlast, sum_mul]
          refine sum_congr rfl fun z _ => by ring
        · -- Probe step: s ≤ t.val
          simp only [dif_neg h2]
          let eIn := appendEquivGe C n t.castSucc h2
          set q := appendEquivGe C n t.succ h1 y
          rw [← Equiv.sum_comp eIn.symm]
          dsimp only [eIn]
          simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
          have happly : ∀ (o' : C.Out) (r' : C.Rem) (c : Fin d),
              applyU U (P.idealState U t.castSucc) ((appendEquivGe C n t.castSucc h2).symm ((o', r'), c)) =
              C.idealFinal U (o', r') *
                ((U * (B o' * U) ^ (t.castSucc.val - s) * A o').mulVec (ϕ o')) c := by
            intro o' r' c
            have hpair : (appendEquivGe C n t.castSucc h2).symm ((o', r'), c) =
                (((appendEquivGe C n t.castSucc h2).symm ((o', r'), c)).1, c) := rfl
            rw [hpair]
            simp only [applyU]
            have hterm : ∀ e : Fin d,
                U c e * P.idealState U t.castSucc (((appendEquivGe C n t.castSucc h2).symm ((o', r'), c)).1, e) =
                C.idealFinal U (o', r') *
                  (U c e * (((B o' * U) ^ (t.castSucc.val - s) * A o').mulVec (ϕ o')) e) := by
              intro e
              have hst := ih.2 h2 (((appendEquivGe C n t.castSucc h2).symm ((o', r'), c)).1, e)
              have heq1 : appendEquivGe C n t.castSucc h2
                  (((appendEquivGe C n t.castSucc h2).symm ((o', r'), c)).1, e) = ((o', r'), e) := by
                simp only [appendEquivGe, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
                  Equiv.apply_symm_apply, Equiv.refl_apply]
              dsimp only at hst
              rw [heq1] at hst
              rw [hst]; ring
            simp_rw [hterm, ← mul_sum]
            congr 1
            rw [Matrix.mul_assoc U]
            exact congrFun (mulVec_mulVec (ϕ o') U ((B o' * U) ^ (t.castSucc.val - s) * A o')) c
          simp_rw [happly]
          rw [sum_eq_single q.1.1]
          · rw [sum_eq_single q.1.2]
            · simp only [and_self, ↓reduceIte]
              have hexp : t.succ.val - s = (t.castSucc.val - s) + 1 := by simp at h2 ⊢; omega
              have hpull : ∑ c : Fin d, B q.1.1 q.2 c * (C.idealFinal U (q.1.1, q.1.2) *
                  ((U * (B q.1.1 * U) ^ (t.castSucc.val - s) * A q.1.1).mulVec (ϕ q.1.1)) c) =
                  C.idealFinal U q.1 * ((B q.1.1).mulVec
                    ((U * (B q.1.1 * U) ^ (t.castSucc.val - s) * A q.1.1).mulVec (ϕ q.1.1))) q.2 := by
                simp only [mulVec, dotProduct, mul_sum]; refine sum_congr rfl fun c _ => by ring
              rw [hpull, mulVec_mulVec, hexp, pow_succ']
              simp only [Matrix.mul_assoc]; rfl
            · intro r' _ hr'; refine sum_eq_zero fun c _ => by simp [Ne.symm hr']
            · simp
          · intro o' _ ho'; refine sum_eq_zero fun r' _ => sum_eq_zero fun c _ => by simp [Ne.symm ho']
          · simp
  -- Step 2: Evaluate P.idealFinal U at ((o, b), (r, a))
  have hfinal : ∀ (r : C.Rem) (a : Fin d),
      P.idealFinal U ((o, b), (r, a)) =
      if decide (a = a₀ o) = b then
        C.idealFinal U (o, r) * (((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) a
      else 0 := by
    intro r a
    change ((appendKend C n A a₀).mulVec (P.idealState U (Fin.last (s + n)))) ((o, b), (r, a)) = _
    simp only [mulVec, dotProduct, appendKend, of_apply]
    let eIn := appendEquivGe C n (Fin.last (s + n)) (by simp)
    rw [← Equiv.sum_comp eIn.symm]
    dsimp only [eIn]
    simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type]
    have hst : ∀ (o' : C.Out) (r' : C.Rem) (c : Fin d),
        P.idealState U (Fin.last (s + n)) ((appendEquivGe C n (Fin.last (s + n)) (by simp)).symm ((o', r'), c)) =
        C.idealFinal U (o', r') * (((B o' * U) ^ n * A o').mulVec (ϕ o')) c := by
      intro o' r' c
      have h := (hstate (Fin.last (s + n))).2 (by simp) ((appendEquivGe C n (Fin.last (s + n)) (by simp)).symm ((o', r'), c))
      dsimp only at h
      simp only [Equiv.apply_symm_apply, Fin.val_last, Nat.add_sub_cancel_left] at h
      exact h
    simp_rw [hst]
    rw [sum_eq_single o]
    · rw [sum_eq_single r]
      · by_cases hb : decide (a = a₀ o) = b
        · simp only [hb, and_self, ↓reduceIte]
          have hpull : ∑ c : Fin d, (A o)ᴴ a c * (C.idealFinal U (o, r) *
              (((B o * U) ^ n * A o).mulVec (ϕ o)) c) =
              C.idealFinal U (o, r) * (((A o)ᴴ).mulVec (((B o * U) ^ n * A o).mulVec (ϕ o))) a := by
            simp only [mulVec, dotProduct, mul_sum]; refine sum_congr rfl fun c _ => by ring
          rw [hpull, mulVec_mulVec]
          simp only [Matrix.mul_assoc]; rfl
        · simp [hb]
      · intro r' _ hr'; refine sum_eq_zero fun c _ => by simp [Ne.symm hr']
      · simp
    · intro o' _ ho'; refine sum_eq_zero fun r' _ => sum_eq_zero fun c _ => by simp [Ne.symm ho']
    · simp
  -- Step 3: Sum norms squared over Rem × Fin d
  change ∑ p : C.Rem × Fin d, ‖P.idealFinal U ((o, b), p)‖ ^ 2 = _
  rw [Fintype.sum_prod_type]
  simp_rw [hfinal]
  have hunit_vec : normSq (((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) = 1 := by
    have hBU : (B o * U)ᴴ * (B o * U) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B o)ᴴ, hB o, one_mul, hU]
    have hBUn : ∀ k : ℕ, ((B o * U) ^ k)ᴴ * (B o * U) ^ k = 1 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B o * U)ᴴ,
          hBU, one_mul, ih]
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [normSq_isometry (by rw [conjTranspose_conjTranspose]; exact hAr o),
      normSq_isometry (hBUn n), normSq_isometry (hA o), hϕ o]
  have hinner : ∀ r : C.Rem,
      ∑ a : Fin d, ‖if decide (a = a₀ o) = b then
          C.idealFinal U (o, r) * (((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) a else 0‖ ^ 2 =
      ‖C.idealFinal U (o, r)‖ ^ 2 * (if b then p_hit else 1 - p_hit) := by
    intro r
    cases b
    · -- b = false
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hterm : ∀ a : Fin d,
          ‖if decide (a = a₀ o) = false then
              C.idealFinal U (o, r) * (((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) a else 0‖ ^ 2 =
          ‖C.idealFinal U (o, r)‖ ^ 2 *
            (if a = a₀ o then 0 else ‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) a‖ ^ 2) := by
        intro a
        by_cases ha : a = a₀ o
        · simp [ha]
        · simp [ha, mul_pow]
      simp_rw [hterm, ← mul_sum]
      congr 1
      have hsum_all := hunit_vec
      unfold normSq at hsum_all
      rw [← add_sum_erase univ _ (mem_univ (a₀ o))] at hsum_all
      rw [← add_sum_erase univ _ (mem_univ (a₀ o))]
      simp only [↓reduceIte, zero_add]
      have heq : ∑ a ∈ univ.erase (a₀ o),
          (if a = a₀ o then (0 : ℝ) else ‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) a‖ ^ 2) =
          ∑ a ∈ univ.erase (a₀ o), ‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) a‖ ^ 2 :=
        sum_congr rfl fun a ha => if_neg (mem_erase.mp ha).1
      rw [heq]; linarith
    · -- b = true
      simp only [↓reduceIte]
      rw [sum_eq_single (a₀ o)]
      · simp [p_hit, mul_pow]
      · intro a _ ha; simp [ha]
      · simp
  simp_rw [hinner, ← sum_mul]
  rfl

/-- Query count helper for `appendRepeatProbe` so `s + R * n` is definitionally inductive. -/
def repeatSteps (s n : ℕ) : ℕ → ℕ
  | 0 => s
  | k + 1 => repeatSteps s n k + n

lemma repeatSteps_eq (s n R : ℕ) : repeatSteps s n R = s + R * n := by
  induction R with
  | zero => simp [repeatSteps]
  | succ k ih => simp only [repeatSteps, ih, Nat.succ_mul]; omega

lemma repeatSteps_pos {s : ℕ} (hs : 1 ≤ s) (n R : ℕ) : 1 ≤ repeatSteps s n R := by
  rw [repeatSteps_eq]; omega

/-- Repeat an adaptive probe `R` times (using `R * n` additional queries), returning `C.Out × (Fin R → Bool)`. -/
def appendRepeatProbe {d s : ℕ} (C : QueryCircuit d s) (hs : 1 ≤ s) (n : ℕ) (hn : 1 ≤ n)
    (A B : C.Out → Mat (Fin d)) (ϕ : C.Out → Fin d → ℂ) (a₀ : C.Out → Fin d)
    (hA : ∀ o, (A o)ᴴ * A o = 1) (hAr : ∀ o, A o * (A o)ᴴ = 1)
    (hB : ∀ o, (B o)ᴴ * B o = 1) (hϕ : ∀ o, normSq (ϕ o) = 1) :
    (R : ℕ) → { Q : QueryCircuit d (repeatSteps s n R) // Q.Out = (C.Out × (Fin R → Bool)) }
  | 0 => ⟨mapOut C (fun o => (o, Fin.elim0)), rfl⟩
  | k + 1 =>
    let ⟨Qk, hOutk⟩ := appendRepeatProbe C hs n hn A B ϕ a₀ hA hAr hB hϕ k
    let Qk' := mapOut Qk (fun o => cast hOutk o)
    let Qnext := appendProbe Qk' (repeatSteps_pos hs n k) n hn
      (fun p => A p.1) (fun p => B p.1) (fun p => ϕ p.1) (fun p => a₀ p.1)
      (fun p => hA p.1) (fun p => hAr p.1) (fun p => hB p.1) (fun p => hϕ p.1)
    ⟨mapOut Qnext (fun ⟨⟨o, v⟩, b⟩ => (o, Fin.snoc v b)), rfl⟩

/-- Exact i.i.d. Bernoulli product formula for `appendRepeatProbe.idealProb`. -/
theorem appendRepeatProbe_idealProb {d s : ℕ} (C : QueryCircuit d s) (hs : 1 ≤ s) (n : ℕ) (hn : 1 ≤ n)
    (A B : C.Out → Mat (Fin d)) (ϕ : C.Out → Fin d → ℂ) (a₀ : C.Out → Fin d)
    (hA : ∀ o, (A o)ᴴ * A o = 1) (hAr : ∀ o, A o * (A o)ᴴ = 1)
    (hB : ∀ o, (B o)ᴴ * B o = 1) (hϕ : ∀ o, normSq (ϕ o) = 1)
    {U : Mat (Fin d)} (hU : Uᴴ * U = 1) (R : ℕ) (o : C.Out) (v : Fin R → Bool) :
    let res := appendRepeatProbe C hs n hn A B ϕ a₀ hA hAr hB hϕ R
    res.1.idealProb U (cast res.2.symm (o, v)) =
      C.idealProb U o *
        bernWeight (‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) (a₀ o)‖ ^ 2) v := by
  induction R with
  | zero =>
    dsimp only [appendRepeatProbe]
    rw [cast_eq, mapOut_idealProb]
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hv
    rw [sum_eq_single o]
    · simp [bernWeight]
    · intro o' ho' hne; exfalso; exact hne (Prod.mk.inj (mem_filter.mp ho').2).1
    · intro h
      have hmem : o ∈ univ.filter (fun o' : C.Out => (o', (Fin.elim0 : Fin 0 → Bool)) = (o, Fin.elim0)) :=
        mem_filter.mpr ⟨mem_univ o, rfl⟩
      exact absurd hmem h
  | succ k ih =>
    dsimp only [appendRepeatProbe]
    set res_k := appendRepeatProbe C hs n hn A B ϕ a₀ hA hAr hB hϕ k
    let Qk' := mapOut res_k.1 (fun o' => cast res_k.2 o')
    let Qnext := appendProbe Qk' (repeatSteps_pos hs n k) n hn
      (fun p => A p.1) (fun p => B p.1) (fun p => ϕ p.1) (fun p => a₀ p.1)
      (fun p => hA p.1) (fun p => hAr p.1) (fun p => hB p.1) (fun p => hϕ p.1)
    change (mapOut Qnext (fun ⟨⟨o', v'⟩, b⟩ => (o', Fin.snoc v' b))).idealProb U (o, v) = _
    rw [mapOut_idealProb]
    let v_init : Fin k → Bool := Fin.init v
    let b_last : Bool := v (Fin.last k)
    have hsnoc : Fin.snoc v_init b_last = v := Fin.snoc_init_self v
    change ∑ p ∈ univ.filter (fun p : (C.Out × (Fin k → Bool)) × Bool =>
        (p.1.1, Fin.snoc p.1.2 p.2) = (o, v)), Qnext.idealProb U p = _
    rw [Finset.sum_eq_single ((o, v_init), b_last)]
    · have hstep := appendProbe_idealProb Qk' (repeatSteps_pos hs n k) n hn
        (fun p => A p.1) (fun p => B p.1) (fun p => ϕ p.1) (fun p => a₀ p.1)
        (fun p => hA p.1) (fun p => hAr p.1) (fun p => hB p.1) (fun p => hϕ p.1)
        hU (o, v_init) b_last
      dsimp only at hstep
      rw [hstep]
      have hQk'_eq : Qk'.idealProb U (o, v_init) =
          res_k.1.idealProb U (cast res_k.2.symm (o, v_init)) := by
        simp only [Qk', mapOut_idealProb]
        rw [Finset.sum_eq_single (cast res_k.2.symm (o, v_init))]
        · intro x hx hne
          exfalso
          have h1 := (mem_filter.mp hx).2
          apply hne
          have h2 := congrArg (cast res_k.2.symm) h1
          simpa using h2
        · intro h
          have hmem : cast res_k.2.symm (o, v_init) ∈
              univ.filter (fun o' : res_k.1.Out => cast res_k.2 o' = (o, v_init)) :=
            mem_filter.mpr ⟨mem_univ _, by simp⟩
          exact absurd hmem h
      rw [hQk'_eq, ih v_init, mul_assoc]
      congr 1
      unfold bernWeight
      rw [Fin.prod_univ_castSucc]
      rfl
    · intro p hp hne
      exfalso
      rcases p with ⟨⟨o', v'⟩, b'⟩
      have heq := (mem_filter.mp hp).2
      have ho' : o' = o := (Prod.mk.inj heq).1
      have hv' : Fin.snoc v' b' = v := (Prod.mk.inj heq).2
      have hv_init : v' = v_init := by
        ext i; have := congrFun hv' i.castSucc; simpa [v_init, Fin.init] using this
      have hb_last : b' = b_last := by
        have := congrFun hv' (Fin.last k); simpa [b_last] using this
      exact hne (by subst ho'; subst hv_init; subst hb_last; rfl)
    · intro h
      have hmem : ((o, v_init), b_last) ∈
          univ.filter (fun p : (C.Out × (Fin k → Bool)) × Bool =>
            (p.1.1, Fin.snoc p.1.2 p.2) = (o, v)) :=
        mem_filter.mpr ⟨mem_univ _, Prod.ext rfl hsnoc⟩
      exact absurd hmem h

/-- Survival probability lemma: if every `o ∈ G` leads to `post o v ∈ G'` with probability `≥ 1 - η`,
then `P(G') ≥ P(G) - η`. -/
lemma appendRepeatProbe_good_prob {d s : ℕ} (C : QueryCircuit d s) (hs : 1 ≤ s) (n : ℕ) (hn : 1 ≤ n)
    (A B : C.Out → Mat (Fin d)) (ϕ : C.Out → Fin d → ℂ) (a₀ : C.Out → Fin d)
    (hA : ∀ o, (A o)ᴴ * A o = 1) (hAr : ∀ o, A o * (A o)ᴴ = 1)
    (hB : ∀ o, (B o)ᴴ * B o = 1) (hϕ : ∀ o, normSq (ϕ o) = 1)
    {O' : Type} [Fintype O'] [DecidableEq O']
    (R : ℕ) (post : C.Out → (Fin R → Bool) → O')
    {U : Mat (Fin d)} (hU : Uᴴ * U = 1)
    (G : Finset C.Out) (G' : Finset O') (η : ℝ) (hη : 0 ≤ η)
    (hgood : ∀ o ∈ G,
      1 - η ≤ ∑ v ∈ univ.filter (fun v : Fin R → Bool => post o v ∈ G'),
        bernWeight (‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) (a₀ o)‖ ^ 2) v) :
    let res := appendRepeatProbe C hs n hn A B ϕ a₀ hA hAr hB hϕ R
    let Q := mapOut res.1 (fun p => let q := cast res.2 p; post q.1 q.2)
    (∑ o ∈ G, C.idealProb U o) - η ≤ ∑ o' ∈ G', Q.idealProb U o' := by
  intro res Q
  have hC_nn : ∀ o : C.Out, 0 ≤ C.idealProb U o := fun o =>
    sum_nonneg fun _ _ => sq_nonneg _
  have hC_sum : ∑ o : C.Out, C.idealProb U o = 1 := by
    have hnorm : normSq (C.idealFinal U) = 1 := by
      rw [QueryCircuit.idealFinal, normSq_isometry C.K_end_iso, C.idealState_norm hU]
    simpa [QueryCircuit.idealProb, normSq, Fintype.sum_prod_type] using hnorm
  have hG_le : ∑ o ∈ G, C.idealProb U o ≤ 1 := by
    rw [← hC_sum]; exact sum_le_univ_sum_of_nonneg hC_nn
  have hQ_sum : ∑ o' ∈ G', Q.idealProb U o' =
      ∑ o : C.Out, ∑ v ∈ univ.filter (fun v : Fin R → Bool => post o v ∈ G'),
        C.idealProb U o * bernWeight (‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) (a₀ o)‖ ^ 2) v := by
    simp only [Q, mapOut_idealProb]
    have hre : ∀ o' : O',
        ∑ p ∈ univ.filter (fun p : res.1.Out =>
            let q := cast res.2 p; post q.1 q.2 = o'), res.1.idealProb U p =
        ∑ o : C.Out, ∑ v : Fin R → Bool,
          if post o v = o' then
            C.idealProb U o * bernWeight (‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) (a₀ o)‖ ^ 2) v
          else 0 := by
      intro o'
      rw [sum_filter]
      let e : C.Out × (Fin R → Bool) ≃ res.1.Out := Equiv.cast res.2.symm
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine sum_congr rfl fun o _ => sum_congr rfl fun v _ => ?_
      have hcast : cast res.2 (e (o, v)) = (o, v) := by simp [e]
      have hprob := appendRepeatProbe_idealProb C hs n hn A B ϕ a₀ hA hAr hB hϕ hU R o v
      dsimp only
      rw [hcast]
      split_ifs with h
      · exact hprob
      · rfl
    simp_rw [hre]
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    rw [sum_comm]
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : post o v ∈ G'
    · rw [if_pos hv, sum_eq_single (post o v)]
      · simp
      · intro o' _ ho'; simp [Ne.symm ho']
      · intro h; exact absurd hv h
    · rw [if_neg hv]
      refine sum_eq_zero fun o' ho' => ?_
      have hne : post o v ≠ o' := fun h => hv (h ▸ ho')
      simp [hne]
  rw [hQ_sum]
  have hge_G : ∑ o ∈ G, ∑ v ∈ univ.filter (fun v : Fin R → Bool => post o v ∈ G'),
        C.idealProb U o * bernWeight (‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) (a₀ o)‖ ^ 2) v ≤
      ∑ o : C.Out, ∑ v ∈ univ.filter (fun v : Fin R → Bool => post o v ∈ G'),
        C.idealProb U o * bernWeight (‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) (a₀ o)‖ ^ 2) v := by
    refine sum_le_univ_sum_of_nonneg fun o => sum_nonneg fun v _ => ?_
    have hp0 : 0 ≤ ‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) (a₀ o)‖ ^ 2 := sq_nonneg _
    have hp1 : ‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) (a₀ o)‖ ^ 2 ≤ 1 := by
      have hunit : normSq (((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) = 1 := by
        have hBU : (B o * U)ᴴ * (B o * U) = 1 := by
          rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B o)ᴴ, hB o, one_mul, hU]
        have hBUn : ∀ k : ℕ, ((B o * U) ^ k)ᴴ * (B o * U) ^ k = 1 := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (B o * U)ᴴ,
              hBU, one_mul, ih]
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        rw [normSq_isometry (by rw [conjTranspose_conjTranspose]; exact hAr o),
          normSq_isometry (hBUn n), normSq_isometry (hA o), hϕ o]
      calc ‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) (a₀ o)‖ ^ 2
          ≤ normSq (((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) :=
            single_le_sum (f := fun i => ‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) i‖ ^ 2)
              (fun _ _ => sq_nonneg _) (mem_univ (a₀ o))
        _ = 1 := hunit
    exact mul_nonneg (hC_nn o) (bernWeight_nonneg hp0 hp1 v)
  have hlow : (∑ o ∈ G, C.idealProb U o) * (1 - η) ≤
      ∑ o ∈ G, ∑ v ∈ univ.filter (fun v : Fin R → Bool => post o v ∈ G'),
        C.idealProb U o * bernWeight (‖(((A o)ᴴ * (B o * U) ^ n * A o).mulVec (ϕ o)) (a₀ o)‖ ^ 2) v := by
    rw [sum_mul]
    refine sum_le_sum fun o ho => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hgood o ho) (hC_nn o)
  have hη_nn : 0 ≤ η := hη
  nlinarith

/-! ### Section 5: `L`-Stage Adaptive Zoom-In Decoder & Master Lower Bound -/

/-- Exact identity `∑_{k < L} (L - k) * 2^k = 2^(L + 1) - L - 2` (so `≤ 2 * 2^L`). -/
lemma sum_weighted_pow_two (L : ℕ) :
    ∑ k ∈ range L, (L - k) * 2 ^ k ≤ 2 * 2 ^ L := by
  have hexact : ∀ n : ℕ, ∑ k ∈ range n, (n - k) * 2 ^ k + n + 2 = 2 ^ (n + 1) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hsum2 : ∑ k ∈ range (n + 1), 2 ^ k + 1 = 2 ^ (n + 1) := by
        clear ih
        induction n with
        | zero => simp
        | succ k ihk => rw [sum_range_succ]; omega
      have hsplit : ∑ k ∈ range (n + 1), (n + 1 - k) * 2 ^ k =
          (∑ k ∈ range n, (n - k) * 2 ^ k) + ∑ k ∈ range (n + 1), 2 ^ k := by
        rw [sum_range_succ, show n + 1 - n = 1 by omega, one_mul]
        rw [sum_range_succ (f := fun k => 2 ^ k)]
        have hstep : ∑ k ∈ range n, (n + 1 - k) * 2 ^ k =
            ∑ k ∈ range n, ((n - k) * 2 ^ k + 2 ^ k) := by
          refine sum_congr rfl fun k hk => ?_
          have hkn : k < n := mem_range.mp hk
          rw [show n + 1 - k = (n - k) + 1 by omega, add_mul, one_mul]
        rw [hstep, sum_add_distrib]
        omega
      rw [hsplit]
      have hpow : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by rw [pow_succ, mul_two]
      omega
  have := hexact L
  have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
  omega

/-- Finite discrete coordinate state at stage `k`: index in `Fin (2 * 2^k + 1)` representing
`((i : ℝ) - 2^k) * (r₀ / 2^k) ∈ [-r₀, r₀]`. -/
def decodeCoord (r₀ : ℝ) (k : ℕ) (i : Fin (2 * 2 ^ k + 1)) : ℝ :=
  ((i.val : ℝ) - (2 ^ k : ℝ)) * (r₀ / (2 ^ k : ℝ))

lemma decodeCoord_abs_le {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (k : ℕ) (i : Fin (2 * 2 ^ k + 1)) :
    |decodeCoord r₀ k i| ≤ r₀ := by
  unfold decodeCoord
  have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg (div_nonneg hr₀ hpow.le)]
  have hi : (i.val : ℝ) ≤ 2 * (2 ^ k : ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have habs : |(i.val : ℝ) - (2 ^ k : ℝ)| ≤ (2 ^ k : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  calc |(i.val : ℝ) - (2 ^ k : ℝ)| * (r₀ / (2 ^ k : ℝ))
      ≤ (2 ^ k : ℝ) * (r₀ / (2 ^ k : ℝ)) := mul_le_mul_of_nonneg_right habs (div_nonneg hr₀ hpow.le)
    _ = r₀ := mul_div_cancel₀ r₀ hpow.ne'

/-- 3-way zoom-in coordinate update from stage `k` to stage `k + 1`. -/
def stepCoord (k : ℕ) (i : Fin (2 * 2 ^ k + 1)) (u_hat : ℝ) : Fin (2 * 2 ^ (k + 1) + 1) :=
  if u_hat > 3 / 8 then
    ⟨min (2 * 2 ^ (k + 1)) (2 * i.val + 1), by omega⟩
  else if u_hat < -(3 / 8) then
    ⟨2 * i.val - 1, by
      have h1 : i.val ≤ 2 * 2 ^ k := Nat.le_of_lt_succ i.isLt
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega⟩
  else
    ⟨2 * i.val, by
      have h1 : i.val ≤ 2 * 2 ^ k := Nat.le_of_lt_succ i.isLt
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega⟩

/-- If `|x| ≤ r₀`, `|x - decodeCoord r₀ k i| ≤ r₀ / 2^k`, and `|u_hat - (x - y) / (r₀ / 2^k)| ≤ 1/8`,
then `|x - decodeCoord r₀ (k+1) (stepCoord k i u_hat)| ≤ r₀ / 2^(k+1)`. -/
lemma stepCoord_sound {r₀ x u_hat : ℝ} (hr₀ : 0 < r₀) (hx : |x| ≤ r₀) (k : ℕ)
    (i : Fin (2 * 2 ^ k + 1))
    (hcur : |x - decodeCoord r₀ k i| ≤ r₀ / (2 ^ k : ℝ))
    (hest : |u_hat - (x - decodeCoord r₀ k i) / (r₀ / (2 ^ k : ℝ))| ≤ 1 / 8) :
    |x - decodeCoord r₀ (k + 1) (stepCoord k i u_hat)| ≤ r₀ / (2 ^ (k + 1) : ℝ) := by
  set y := decodeCoord r₀ k i
  set ρ := r₀ / (2 ^ k : ℝ)
  have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hρ_pos : 0 < ρ := div_pos hr₀ hpow
  have hρ_half : r₀ / (2 ^ (k + 1) : ℝ) = ρ / 2 := by
    simp only [ρ, pow_succ]; ring
  set u := (x - y) / ρ
  have hu_le : |u| ≤ 1 := by
    rw [abs_div, abs_of_pos hρ_pos, div_le_one hρ_pos]; exact hcur
  have hxy : x - y = u * ρ := (div_eq_iff hρ_pos.ne').mp rfl
  have hdiff : |u_hat - u| ≤ 1 / 8 := hest
  unfold stepCoord
  split_ifs with hhi hlo
  · -- Case 1: u_hat > 3/8 ⇒ u > 1/4 ⇒ i.val < 2 * 2^k ⇒ no clamping
    have hu_gt : 1 / 4 < u := by linarith [(abs_le.mp hdiff).2]
    have hy_lt : y < r₀ := by
      have hx_le : x ≤ r₀ := (abs_le.mp hx).2
      nlinarith
    have hi_lt : i.val < 2 * 2 ^ k := by
      by_contra hge
      have hieq : i.val = 2 * 2 ^ k := by have := i.isLt; omega
      have hy_eq : y = r₀ := by
        simp only [y, decodeCoord, hieq]
        push_cast; field_simp [hpow.ne']; ring
      linarith
    have hmin : min (2 * 2 ^ (k + 1)) (2 * i.val + 1) = 2 * i.val + 1 := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega
    have hlt_min : min (2 * 2 ^ (k + 1)) (2 * i.val + 1) < 2 * 2 ^ (k + 1) + 1 := by omega
    have hdec : decodeCoord r₀ (k + 1) ⟨min (2 * 2 ^ (k + 1)) (2 * i.val + 1), hlt_min⟩ = y + ρ / 2 := by
      unfold decodeCoord
      dsimp only
      rw [hmin]
      simp only [y, decodeCoord, ρ, pow_succ]
      push_cast; field_simp [hpow.ne']; ring
    rw [hdec, hρ_half]
    have hu1 : u ≤ 1 := (abs_le.mp hu_le).2
    rw [abs_le]
    constructor <;> nlinarith
  · -- Case 2: u_hat < -3/8 ⇒ u < -1/4 ⇒ i.val ≥ 1 ⇒ no underflow
    have hu_lt : u < -(1 / 4) := by linarith [(abs_le.mp hdiff).1]
    have hy_gt : -r₀ < y := by
      have hx_ge : -r₀ ≤ x := (abs_le.mp hx).1
      nlinarith
    have hi_pos : 1 ≤ i.val := by
      by_contra h0
      have hieq : i.val = 0 := by omega
      have hy_eq : y = -r₀ := by
        simp only [y, decodeCoord, hieq]
        push_cast; field_simp [hpow.ne']; ring
      linarith
    have hlt_sub : 2 * i.val - 1 < 2 * 2 ^ (k + 1) + 1 := by
      have h1 : i.val ≤ 2 * 2 ^ k := Nat.le_of_lt_succ i.isLt
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega
    have hdec : decodeCoord r₀ (k + 1) ⟨2 * i.val - 1, hlt_sub⟩ = y - ρ / 2 := by
      simp only [decodeCoord, y, ρ, pow_succ]
      have hcast : ((2 * i.val - 1 : ℕ) : ℝ) = 2 * (i.val : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * i.val)]; push_cast; ring
      rw [hcast]; field_simp [hpow.ne']; ring
    rw [hdec, hρ_half]
    have hu1 : -1 ≤ u := (abs_le.mp hu_le).1
    rw [abs_le]
    constructor <;> nlinarith
  · -- Case 3: |u_hat| ≤ 3/8 ⇒ |u| ≤ 1/2
    have hu_mid : |u| ≤ 1 / 2 := by
      have h1 : -(3 / 8) ≤ u_hat := not_lt.mp hlo
      have h2 : u_hat ≤ 3 / 8 := not_lt.mp hhi
      have h3 := abs_le.mp hdiff
      rw [abs_le]; constructor <;> linarith
    have hlt_2i : 2 * i.val < 2 * 2 ^ (k + 1) + 1 := by
      have h1 : i.val ≤ 2 * 2 ^ k := Nat.le_of_lt_succ i.isLt
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      omega
    have hdec : decodeCoord r₀ (k + 1) ⟨2 * i.val, hlt_2i⟩ = y := by
      simp only [decodeCoord, y, pow_succ]
      push_cast; field_simp [hpow.ne']
    rw [hdec, hρ_half]
    rw [abs_le] at hu_mid ⊢
    constructor <;> nlinarith

/-- Transport a `QueryCircuit` along a query-count equality `s₁ = s₂`. -/
private def transportCircuit {d s₁ s₂ : ℕ} (h : s₁ = s₂) (C : QueryCircuit d s₁) : QueryCircuit d s₂ :=
  h ▸ C

private lemma transportCircuit_out {d s₁ s₂ : ℕ} (h : s₁ = s₂) (C : QueryCircuit d s₁) :
    (transportCircuit h C).Out = C.Out := by subst h; rfl

private lemma transportCircuit_idealProb {d s₁ s₂ : ℕ} (h : s₁ = s₂) (C : QueryCircuit d s₁)
    (U : Mat (Fin d)) (o : (transportCircuit h C).Out) :
    (transportCircuit h C).idealProb U o = C.idealProb U (cast (transportCircuit_out h C) o) := by
  subst h; rfl

/-- Stage-`k` deterministic probe-probability approximation bound (`≤ γ * r₀ / 8`) for `r₀ = γ / (1500 * q)`. -/
private lemma probe_stage_approx {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le2 : γ ≤ 2) (hq : 0 < paramDim d r)
    (x y : CoordIdx r hsum → ℝ) (c : CoordIdx r hsum) (k : ℕ)
    (hx : ∀ c', |x c'| ≤ γ / (1500 * (paramDim d r : ℝ)))
    (hy : ∀ c', |y c'| ≤ γ / (1500 * (paramDim d r : ℝ)))
    (hxy : ∀ c', |x c' - y c'| ≤ (γ / (1500 * (paramDim d r : ℝ))) / (2 ^ k : ℝ)) :
    let r₀ := γ / (1500 * (paramDim d r : ℝ))
    |‖((residualU r hsum x y ^ (2 ^ k)).mulVec (probeVec r hsum c)) c.1.val.1‖ ^ 2 -
      (1 / 2 + 2 * (2 ^ k : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c))| ≤ γ * r₀ / 8 := by
  intro r₀
  set q : ℕ := paramDim d r
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hr₀_pos : 0 < r₀ := by positivity
  have hpow_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hpow_ge1 : (1 : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
  have hpa := probe_prob_approx r hsum x y c (2 ^ k) hr₀_pos.le (by positivity) hx hy hxy
  dsimp only at hpa
  set M : ℝ := Real.sqrt (2 * (q : ℝ)) * r₀
  set ε : ℝ := Real.sqrt (2 * (q : ℝ)) * (r₀ / (2 ^ k : ℝ))
  have hn_cast : ((2 ^ k : ℕ) : ℝ) = (2 ^ k : ℝ) := by push_cast; rfl
  have hn_eps : ((2 ^ k : ℕ) : ℝ) * ε = M := by
    rw [hn_cast]; simp only [M, ε]; field_simp [hpow_pos.ne']
  have heps_le : ε ≤ M := by
    simp only [M, ε]
    exact mul_le_mul_of_nonneg_left (div_le_self hr₀_pos.le hpow_ge1) (Real.sqrt_nonneg _)
  have hM_nn : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) hr₀_pos.le
  have hM_sq : M ^ 2 = 2 * (q : ℝ) * r₀ ^ 2 := by
    simp only [M, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (q : ℝ))]
  have hM_le : M ≤ 1 / 4 := by
    have hM2 : M ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [hM_sq]
      have hr₀_sq : r₀ ^ 2 = γ ^ 2 / (1500 ^ 2 * (q : ℝ) ^ 2) := by
        simp only [r₀, q, div_pow, mul_pow]
      rw [hr₀_sq]
      have hγ2 : γ ^ 2 ≤ 4 := by nlinarith
      have hden : (0 : ℝ) < 1500 ^ 2 * (q : ℝ) ^ 2 := by positivity
      have h1 : 2 * (q : ℝ) * (γ ^ 2 / (1500 ^ 2 * (q : ℝ) ^ 2)) =
          (2 * (q : ℝ) * γ ^ 2) / (1500 ^ 2 * (q : ℝ) ^ 2) := by ring
      rw [h1, div_le_iff₀ hden]
      nlinarith
    nlinarith
  have herr_bound :
      ((2 ^ k : ℕ) : ℝ) * (8 * M * ε + 4 * ε ^ 2) + ((2 ^ k : ℕ) : ℝ) ^ 2 * (4 * ε) ^ 2 ≤ 28 * M ^ 2 := by
    have t1 : ((2 ^ k : ℕ) : ℝ) * (8 * M * ε) = 8 * M ^ 2 := by
      calc _ = 8 * M * (((2 ^ k : ℕ) : ℝ) * ε) := by ring
        _ = 8 * M * M := by rw [hn_eps]
        _ = 8 * M ^ 2 := by ring
    have t2 : ((2 ^ k : ℕ) : ℝ) * (4 * ε ^ 2) ≤ 4 * M ^ 2 := by
      calc _ = 4 * (((2 ^ k : ℕ) : ℝ) * ε) * ε := by ring
        _ = 4 * M * ε := by rw [hn_eps]
        _ ≤ 4 * M * M := mul_le_mul_of_nonneg_left heps_le (by positivity)
        _ = 4 * M ^ 2 := by ring
    have t3 : ((2 ^ k : ℕ) : ℝ) ^ 2 * (4 * ε) ^ 2 = 16 * M ^ 2 := by
      calc _ = 16 * (((2 ^ k : ℕ) : ℝ) * ε) ^ 2 := by ring
        _ = 16 * M ^ 2 := by rw [hn_eps]
    rw [mul_add]; linarith
  have htotal : (2 + 4 * M) * (28 * M ^ 2) + (1 / 2) * (4 * M) ^ 2 ≤ γ * r₀ / 8 := by
    have h92 : (2 + 4 * M) * (28 * M ^ 2) + (1 / 2) * (4 * M) ^ 2 ≤ 92 * M ^ 2 := by
      nlinarith [sq_nonneg M]
    have hq_ne : (paramDim d r : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hqr : (q : ℝ) * r₀ = γ / 1500 := by simp only [r₀, q]; field_simp [hq_ne]
    have h184 : 92 * M ^ 2 = 184 * ((q : ℝ) * r₀) * r₀ := by rw [hM_sq]; ring
    rw [hqr] at h184
    nlinarith only [h92, h184, hγ_pos, hr₀_pos]
  have hquad : 4 * ((2 ^ k : ℕ) : ℝ) * ε = 4 * M := by
    calc _ = 4 * (((2 ^ k : ℕ) : ℝ) * ε) := by ring
      _ = 4 * M := by rw [hn_eps]
  have hcomb : (2 + 4 * ((2 ^ k : ℕ) : ℝ) * ε) *
      (((2 ^ k : ℕ) : ℝ) * (8 * M * ε + 4 * ε ^ 2) + ((2 ^ k : ℕ) : ℝ) ^ 2 * (4 * ε) ^ 2) +
      (1 / 2) * (4 * ((2 ^ k : ℕ) : ℝ) * ε) ^ 2 ≤ γ * r₀ / 8 := by
    rw [hquad]
    have h1 := mul_le_mul_of_nonneg_left herr_bound (by linarith : 0 ≤ 2 + 4 * M)
    linarith
  rw [← hn_cast]
  exact hpa.trans hcomb

/-- Single-coordinate step (`j → j + 1`) inside stage `k` of the adaptive zoom-in decoder. -/
private lemma stage_coord_step {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d)
    (hq : 0 < paramDim d r) {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le2 : γ ≤ 2)
    (hγ_le : ∀ p : OffPair r hsum, γ ≤ ‖relPhaseGap r hsum p‖)
    (e : Fin (paramDim d r) ≃ CoordIdx r hsum)
    (k Rk : ℕ) (hRk_pos : 0 < Rk) (j : ℕ) (hj : j + 1 ≤ paramDim d r)
    {sj : ℕ} (hsj : 1 ≤ sj) (Cj : QueryCircuit d sj)
    (hOutj : Cj.Out = ((CoordIdx r hsum → Fin (2 * 2 ^ k + 1)) ×
      (Fin j → Fin (2 * 2 ^ (k + 1) + 1)))) :
    let r₀ : ℝ := γ / (1500 * (paramDim d r : ℝ))
    let t₀ : ℝ := γ * r₀ / 8
    let box (x : CoordIdx r hsum → ℝ) : Finset (CoordIdx r hsum → Fin (2 * 2 ^ k + 1)) :=
      univ.filter fun y => ∀ c, |x c - decodeCoord r₀ k (y c)| ≤ r₀ / (2 ^ k : ℝ)
    ∃ (Cnext : QueryCircuit d (sj + Rk * 2 ^ k))
      (hOut_next : Cnext.Out = ((CoordIdx r hsum → Fin (2 * 2 ^ k + 1)) ×
        (Fin (j + 1) → Fin (2 * 2 ^ (k + 1) + 1)))),
      ∀ x : CoordIdx r hsum → ℝ, (∀ c, |x c| ≤ r₀) →
        (∑ o ∈ univ.filter (fun o : Cj.Out =>
            let p := cast hOutj o;
            p.1 ∈ box x ∧ ∀ l : Fin j, |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (p.2 l)| ≤
              r₀ / (2 ^ (k + 1) : ℝ)),
            Cj.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o) -
          2 * Real.exp (-(Rk : ℝ) * t₀ ^ 2) ≤
        ∑ o ∈ univ.filter (fun o : Cnext.Out =>
            let p := cast hOut_next o;
            p.1 ∈ box x ∧ ∀ l : Fin (j + 1), |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (p.2 l)| ≤
              r₀ / (2 ^ (k + 1) : ℝ)),
            Cnext.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o := by
  intro r₀ t₀ box
  have hq_pos : (0 : ℝ) < (paramDim d r : ℝ) := by exact_mod_cast hq
  have hq_ge1 : (1 : ℝ) ≤ (paramDim d r : ℝ) := by exact_mod_cast hq
  have hr₀_pos : 0 < r₀ := by positivity
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_le : t₀ ≤ 1 / 2 := by
    have hr₀_le : r₀ ≤ 2 / 1500 := by
      simp only [r₀]
      have h1 : γ / (1500 * (paramDim d r : ℝ)) ≤ 2 / (1500 * 1) :=
        div_le_div₀ (by norm_num) hγ_le2 (by positivity) (by linarith)
      linarith
    simp only [t₀]; nlinarith
  have hRk_posR : (0 : ℝ) < (Rk : ℝ) := by exact_mod_cast hRk_pos
  have hn_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  let c := e ⟨j, by omega⟩
  let Cj' : QueryCircuit d sj := mapOut Cj (fun o => cast hOutj o)
  let U₀ := basePhaseU r hsum
  let Afun : Cj'.Out → Mat (Fin d) :=
    fun p => cayley (skewMat r hsum (fun c' => decodeCoord r₀ k (p.1 c')))
  let Bfun : Cj'.Out → Mat (Fin d) :=
    fun p => Afun p * U₀ᴴ * (Afun p)ᴴ
  have hA : ∀ p, (Afun p)ᴴ * Afun p = 1 := fun p => cayley_unitary_left (skewMat_skew r hsum _)
  have hAr : ∀ p, Afun p * (Afun p)ᴴ = 1 := fun p => cayley_unitary_right (skewMat_skew r hsum _)
  have hB : ∀ p, (Bfun p)ᴴ * Bfun p = 1 := fun p => by
    simp only [Bfun, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Afun p)ᴴ (Afun p), hA p, one_mul]
    rw [← Matrix.mul_assoc U₀ U₀ᴴ, basePhaseU_unitary_right r hsum, one_mul, hAr p]
  let Qrep := appendRepeatProbe Cj' hsj (2 ^ k) hn_pos
    Afun Bfun (fun _ => probeVec r hsum c) (fun _ => c.1.val.1)
    hA hAr hB (fun _ => probeVec_normSq r hsum c) Rk
  let post : Cj'.Out → (Fin Rk → Bool) →
      (CoordIdx r hsum → Fin (2 * 2 ^ k + 1)) × (Fin (j + 1) → Fin (2 * 2 ^ (k + 1) + 1)) :=
    fun p v =>
      let p_hat := (hitCount v : ℝ) / (Rk : ℝ)
      let β := 2 * ‖relPhaseGap r hsum c.1‖ * r₀
      let u_hat := (p_hat - 1 / 2) / β
      (p.1, Fin.snoc p.2 (stepCoord k (p.1 c) u_hat))
  let Qpost := mapOut Qrep.1 (fun q => let q' := cast Qrep.2 q; post q'.1 q'.2)
  have hsteps : repeatSteps sj (2 ^ k) Rk = sj + Rk * 2 ^ k := repeatSteps_eq sj (2 ^ k) Rk
  refine ⟨transportCircuit hsteps Qpost, transportCircuit_out hsteps Qpost, fun x hx => ?_⟩
  let Ux := phaseUnitary (rootPhase m) (conjProj r hsum x)
  have hUx : Uxᴴ * Ux = 1 :=
    (phaseUnitary_unitary (conjProj_isProjMeas r hsum x) (rootPhase m) (rootPhase_norm m)).1
  let Gj : Finset Cj'.Out := univ.filter fun p =>
    p.1 ∈ box x ∧ ∀ l : Fin j, |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (p.2 l)| ≤
      r₀ / (2 ^ (k + 1) : ℝ)
  let Gj1 : Finset Qpost.Out := univ.filter fun p =>
    p.1 ∈ box x ∧ ∀ l : Fin (j + 1), |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (p.2 l)| ≤
      r₀ / (2 ^ (k + 1) : ℝ)
  have hCj'_prob : ∑ p ∈ Gj, Cj'.idealProb Ux p =
      ∑ o ∈ univ.filter (fun o : Cj.Out =>
          let p := cast hOutj o;
          p.1 ∈ box x ∧ ∀ l : Fin j, |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (p.2 l)| ≤
            r₀ / (2 ^ (k + 1) : ℝ)), Cj.idealProb Ux o := by
    simp only [Cj', Gj, mapOut_idealProb, sum_filter]
    have hpull : ∀ a : Cj'.Out,
        (if a.1 ∈ box x ∧ ∀ l : Fin j,
            |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (a.2 l)| ≤ r₀ / (2 ^ (k + 1) : ℝ) then
          ∑ o : Cj.Out, if cast hOutj o = a then Cj.idealProb Ux o else 0
        else 0) =
        ∑ o : Cj.Out,
          if a.1 ∈ box x ∧ ∀ l : Fin j,
              |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (a.2 l)| ≤ r₀ / (2 ^ (k + 1) : ℝ) then
            if cast hOutj o = a then Cj.idealProb Ux o else 0
          else 0 := fun a => by split_ifs <;> simp
    simp_rw [hpull]
    rw [sum_comm]
    refine sum_congr rfl fun o _ => ?_
    by_cases hm : (cast hOutj o).1 ∈ box x ∧
        ∀ l : Fin j, |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) ((cast hOutj o).2 l)| ≤
          r₀ / (2 ^ (k + 1) : ℝ)
    · rw [if_pos hm]
      change (∑ a : (CoordIdx r hsum → Fin (2 * 2 ^ k + 1)) × (Fin j → Fin (2 * 2 ^ (k + 1) + 1)),
          if a.1 ∈ box x ∧ ∀ (l : Fin j),
              |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (a.2 l)| ≤ r₀ / (2 ^ (k + 1) : ℝ) then
            if cast hOutj o = a then Cj.idealProb Ux o else 0
          else 0) = Cj.idealProb Ux o
      rw [Finset.sum_eq_single (cast hOutj o)]
      · simp [hm]
      · intro p _ hp; simp [Ne.symm hp]
      · simp
    · rw [if_neg hm]
      refine sum_eq_zero fun p _ => ?_
      split_ifs with h1 h2
      · exfalso; subst h2; exact hm h1
      · rfl
      · rfl
  have hgood_step : ∀ p ∈ Gj,
      1 - 2 * Real.exp (-(Rk : ℝ) * t₀ ^ 2) ≤
        ∑ v ∈ univ.filter (fun v : Fin Rk → Bool => post p v ∈ Gj1),
          bernWeight (‖(((Afun p)ᴴ * (Bfun p * Ux) ^ (2 ^ k) * Afun p).mulVec
            (probeVec r hsum c)) c.1.val.1‖ ^ 2) v := by
    intro p hp
    have hp_box := (mem_filter.mp hp).2.1
    have hp_prev := (mem_filter.mp hp).2.2
    let y : CoordIdx r hsum → ℝ := fun c' => decodeCoord r₀ k (p.1 c')
    have hconj_pow : ∀ n : ℕ, (Afun p)ᴴ * (Bfun p * Ux) ^ n * Afun p = residualU r hsum x y ^ n := by
      intro n; induction n with
      | zero => simp [hA p]
      | succ n ihn =>
        rw [pow_succ, pow_succ, ← ihn]
        calc (Afun p)ᴴ * ((Bfun p * Ux) ^ n * (Bfun p * Ux)) * Afun p
            = ((Afun p)ᴴ * (Bfun p * Ux) ^ n * Afun p) *
                ((Afun p)ᴴ * (Bfun p * Ux) * Afun p) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (Afun p) (Afun p)ᴴ, hAr p, one_mul]
          _ = ((Afun p)ᴴ * (Bfun p * Ux) ^ n * Afun p) * residualU r hsum x y := by
              congr 1
              simp only [Bfun, residualU, Ux, Afun, U₀, y, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (Afun p)ᴴ (Afun p), hA p, one_mul]
    let phit := ‖(((Afun p)ᴴ * (Bfun p * Ux) ^ (2 ^ k) * Afun p).mulVec
      (probeVec r hsum c)) c.1.val.1‖ ^ 2
    have hphit_eq : phit = ‖((residualU r hsum x y ^ (2 ^ k)).mulVec
        (probeVec r hsum c)) c.1.val.1‖ ^ 2 := by simp only [phit, hconj_pow]
    have hphit0 : 0 ≤ phit := sq_nonneg _
    have hphit1 : phit ≤ 1 := by
      rw [hphit_eq]
      have hRn : ∀ m0 : ℕ, (residualU r hsum x y ^ m0)ᴴ * residualU r hsum x y ^ m0 = 1 := by
        intro m0; induction m0 with
        | zero => simp
        | succ t iht =>
          rw [pow_succ', conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (residualU r hsum x y)ᴴ, residualU_unitary, one_mul, iht]
      have hle := opBound_coord (opBound_unitary (hRn (2 ^ k))) (probeVec r hsum c)
        (probeVec_normSq r hsum c) c.1.val.1
      nlinarith [norm_nonneg (((residualU r hsum x y ^ (2 ^ k)).mulVec (probeVec r hsum c)) c.1.val.1)]
    have happrox : |phit - (1 / 2 + 2 * (2 ^ k : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c))| ≤ t₀ := by
      rw [hphit_eq]
      exact probe_stage_approx r hsum hγ_pos hγ_le2 hq x y c k hx
        (fun c' => decodeCoord_abs_le hr₀_pos.le k (p.1 c')) (mem_filter.mp hp_box).2
    have hgood_sub : univ.filter (fun v : Fin Rk → Bool =>
          |(hitCount v : ℝ) - (Rk : ℝ) * phit| < (Rk : ℝ) * t₀) ⊆
        univ.filter (fun v : Fin Rk → Bool => post p v ∈ Gj1) := by
      intro v hv
      rw [mem_filter] at hv ⊢
      refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hp_box, fun l => ?_⟩⟩
      refine Fin.lastCases ?_ ?_ l
      · simp only [post, Fin.val_last, Fin.snoc_last]
        have hc_eq : e ⟨j, by omega⟩ = c := rfl
        rw [hc_eq]
        refine stepCoord_sound hr₀_pos (hx c) k (p.1 c) ((mem_filter.mp hp_box).2 c) ?_
        set β := 2 * ‖relPhaseGap r hsum c.1‖ * r₀
        have hβ_ge : 2 * γ * r₀ ≤ β := by
          simp only [β]; have := hγ_le c.1; nlinarith [hr₀_pos]
        have hβ_pos : 0 < β := by nlinarith [hγ_pos, hr₀_pos]
        have hp_hat_diff : |(hitCount v : ℝ) / (Rk : ℝ) - phit| < t₀ := by
          have h1 : (hitCount v : ℝ) / (Rk : ℝ) - phit =
              ((hitCount v : ℝ) - (Rk : ℝ) * phit) / (Rk : ℝ) := by field_simp [hRk_posR.ne']
          rw [h1, abs_div, abs_of_pos hRk_posR, div_lt_iff₀ hRk_posR]
          linarith only [hv.2]
        have hlin_id : 2 * (2 ^ k : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c) =
            β * ((x c - y c) / (r₀ / (2 ^ k : ℝ))) := by
          simp only [β]; field_simp [hr₀_pos.ne', (by positivity : (2 ^ k : ℝ) ≠ 0)]
        have htot : |(hitCount v : ℝ) / (Rk : ℝ) -
            (1 / 2 + β * ((x c - y c) / (r₀ / (2 ^ k : ℝ))))| ≤ 2 * t₀ := by
          rw [← hlin_id]
          calc |(hitCount v : ℝ) / (Rk : ℝ) - (1 / 2 + 2 * (2 ^ k : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c))|
              ≤ |(hitCount v : ℝ) / (Rk : ℝ) - phit| +
                  |phit - (1 / 2 + 2 * (2 ^ k : ℝ) * ‖relPhaseGap r hsum c.1‖ * (x c - y c))| := abs_sub_le _ _ _
            _ ≤ t₀ + t₀ := add_le_add hp_hat_diff.le happrox
            _ = 2 * t₀ := by ring
        have hu_diff : ((hitCount v : ℝ) / (Rk : ℝ) - 1 / 2) / β -
            (x c - y c) / (r₀ / (2 ^ k : ℝ)) =
            ((hitCount v : ℝ) / (Rk : ℝ) - (1 / 2 + β * ((x c - y c) / (r₀ / (2 ^ k : ℝ))))) / β := by
          field_simp [hβ_pos.ne']; ring
        change |((hitCount v : ℝ) / (Rk : ℝ) - 1 / 2) / β - (x c - y c) / (r₀ / (2 ^ k : ℝ))| ≤ 1 / 8
        rw [hu_diff, abs_div, abs_of_pos hβ_pos, div_le_iff₀ hβ_pos]
        calc |(hitCount v : ℝ) / (Rk : ℝ) - (1 / 2 + β * ((x c - y c) / (r₀ / (2 ^ k : ℝ))))|
            ≤ 2 * t₀ := htot
          _ = (1 / 8) * (2 * γ * r₀) := by simp only [t₀]; ring
          _ ≤ (1 / 8) * β := by linarith only [hβ_ge]
      · intro l'
        simp only [post, Fin.coe_castSucc, Fin.snoc_castSucc]
        exact hp_prev l'
    have htot_w : ∑ v : Fin Rk → Bool, bernWeight phit v = 1 := by
      have h := bernWeight_sum_mgf (R := Rk) phit 0; simpa using h
    have hsplit_w :
        (∑ v ∈ univ.filter (fun v : Fin Rk → Bool =>
            |(hitCount v : ℝ) - (Rk : ℝ) * phit| < (Rk : ℝ) * t₀), bernWeight phit v) +
        (∑ v ∈ univ.filter (fun v : Fin Rk → Bool =>
            (Rk : ℝ) * t₀ ≤ |(hitCount v : ℝ) - (Rk : ℝ) * phit|), bernWeight phit v) = 1 := by
      have hneg : univ.filter (fun v : Fin Rk → Bool =>
            (Rk : ℝ) * t₀ ≤ |(hitCount v : ℝ) - (Rk : ℝ) * phit|) =
          univ.filter (fun v : Fin Rk → Bool =>
            ¬(|(hitCount v : ℝ) - (Rk : ℝ) * phit| < (Rk : ℝ) * t₀)) := by ext v; simp [not_lt]
      rw [hneg, Finset.sum_filter_add_sum_filter_not, htot_w]
    have hhoeff := bernoulli_hoeffding (R := Rk) hphit0 hphit1 ht₀_pos.le ht₀_le
    have hmono := sum_le_sum_of_subset_of_nonneg hgood_sub
      fun v _ _ => bernWeight_nonneg hphit0 hphit1 v
    linarith only [hsplit_w, hhoeff, hmono]
  have hstep_prob := appendRepeatProbe_good_prob Cj' hsj (2 ^ k) hn_pos
    Afun Bfun (fun _ => probeVec r hsum c) (fun _ => c.1.val.1)
    hA hAr hB (fun _ => probeVec_normSq r hsum c) Rk post hUx Gj Gj1
    (2 * Real.exp (-(Rk : ℝ) * t₀ ^ 2)) (by positivity) hgood_step
  have htr_sum :
      ∑ o ∈ univ.filter (fun o : (transportCircuit hsteps Qpost).Out =>
          let p := cast (transportCircuit_out hsteps Qpost) o;
          p.1 ∈ box x ∧ ∀ l : Fin (j + 1), |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (p.2 l)| ≤
            r₀ / (2 ^ (k + 1) : ℝ)),
        (transportCircuit hsteps Qpost).idealProb Ux o =
      ∑ o ∈ Gj1, Qpost.idealProb Ux o := by
    let et : (transportCircuit hsteps Qpost).Out ≃ Qpost.Out :=
      Equiv.cast (transportCircuit_out hsteps Qpost)
    rw [sum_filter, sum_filter, ← Equiv.sum_comp et.symm]
    refine sum_congr rfl fun o _ => ?_
    have h1 : cast (transportCircuit_out hsteps Qpost) (et.symm o) = o := by simp [et]
    rw [transportCircuit_idealProb, h1]
  rw [htr_sum, ← hCj'_prob]
  exact hstep_prob

private lemma sum_half_pow_le (L : ℕ) : ∑ k ∈ range L, (1 / 2 : ℝ) ^ (L - k) ≤ 1 := by
  have hrev : ∑ k ∈ range L, (1 / 2 : ℝ) ^ (L - k) = ∑ j ∈ range L, (1 / 2 : ℝ) ^ (j + 1) := by
    refine Finset.sum_bij (fun k _ => L - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; dsimp only; rw [mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; dsimp only at heq; rw [mem_range] at hk₁ hk₂; omega
    · intro j hj; rw [mem_range] at hj
      refine ⟨L - 1 - j, mem_range.mpr (by omega), ?_⟩; dsimp only; omega
    · intro k hk; dsimp only; rw [mem_range] at hk; congr 1; omega
  rw [hrev]
  have htele : ∀ n : ℕ, ∑ j ∈ range n, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ihn => rw [sum_range_succ, ihn, pow_succ]; ring
  rw [htele L]
  have : 0 ≤ (1 / 2 : ℝ) ^ L := by positivity
  linarith

private lemma cast_trans_eq {A B C : Type} (h1 : A = B) (h2 : B = C) (x : A) :
    cast (h1.trans h2) x = cast h2 (cast h1 x) := by subst h1; subst h2; rfl

private lemma idealProb_nonneg {d s : ℕ} (C : QueryCircuit d s) (U : Mat (Fin d)) (o : C.Out) :
    0 ≤ C.idealProb U o :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Full stage-`k` sweep over all `q` coordinates, refining grid level `k` to `k + 1`. -/
private lemma stage_full_step {d m : ℕ} [NeZero m] (r : Fin m → ℕ)
    (hsum : ∑ j, r j = d) (hq : 0 < paramDim d r)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le2 : γ ≤ 2)
    (hγ_le : ∀ p : OffPair r hsum, γ ≤ ‖relPhaseGap r hsum p‖)
    (e : Fin (paramDim d r) ≃ CoordIdx r hsum)
    (k Rk sk : ℕ) (hRk_pos : 0 < Rk) (hsk1 : 1 ≤ sk)
    (Ck : QueryCircuit d sk)
    (hOutk : Ck.Out = (CoordIdx r hsum → Fin (2 * 2 ^ k + 1))) :
    let r₀ : ℝ := γ / (1500 * (paramDim d r : ℝ))
    let t₀ : ℝ := γ * r₀ / 8
    let targetBox (k' : ℕ) (x : CoordIdx r hsum → ℝ) :
        Finset (CoordIdx r hsum → Fin (2 * 2 ^ k' + 1)) :=
      univ.filter fun y => ∀ c, |x c - decodeCoord r₀ k' (y c)| ≤ r₀ / (2 ^ k' : ℝ)
    ∃ (Cnext : QueryCircuit d (sk + paramDim d r * (Rk * 2 ^ k)))
      (hOut_next : Cnext.Out = (CoordIdx r hsum → Fin (2 * 2 ^ (k + 1) + 1))),
      ∀ x : CoordIdx r hsum → ℝ, (∀ c, |x c| ≤ r₀) →
        (∑ o ∈ univ.filter (fun o : Ck.Out => cast hOutk o ∈ targetBox k x),
            Ck.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o) -
          (paramDim d r : ℝ) * (2 * Real.exp (-(Rk : ℝ) * t₀ ^ 2)) ≤
          ∑ o ∈ univ.filter (fun o : Cnext.Out => cast hOut_next o ∈ targetBox (k + 1) x),
            Cnext.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o := by
  intro r₀ t₀ targetBox
  let q : ℕ := paramDim d r
  have hsweep : ∀ j : ℕ, (hj : j ≤ q) →
      ∃ (Cs : QueryCircuit d (sk + j * (Rk * 2 ^ k)))
        (hOuts : Cs.Out = ((CoordIdx r hsum → Fin (2 * 2 ^ k + 1)) ×
          (Fin j → Fin (2 * 2 ^ (k + 1) + 1)))),
        ∀ x : CoordIdx r hsum → ℝ, (∀ c, |x c| ≤ r₀) →
          (∑ o ∈ univ.filter (fun o : Ck.Out => cast hOutk o ∈ targetBox k x),
              Ck.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o) -
            (j : ℝ) * (2 * Real.exp (-(Rk : ℝ) * t₀ ^ 2)) ≤
            ∑ o ∈ univ.filter (fun o : Cs.Out =>
                let p := cast hOuts o;
                p.1 ∈ targetBox k x ∧
                  ∀ l : Fin j, |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (p.2 l)| ≤
                    r₀ / (2 ^ (k + 1) : ℝ)),
              Cs.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o := by
    intro j hj
    induction j with
    | zero =>
      let C0 := mapOut Ck (fun o => (cast hOutk o, (Fin.elim0 : Fin 0 → Fin (2 * 2 ^ (k + 1) + 1))))
      have h0 : sk = sk + 0 * (Rk * 2 ^ k) := by simp
      refine ⟨transportCircuit h0 C0, transportCircuit_out h0 C0, fun x _ => ?_⟩
      simp only [Nat.cast_zero, zero_mul, sub_zero, IsEmpty.forall_iff, and_true]
      have htr0 : ∑ o ∈ univ.filter (fun o : (transportCircuit h0 C0).Out =>
            (cast (transportCircuit_out h0 C0) o).1 ∈ targetBox k x),
          (transportCircuit h0 C0).idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o =
        ∑ o ∈ univ.filter (fun o : C0.Out => o.1 ∈ targetBox k x),
          C0.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o := by
        let et : (transportCircuit h0 C0).Out ≃ C0.Out := Equiv.cast (transportCircuit_out h0 C0)
        rw [sum_filter, sum_filter, ← Equiv.sum_comp et.symm]
        refine sum_congr rfl fun o _ => ?_
        have h1 : cast (transportCircuit_out h0 C0) (et.symm o) = o := by simp [et]
        rw [transportCircuit_idealProb, h1]
      rw [htr0]
      have heq : ∑ o ∈ univ.filter (fun o : C0.Out => o.1 ∈ targetBox k x),
            C0.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o =
          ∑ o ∈ univ.filter (fun o : Ck.Out => cast hOutk o ∈ targetBox k x),
            Ck.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o := by
        simp only [C0, mapOut_idealProb, sum_filter]
        have hpull : ∀ a : C0.Out,
            (if a.1 ∈ targetBox k x then
              ∑ o : Ck.Out, if (cast hOutk o, (Fin.elim0 : Fin 0 → Fin (2 * 2 ^ (k + 1) + 1))) = a then
                Ck.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o else 0
            else 0) =
            ∑ o : Ck.Out,
              if a.1 ∈ targetBox k x then
                if (cast hOutk o, (Fin.elim0 : Fin 0 → Fin (2 * 2 ^ (k + 1) + 1))) = a then
                  Ck.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o else 0
              else 0 := fun a => by split_ifs <;> simp
        simp_rw [hpull]
        rw [sum_comm]
        refine sum_congr rfl fun o _ => ?_
        by_cases hm : cast hOutk o ∈ targetBox k x
        · rw [if_pos hm]
          change (∑ a : (CoordIdx r hsum → Fin (2 * 2 ^ k + 1)) × (Fin 0 → Fin (2 * 2 ^ (k + 1) + 1)),
              if a.1 ∈ targetBox k x then
                if (cast hOutk o, (Fin.elim0 : Fin 0 → Fin (2 * 2 ^ (k + 1) + 1))) = a then
                  Ck.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o else 0
              else 0) = Ck.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o
          rw [Finset.sum_eq_single (cast hOutk o, (Fin.elim0 : Fin 0 → Fin (2 * 2 ^ (k + 1) + 1)))]
          · simp [hm]
          · intro p _ hp; simp [Ne.symm hp]
          · simp
        · rw [if_neg hm]
          refine sum_eq_zero fun p _ => ?_
          split_ifs with h1 h2
          · exfalso
            have hp1 : cast hOutk o = p.1 := congrArg Prod.fst h2
            exact hm (hp1 ▸ h1)
          · rfl
          · rfl
      rw [heq]
    | succ j ihj =>
      obtain ⟨Cj, hOutj, hprobj⟩ := ihj (by omega)
      obtain ⟨Cnext, hOut_next, hstep⟩ := stage_coord_step r hsum hq hγ_pos hγ_le2 hγ_le e
        k Rk hRk_pos j hj (by omega) Cj hOutj
      have hsteps : sk + j * (Rk * 2 ^ k) + Rk * 2 ^ k = sk + (j + 1) * (Rk * 2 ^ k) := by
        rw [Nat.succ_mul]; omega
      refine ⟨transportCircuit hsteps Cnext,
        (transportCircuit_out hsteps Cnext).trans hOut_next, fun x hx => ?_⟩
      have htr : ∑ o ∈ univ.filter (fun o : (transportCircuit hsteps Cnext).Out =>
            let p := cast ((transportCircuit_out hsteps Cnext).trans hOut_next) o;
            p.1 ∈ targetBox k x ∧
              ∀ l : Fin (j + 1), |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (p.2 l)| ≤
                r₀ / (2 ^ (k + 1) : ℝ)),
          (transportCircuit hsteps Cnext).idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o =
        ∑ o ∈ univ.filter (fun o : Cnext.Out =>
            let p := cast hOut_next o;
            p.1 ∈ targetBox k x ∧
              ∀ l : Fin (j + 1), |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (p.2 l)| ≤
                r₀ / (2 ^ (k + 1) : ℝ)),
          Cnext.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o := by
        let et : (transportCircuit hsteps Cnext).Out ≃ Cnext.Out :=
          Equiv.cast (transportCircuit_out hsteps Cnext)
        rw [sum_filter, sum_filter, ← Equiv.sum_comp et.symm]
        refine sum_congr rfl fun o _ => ?_
        have h1 : cast (transportCircuit_out hsteps Cnext) (et.symm o) = o := by simp [et]
        have h2 : cast ((transportCircuit_out hsteps Cnext).trans hOut_next) (et.symm o) =
            cast hOut_next o := by
          rw [cast_trans_eq (transportCircuit_out hsteps Cnext) hOut_next, h1]
        rw [transportCircuit_idealProb, h1, h2]
      rw [htr]
      have h1 := hprobj x hx
      have h2 := hstep x hx
      have hcast_j : ((j + 1 : ℕ) : ℝ) * (2 * Real.exp (-(Rk : ℝ) * t₀ ^ 2)) =
          (j : ℝ) * (2 * Real.exp (-(Rk : ℝ) * t₀ ^ 2)) + 2 * Real.exp (-(Rk : ℝ) * t₀ ^ 2) := by
        push_cast; ring
      linarith only [h1, h2, hcast_j]
  obtain ⟨Cq, hOutq, hprobq⟩ := hsweep q le_rfl
  let Cnext : QueryCircuit d (sk + q * (Rk * 2 ^ k)) :=
    mapOut Cq (fun o => fun c => (cast hOutq o).2 (e.symm c))
  refine ⟨Cnext, rfl, fun x hx => ?_⟩
  let Ux := phaseUnitary (rootPhase m) (conjProj r hsum x)
  have hsub_next :
      ∑ o ∈ univ.filter (fun o : Cq.Out =>
          let p := cast hOutq o;
          p.1 ∈ targetBox k x ∧
            ∀ l : Fin q, |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) (p.2 l)| ≤
              r₀ / (2 ^ (k + 1) : ℝ)), Cq.idealProb Ux o ≤
      ∑ o ∈ univ.filter (fun o : Cnext.Out => o ∈ targetBox (k + 1) x), Cnext.idealProb Ux o := by
    simp only [Cnext, mapOut_idealProb, sum_filter]
    have hpull : ∀ a : Cnext.Out,
        (if a ∈ targetBox (k + 1) x then
          ∑ o : Cq.Out, if (fun c => (cast hOutq o).2 (e.symm c)) = a then Cq.idealProb Ux o else 0
        else 0) =
        ∑ o : Cq.Out,
          if a ∈ targetBox (k + 1) x then
            if (fun c => (cast hOutq o).2 (e.symm c)) = a then Cq.idealProb Ux o else 0
          else 0 := fun a => by split_ifs <;> simp
    simp_rw [hpull]
    rw [sum_comm]
    refine sum_le_sum fun o _ => ?_
    by_cases hgood : (cast hOutq o).1 ∈ targetBox k x ∧
        ∀ l : Fin q, |x (e ⟨l.val, by omega⟩) - decodeCoord r₀ (k + 1) ((cast hOutq o).2 l)| ≤
          r₀ / (2 ^ (k + 1) : ℝ)
    · rw [if_pos hgood]
      let y_new : CoordIdx r hsum → Fin (2 * 2 ^ (k + 1) + 1) :=
        fun c => (cast hOutq o).2 (e.symm c)
      have hy_mem : y_new ∈ targetBox (k + 1) x := by
        rw [mem_filter]
        refine ⟨mem_univ _, fun c => ?_⟩
        have h1 := hgood.2 (e.symm c)
        simpa [y_new] using h1
      have hsum_eq : (∑ o' : CoordIdx r hsum → Fin (2 * 2 ^ (k + 1) + 1),
            if o' ∈ targetBox (k + 1) x then
              if y_new = o' then Cq.idealProb Ux o else 0
            else 0) = Cq.idealProb Ux o := by
        rw [Finset.sum_eq_single y_new]
        · simp [hy_mem]
        · intro o' _ ho'; simp [Ne.symm ho']
        · simp
      exact le_of_eq hsum_eq.symm
    · rw [if_neg hgood]
      exact sum_nonneg fun o' _ => by
        split_ifs
        · exact idealProb_nonneg Cq Ux o
        · exact le_rfl
        · exact le_rfl
  simp only [cast_eq]
  exact le_trans (hprobq x hx) hsub_next

/-- **Adaptive `L`-stage zoom-in decoder**: distinguishes `(2^(L-2))^q` rank-`r` projective
measurements with ideal success probability `≥ 3/4` using at most `1 + 2 * q * C_rep * 2^L` queries. -/
theorem adaptive_decoder_exists {d m : ℕ} [NeZero m] (r : Fin m → ℕ)
    (hsum : ∑ j, r j = d) (hq : 0 < paramDim d r) :
    ∃ (r₀ : ℝ) (C_rep : ℕ), 0 < r₀ ∧ 0 < C_rep ∧
      ∀ L : ℕ, 2 ≤ L →
        ∃ (s : ℕ) (C : QueryCircuit d s),
          s ≤ 1 + 2 * paramDim d r * C_rep * 2 ^ L ∧
          ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
            (P : I → Fin m → Mat (Fin d)) (S : I → Finset C.Out),
            Fintype.card I = (2 ^ (L - 2)) ^ paramDim d r ∧
            (∀ i, IsProjMeas r (P i)) ∧
            (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
            (∀ i, (3 / 4 : ℝ) ≤ ∑ o ∈ S i, C.idealProb (phaseUnitary (rootPhase m) (P i)) o) := by
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    simp [paramDim] at hq
  haveI : NeZero d := ⟨hd_pos.ne'⟩
  -- Nonempty OffPair since 2 * card OffPair = paramDim d r > 0
  have hoff_card : 0 < Fintype.card (OffPair r hsum) := by
    have h := card_coordIdx r hsum
    rw [Fintype.card_prod, Fintype.card_fin] at h
    omega
  have hoff_ne : (univ : Finset (OffPair r hsum)).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp hoff_card
  let γ : ℝ := univ.inf' hoff_ne (fun p : OffPair r hsum => ‖relPhaseGap r hsum p‖)
  have hγ_pos : 0 < γ := by
    rw [Finset.lt_inf'_iff]
    exact fun p _ => norm_pos_iff.mpr (relPhaseGap_ne_zero r hsum p)
  have hγ_le : ∀ p : OffPair r hsum, γ ≤ ‖relPhaseGap r hsum p‖ := fun p =>
    Finset.inf'_le _ (mem_univ p)
  have hγ_le2 : γ ≤ 2 := by
    obtain ⟨p₀, _⟩ := hoff_ne
    calc γ ≤ ‖relPhaseGap r hsum p₀‖ := hγ_le p₀
      _ = ‖star (rootPhase m (blockOf r hsum p₀.val.1)) * rootPhase m (blockOf r hsum p₀.val.2) - 1‖ := rfl
      _ ≤ ‖star (rootPhase m (blockOf r hsum p₀.val.1)) * rootPhase m (blockOf r hsum p₀.val.2)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [norm_mul, norm_star, rootPhase_norm, rootPhase_norm, norm_one]; norm_num
  let q : ℕ := paramDim d r
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let r₀ : ℝ := γ / (1500 * (q : ℝ))
  have hr₀_pos : 0 < r₀ := by positivity
  let t₀ : ℝ := γ * r₀ / 8
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_le : t₀ ≤ 1 / 2 := by
    have hr₀_le : r₀ ≤ 2 / 1500 := by
      simp only [r₀]
      have h1 : γ / (1500 * (q : ℝ)) ≤ 2 / (1500 * 1) :=
        div_le_div₀ (by norm_num) hγ_le2 (by positivity) (by linarith)
      linarith
    simp only [t₀]; nlinarith
  -- Choose C_rep so exp(-C_rep * t₀^2) ≤ 1 / (32 * q) (in fact ≤ 1 / (16 * q) * (1/2) per stage)
  let C_rep : ℕ := Nat.ceil ((Real.log (16 * (q : ℝ)) + 1) / t₀ ^ 2) + 1
  have hCrep_pos : 0 < C_rep := Nat.succ_pos _
  have hCrep_bound : ∀ j : ℕ, 1 ≤ j →
      2 * Real.exp (-((C_rep * j : ℕ) : ℝ) * t₀ ^ 2) ≤ (1 / (8 * (q : ℝ))) * (1 / 2 : ℝ) ^ j := by
    intro j hj
    have hceil : (Real.log (16 * (q : ℝ)) + 1) / t₀ ^ 2 ≤ (C_rep : ℝ) := by
      calc (Real.log (16 * (q : ℝ)) + 1) / t₀ ^ 2
          ≤ (Nat.ceil ((Real.log (16 * (q : ℝ)) + 1) / t₀ ^ 2) : ℝ) := Nat.le_ceil _
        _ ≤ (C_rep : ℝ) := by simp only [C_rep]; push_cast; linarith
    have h1 : Real.log (16 * (q : ℝ)) + 1 ≤ (C_rep : ℝ) * t₀ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos ht₀_pos)).mp hceil
    have hlog_nn : 0 ≤ Real.log (16 * (q : ℝ)) := Real.log_nonneg (by linarith)
    have hlog2 : Real.log 2 ≤ 1 := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2e
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hexp_arg : Real.log (16 * (q : ℝ)) + (j : ℝ) * Real.log 2 ≤ ((C_rep * j : ℕ) : ℝ) * t₀ ^ 2 := by
      push_cast
      have : (j : ℝ) * (Real.log (16 * (q : ℝ)) + 1) ≤ (j : ℝ) * ((C_rep : ℝ) * t₀ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      nlinarith
    have hle_exp : Real.exp (-((C_rep * j : ℕ) : ℝ) * t₀ ^ 2) ≤
        Real.exp (-(Real.log (16 * (q : ℝ)) + (j : ℝ) * Real.log 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrhs : Real.exp (-(Real.log (16 * (q : ℝ)) + (j : ℝ) * Real.log 2)) =
        (1 / (16 * (q : ℝ))) * (1 / 2 : ℝ) ^ j := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), ← one_div]
      congr 1
      rw [← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), ← one_div]
    rw [hrhs] at hle_exp
    have h2 : 2 * ((1 / (16 * (q : ℝ))) * (1 / 2 : ℝ) ^ j) = (1 / (8 * (q : ℝ))) * (1 / 2 : ℝ) ^ j := by ring
    linarith
  refine ⟨r₀, C_rep, hr₀_pos, hCrep_pos, fun L hL => ?_⟩
  -- Equivalence Fin q ≃ CoordIdx r hsum
  let e : Fin q ≃ CoordIdx r hsum := (Fintype.equivFinOfCardEq (card_coordIdx r hsum)).symm
  -- Build L-stage circuit iteratively with survival invariant
  let targetBox (k : ℕ) (x : CoordIdx r hsum → ℝ) :
      Finset (CoordIdx r hsum → Fin (2 * 2 ^ k + 1)) :=
    univ.filter fun y => ∀ c, |x c - decodeCoord r₀ k (y c)| ≤ r₀ / (2 ^ k : ℝ)
  have hbuild : ∀ K : ℕ, K ≤ L →
      ∃ (s : ℕ) (C : QueryCircuit d s)
        (hOut : C.Out = (CoordIdx r hsum → Fin (2 * 2 ^ K + 1))),
        1 ≤ s ∧
        s = 1 + q * C_rep * ∑ k ∈ range K, (L - k) * 2 ^ k ∧
        ∀ x : CoordIdx r hsum → ℝ, (∀ c, |x c| ≤ r₀) →
          1 - (1 / 8 : ℝ) * ∑ k ∈ range K, (1 / 2 : ℝ) ^ (L - k) ≤
            ∑ o ∈ univ.filter (fun o : C.Out => cast hOut o ∈ targetBox K x),
              C.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o := by
    intro K hKL
    induction K with
    | zero =>
      let y0 : CoordIdx r hsum → Fin (2 * 2 ^ 0 + 1) := fun _ => ⟨1, by norm_num⟩
      let C0 : QueryCircuit d 1 := mapOut (unitCircuit d) (fun _ => y0)
      refine ⟨1, C0, rfl, le_rfl, by simp, fun x hx => ?_⟩
      simp only [range_zero, sum_empty, mul_zero, sub_zero, cast_eq]
      have hy0_mem : y0 ∈ targetBox 0 x := by
        rw [mem_filter]
        refine ⟨mem_univ _, fun c => ?_⟩
        have hdec : decodeCoord r₀ 0 (y0 c) = 0 := by simp [y0, decodeCoord]
        rw [hdec, sub_zero, pow_zero, div_one]
        exact hx c
      have hU := (phaseUnitary_unitary (conjProj_isProjMeas r hsum x) (rootPhase m) (rootPhase_norm m)).1
      calc (1 : ℝ) = C0.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) y0 := by
              simp only [C0, mapOut_idealProb, Finset.filter_true]
              change 1 = ∑ u : PUnit, (unitCircuit d).idealProb _ u
              rw [Fintype.sum_unique]
              exact (unitCircuit_idealProb d hU).symm
        _ ≤ ∑ o ∈ univ.filter (fun o : C0.Out => o ∈ targetBox 0 x),
              C0.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o :=
            single_le_sum (f := fun o => C0.idealProb (phaseUnitary (rootPhase m) (conjProj r hsum x)) o)
              (fun o _ => sum_nonneg fun _ _ => sq_nonneg _)
              (mem_filter.mpr ⟨mem_univ y0, hy0_mem⟩)
    | succ k ih =>
      obtain ⟨sk, Ck, hOutk, hsk1, hsk_eq, hprobk⟩ := ih (by omega)
      let Rk : ℕ := C_rep * (L - k)
      have hLk : 1 ≤ L - k := by omega
      have hRk_pos : 0 < Rk := Nat.mul_pos hCrep_pos hLk
      obtain ⟨Cnext, hOut_next, hstep_k⟩ := stage_full_step r hsum hq hγ_pos hγ_le2 hγ_le e
        k Rk sk hRk_pos hsk1 Ck hOutk
      have hsnext_eq : sk + q * (Rk * 2 ^ k) =
          1 + q * C_rep * ∑ i ∈ range (k + 1), (L - i) * 2 ^ i := by
        rw [hsk_eq, sum_range_succ, mul_add]
        simp only [Rk]
        ring
      refine ⟨sk + q * (Rk * 2 ^ k), Cnext, hOut_next, by omega, hsnext_eq, fun x hx => ?_⟩
      have hprev := hprobk x hx
      have hst := hstep_k x hx
      have htail := hCrep_bound (L - k) hLk
      have hq_tail : (q : ℝ) * (2 * Real.exp (-(Rk : ℝ) * t₀ ^ 2)) ≤
          (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (L - k) := by
        have h1 : (q : ℝ) * (2 * Real.exp (-(Rk : ℝ) * t₀ ^ 2)) ≤
            (q : ℝ) * ((1 / (8 * (q : ℝ))) * (1 / 2 : ℝ) ^ (L - k)) :=
          mul_le_mul_of_nonneg_left htail hq_pos.le
        have h2 : (q : ℝ) * ((1 / (8 * (q : ℝ))) * (1 / 2 : ℝ) ^ (L - k)) =
            (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (L - k) := by
          field_simp [hq_pos.ne']
        linarith only [h1, h2]
      rw [sum_range_succ, mul_add]
      linarith only [hprev, hst, hq_tail]
  -- Instantiate hbuild at K = L
  obtain ⟨s, C, hOut, _, hs_eq, hprobL⟩ := hbuild L le_rfl
  have hs_le : s ≤ 1 + 2 * q * C_rep * 2 ^ L := by
    rw [hs_eq]
    have hsum2 := sum_weighted_pow_two L
    have h1 : q * C_rep * ∑ k ∈ range L, (L - k) * 2 ^ k ≤ q * C_rep * (2 * 2 ^ L) :=
      Nat.mul_le_mul_left _ hsum2
    have h2 : q * C_rep * (2 * 2 ^ L) = 2 * q * C_rep * 2 ^ L := by ring
    omega
  -- Target grid I := CoordIdx → Fin (2^(L - 2)) with spacing 4 * r₀ / 2^L
  let I : Type := CoordIdx r hsum → Fin (2 ^ (L - 2))
  let gridVal (idx : I) (c : CoordIdx r hsum) : ℝ :=
    -r₀ + (4 * ((idx c).val : ℝ) + 2) * (r₀ / (2 ^ L : ℝ))
  have hgrid_box : ∀ (idx : I) (c : CoordIdx r hsum), |gridVal idx c| ≤ r₀ := by
    intro idx c
    simp only [gridVal]
    have hpowL : (2 ^ L : ℝ) = 4 * (2 ^ (L - 2) : ℝ) := by
      have : L = (L - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      norm_num; ring
    have hpow_pos : (0 : ℝ) < (2 ^ L : ℝ) := by positivity
    have hi_le : ((idx c).val : ℝ) + 1 ≤ (2 ^ (L - 2) : ℝ) := by
      exact_mod_cast (idx c).isLt
    have hi0 : (0 : ℝ) ≤ ((idx c).val : ℝ) := Nat.cast_nonneg _
    have hnum_pos : 0 ≤ (4 * ((idx c).val : ℝ) + 2) * (r₀ / (2 ^ L : ℝ)) := by positivity
    have hnum_le : (4 * ((idx c).val : ℝ) + 2) * (r₀ / (2 ^ L : ℝ)) ≤ 2 * r₀ := by
      have h4 : 4 * ((idx c).val : ℝ) + 2 ≤ 2 * (2 ^ L : ℝ) := by linarith
      calc (4 * ((idx c).val : ℝ) + 2) * (r₀ / (2 ^ L : ℝ))
          ≤ (2 * (2 ^ L : ℝ)) * (r₀ / (2 ^ L : ℝ)) :=
            mul_le_mul_of_nonneg_right h4 (div_nonneg hr₀_pos.le hpow_pos.le)
        _ = 2 * r₀ := by field_simp [hpow_pos.ne']
    rw [abs_le]; constructor <;> linarith
  let P : I → Fin m → Mat (Fin d) := fun idx => conjProj r hsum (gridVal idx)
  let S : I → Finset C.Out := fun idx =>
    univ.filter fun o : C.Out => cast hOut o ∈ targetBox L (gridVal idx)
  refine ⟨s, C, hs_le, I, inferInstance, inferInstance, P, S, ?_, fun idx => conjProj_isProjMeas r hsum _, ?_, ?_⟩
  · simp [I, card_coordIdx r hsum]
  · -- Pairwise disjointness of S idx₁ and S idx₂ for idx₁ ≠ idx₂
    intro idx₁ idx₂ hne
    rw [Finset.disjoint_left]
    intro o ho₁ ho₂
    have hdiff_c : ∃ c : CoordIdx r hsum, idx₁ c ≠ idx₂ c := by
      by_contra hall; push_neg at hall; exact hne (funext hall)
    obtain ⟨c, hc⟩ := hdiff_c
    have h1 := (mem_filter.mp (mem_filter.mp ho₁).2).2 c
    have h2 := (mem_filter.mp (mem_filter.mp ho₂).2).2 c
    have hsep : 4 * (r₀ / (2 ^ L : ℝ)) ≤ |gridVal idx₁ c - gridVal idx₂ c| := by
      simp only [gridVal]
      have hsub : (-r₀ + (4 * ((idx₁ c).val : ℝ) + 2) * (r₀ / (2 ^ L : ℝ))) -
          (-r₀ + (4 * ((idx₂ c).val : ℝ) + 2) * (r₀ / (2 ^ L : ℝ))) =
          4 * (((idx₁ c).val : ℝ) - ((idx₂ c).val : ℝ)) * (r₀ / (2 ^ L : ℝ)) := by ring
      rw [hsub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (by positivity : 0 < r₀ / (2 ^ L : ℝ))]
      have hval_ne : (idx₁ c).val ≠ (idx₂ c).val := fun h => hc (Fin.ext h)
      have hge1 : (1 : ℝ) ≤ |((idx₁ c).val : ℝ) - ((idx₂ c).val : ℝ)| := by
        rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
        · have h' : ((idx₁ c).val : ℝ) + 1 ≤ ((idx₂ c).val : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have h' : ((idx₂ c).val : ℝ) + 1 ≤ ((idx₁ c).val : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hρ_pos : 0 < r₀ / (2 ^ L : ℝ) := by positivity
      nlinarith
    have htri := abs_sub_le (gridVal idx₁ c) (decodeCoord r₀ L (cast hOut o c)) (gridVal idx₂ c)
    rw [abs_sub_comm (decodeCoord r₀ L (cast hOut o c)) (gridVal idx₂ c)] at htri
    have hρ_pos : 0 < r₀ / (2 ^ L : ℝ) := by positivity
    linarith
  · -- Ideal success probability ≥ 3/4 (since (1/8) * ∑_{k<L} (1/2)^(L-k) < 1/8 < 1/4)
    intro idx
    have hbound := hprobL (gridVal idx) (hgrid_box idx)
    have hgeom := sum_half_pow_le L
    linarith only [hbound, hgeom]

/-- **Master Universal Lower Bound** (`studies/frontiers/PROGRAMMING.md`):
For any system dimension `d` and outcome ranks `r` summing to `d`, there exist constants `c > 0`
and `δ₀ > 0` such that every `D`-dimensional `δ`-accurate universal programmable detector
(`0 < δ ≤ δ₀`) satisfies `D ≥ c * δ^{-q/2}` where `q = paramDim d r = d^2 - ∑ r_j^2`. -/
theorem universal_lower_bound {d m : ℕ} [NeZero m] (r : Fin m → ℕ)
    (hsum : ∑ j, r j = d) :
    ∃ (c δ₀ : ℝ), 0 < c ∧ 0 < δ₀ ∧
      ∀ (D : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₀ → IsUniversalProgram d D r δ →
        c ≤ (D : ℝ) * (Real.sqrt δ) ^ paramDim d r := by
  by_cases hq : paramDim d r = 0
  · -- Degenerate case q = 0: any universal program needs D ≥ 1 because IsState requires trace = 1
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun D δ _ _ huniv => ?_⟩
    rw [hq, pow_zero, mul_one]
    obtain ⟨_, _, hprog⟩ := huniv
    obtain ⟨σ, hσ, _⟩ := hprog (canonProj r hsum) (canonProj_isProjMeas r hsum)
    have hD_pos : 1 ≤ D := by
      by_contra h0
      have hD0 : D = 0 := by omega
      subst hD0
      have htr := hσ.2
      simp [trace] at htr
    exact_mod_cast hD_pos
  · have hq_pos : 0 < paramDim d r := Nat.pos_of_ne_zero hq
    obtain ⟨r₀, C_rep, hr₀_pos, hCrep_pos, hdec⟩ := adaptive_decoder_exists r hsum hq_pos
    let q : ℕ := paramDim d r
    -- Constant A := 16 * (1 + 2 * q * C_rep) * √(2 * m)
    let K_q : ℕ := 1 + 2 * q * C_rep
    have hKq_pos : (0 : ℝ) < (K_q : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (NeZero.pos m)
    let A : ℝ := 8 * (K_q : ℝ) * Real.sqrt (2 * (m : ℝ))
    have hA_pos : 0 < A := by positivity
    -- Choose δ₀ so 1 / (A * √δ₀) ≥ 8 (ensuring L = Nat.log 2 ⌊1/(A √δ)⌋₊ ≥ 2)
    let δ₀ : ℝ := 1 / (64 * A ^ 2)
    have hδ₀_pos : 0 < δ₀ := by positivity
    let c : ℝ := (1 / 2) * (1 / (16 * A)) ^ q
    have hc_pos : 0 < c := by positivity
    refine ⟨c, δ₀, hc_pos, hδ₀_pos, fun D δ hδ_pos hδ_le huniv => ?_⟩
    have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ_pos
    let M_real : ℝ := 1 / (A * Real.sqrt δ)
    have hM_ge8 : 8 ≤ M_real := by
      simp only [M_real]
      rw [le_div_iff₀ (mul_pos hA_pos hsqrt_pos)]
      have hsq : (8 * (A * Real.sqrt δ)) ^ 2 ≤ 1 ^ 2 := by
        have h1 : (8 * (A * Real.sqrt δ)) ^ 2 = 64 * A ^ 2 * δ := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hδ_pos.le]; ring
        rw [h1, one_pow]
        have h2 : 64 * A ^ 2 * δ ≤ 64 * A ^ 2 * δ₀ :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
        have h3 : 64 * A ^ 2 * δ₀ = 1 := by simp only [δ₀]; field_simp [hA_pos.ne']
        linarith
      nlinarith [mul_pos hA_pos hsqrt_pos]
    let N_fl : ℕ := Nat.floor M_real
    have hN_ge8 : 8 ≤ N_fl := Nat.le_floor hM_ge8
    let L : ℕ := Nat.log 2 N_fl
    have hL_ge2 : 2 ≤ L := by
      have h23 : 2 ^ 3 ≤ N_fl := by norm_num; exact hN_ge8
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h23
      omega
    have hpowL_le : (2 ^ L : ℝ) ≤ M_real := by
      have h1 : 2 ^ L ≤ N_fl := Nat.pow_log_le_self 2 (by omega)
      calc (2 ^ L : ℝ) ≤ (N_fl : ℝ) := by exact_mod_cast h1
        _ ≤ M_real := Nat.floor_le (by linarith)
    have hpowL_ge : M_real / 4 ≤ (2 ^ L : ℝ) := by
      have h1 : N_fl < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N_fl
      have h1R : (N_fl : ℝ) < 2 * (2 ^ L : ℝ) := by
        have : (N_fl : ℝ) < ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast h1
        rw [pow_succ] at this; push_cast at this; linarith
      have h2 : M_real / 2 ≤ (N_fl : ℝ) := by
        have hlt : M_real < (N_fl : ℝ) + 1 := Nat.lt_floor_add_one M_real
        have hN8 : (8 : ℝ) ≤ (N_fl : ℝ) := by exact_mod_cast hN_ge8
        linarith
      linarith
    -- Invoke adaptive decoder at depth L
    obtain ⟨s, C, hs_le, I, _, _, P, S, hcardI, hP, hdisj, hsucc⟩ := hdec L hL_ge2
    -- Apply one_use_dimension_bound
    have hbound := one_use_dimension_bound hδ_pos.le huniv (rootPhase m) (rootPhase_norm m) C P hP S hdisj hsucc
    -- Bound 2 * s * √(2 m δ) ≤ 1/4
    have hs_real : (s : ℝ) ≤ (K_q : ℝ) * (2 ^ L : ℝ) := by
      have h2L : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by norm_num)
      have hnat : s ≤ K_q * 2 ^ L := by
        calc s ≤ 1 + 2 * q * C_rep * 2 ^ L := hs_le
          _ ≤ 1 * 2 ^ L + 2 * q * C_rep * 2 ^ L := by omega
          _ = K_q * 2 ^ L := by simp only [K_q]; ring
      exact_mod_cast hnat
    have herr_le : 2 * (s : ℝ) * Real.sqrt (2 * (m : ℝ) * δ) ≤ 1 / 4 := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (m : ℝ))]
      calc 2 * (s : ℝ) * (Real.sqrt (2 * (m : ℝ)) * Real.sqrt δ)
          ≤ 2 * ((K_q : ℝ) * (2 ^ L : ℝ)) * (Real.sqrt (2 * (m : ℝ)) * Real.sqrt δ) := by
            gcongr
        _ = (1 / 4) * (2 ^ L : ℝ) * (A * Real.sqrt δ) := by simp only [A]; ring
        _ ≤ (1 / 4) * M_real * (A * Real.sqrt δ) := by
            gcongr
        _ = 1 / 4 := by simp only [M_real]; field_simp [hA_pos.ne', hsqrt_pos.ne']
    have hcard_ge : (1 / (16 * A * Real.sqrt δ)) ^ q ≤ (Fintype.card I : ℝ) := by
      rw [hcardI]
      push_cast
      have h2Lm2 : (2 ^ (L - 2) : ℝ) = (2 ^ L : ℝ) / 4 := by
        have hL2 : L = (L - 2) + 2 := by omega
        conv_rhs => rw [hL2, pow_add]
        norm_num
      rw [h2Lm2]
      refine pow_le_pow_left₀ (by positivity) ?_ q
      have h1 : 1 / (16 * A * Real.sqrt δ) = M_real / 16 := by
        simp only [M_real]; ring
      rw [h1]
      linarith
    have hD_ge : (1 / 2) * (1 / (16 * A * Real.sqrt δ)) ^ q ≤ (D : ℝ) := by
      calc (1 / 2) * (1 / (16 * A * Real.sqrt δ)) ^ q
          ≤ (Fintype.card I : ℝ) * (1 / 2) := by linarith
        _ ≤ (Fintype.card I : ℝ) * (3 / 4 - 2 * (s : ℝ) * Real.sqrt (2 * (m : ℝ) * δ)) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        _ ≤ (D : ℝ) := hbound
    -- Multiply both sides by (√δ)^q
    have hmul := mul_le_mul_of_nonneg_right hD_ge (pow_nonneg hsqrt_pos.le q)
    have hcancel : (1 / 2) * (1 / (16 * A * Real.sqrt δ)) ^ q * (Real.sqrt δ) ^ q = c := by
      simp only [c]
      rw [mul_assoc, ← mul_pow]
      congr 2
      field_simp [hA_pos.ne', hsqrt_pos.ne']
    linarith

end ProgMeas

