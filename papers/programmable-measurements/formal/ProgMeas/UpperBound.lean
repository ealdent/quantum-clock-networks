import ProgMeas.LowerBound

/-!
# Programmable Quantum Measurements — Universal Upper Bound & Binary POVMs

Proves the matching upper bounds from `studies/frontiers/PROGRAMMING.md`:
1. `universal_upper_bound`: `D ≤ C * δ^{-q/2}` (`q = paramDim d r = d^2 - ∑ r_j^2`) for rank-`r`
   projective measurements via chart parameterization `W(X) = √(I + X²) + X`, exact 2nd-order
   Sylvester Taylor expansion, explicit polar-decomposition local surjectivity, compactness
   covering of `IsProjMeas r`, and independent coordinatewise randomized rounding.
2. `binary_povm_upper_bound` & `binary_povm_lower_bound`: exact scaling `Θ(δ^{-⌊d^2/4⌋})` for
   all binary POVMs via spectral threshold convex decomposition into rank-`k` projective programs.
-/

noncomputable section
open Matrix Finset
open scoped ComplexOrder Kronecker

namespace ProgMeas

/-! ### Section 1: Frobenius Norm & Trace Inequalities -/

/-- Squared Frobenius norm `∑ i j, ‖A i j‖^2`. -/
def frobSq {d : ℕ} (A : Mat (Fin d)) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2

/-- Frobenius norm `√(∑ i j, ‖A i j‖^2)`. -/
def frob {d : ℕ} (A : Mat (Fin d)) : ℝ := Real.sqrt (frobSq A)

lemma frobSq_nonneg {d : ℕ} (A : Mat (Fin d)) : 0 ≤ frobSq A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma frob_nonneg {d : ℕ} (A : Mat (Fin d)) : 0 ≤ frob A := Real.sqrt_nonneg _

lemma frob_sq {d : ℕ} (A : Mat (Fin d)) : frob A ^ 2 = frobSq A :=
  Real.sq_sqrt (frobSq_nonneg A)

lemma frob_zero {d : ℕ} : frob (0 : Mat (Fin d)) = 0 := by
  simp [frob, frobSq]

lemma frob_neg {d : ℕ} (A : Mat (Fin d)) : frob (-A) = frob A := by
  simp [frob, frobSq]

lemma frob_conjTranspose {d : ℕ} (A : Mat (Fin d)) : frob Aᴴ = frob A := by
  unfold frob frobSq
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [conjTranspose_apply]

lemma frobSq_eq_trace {d : ℕ} (A : Mat (Fin d)) :
    ((frobSq A : ℝ) : ℂ) = (Aᴴ * A).trace := by
  simp only [frobSq, trace, diag_apply, mul_apply, conjTranspose_apply]
  push_cast
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

lemma frob_smul {d : ℕ} (c : ℂ) (A : Mat (Fin d)) : frob (c • A) = ‖c‖ * frob A := by
  unfold frob frobSq
  have h : ∑ i : Fin d, ∑ j : Fin d, ‖(c • A) i j‖ ^ 2 = ‖c‖ ^ 2 * ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
    simp only [smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma frob_unitary_mul_left {d : ℕ} {U : Mat (Fin d)} (hU : Uᴴ * U = 1) (A : Mat (Fin d)) :
    frob (U * A) = frob A := by
  unfold frob; congr 1
  apply Complex.ofReal_injective
  rw [frobSq_eq_trace, frobSq_eq_trace, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]

lemma frob_unitary_mul_right {d : ℕ} {U : Mat (Fin d)} (hU : U * Uᴴ = 1) (A : Mat (Fin d)) :
    frob (A * U) = frob A := by
  rw [← frob_conjTranspose (A * U), conjTranspose_mul,
    frob_unitary_mul_left (by rw [conjTranspose_conjTranspose]; exact hU), frob_conjTranspose]

lemma frob_add_le {d : ℕ} (A B : Mat (Fin d)) : frob (A + B) ≤ frob A + frob B := by
  have hcs : (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖) ^ 2 ≤ frobSq A * frobSq B := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d × Fin d))
      (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
    simpa [frobSq, Fintype.sum_prod_type] using h
  have hcross : ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖ ≤ frob A * frob B := by
    have h := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      Real.sqrt_mul (frobSq_nonneg A)] at h
    exact h
  have hsq : frobSq (A + B) ≤ (frob A + frob B) ^ 2 := by
    calc frobSq (A + B)
        ≤ ∑ i : Fin d, ∑ j : Fin d, (‖A i j‖ + ‖B i j‖) ^ 2 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = frobSq A + 2 * (∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖) + frobSq B := by
          unfold frobSq
          simp only [add_sq, sum_add_distrib]
          have h2 : ∑ i : Fin d, ∑ j : Fin d, 2 * ‖A i j‖ * ‖B i j‖ =
              2 * ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ * ‖B i j‖ := by
            rw [mul_sum]; refine sum_congr rfl fun i _ => by rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
          rw [h2]
      _ ≤ frob A ^ 2 + 2 * (frob A * frob B) + frob B ^ 2 := by
          rw [frob_sq A, frob_sq B]; linarith
      _ = (frob A + frob B) ^ 2 := by ring
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (frob_nonneg A) (frob_nonneg B))] at h

lemma frob_sub_le {d : ℕ} (A B : Mat (Fin d)) : frob (A - B) ≤ frob A + frob B := by
  rw [sub_eq_add_neg, ← frob_neg B]; exact frob_add_le A (-B)

lemma frob_sum_le {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Mat (Fin d)) :
    frob (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frob (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frob_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (frob_add_le _ _).trans (add_le_add_left ih _)

lemma frob_mul_le {d : ℕ} (A B : Mat (Fin d)) : frob (A * B) ≤ frob A * frob B := by
  have hsq : frobSq (A * B) ≤ frobSq A * frobSq B := by
    unfold frobSq
    calc ∑ i : Fin d, ∑ j : Fin d, ‖(A * B) i j‖ ^ 2
        ≤ ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ k : Fin d, ‖B k j‖ ^ 2) := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          have h1 : ‖(A * B) i j‖ ≤ ∑ k : Fin d, ‖A i k‖ * ‖B k j‖ := by
            simp only [mul_apply]
            calc ‖∑ k, A i k * B k j‖ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
              _ = ∑ k, ‖A i k‖ * ‖B k j‖ := sum_congr rfl fun k _ => norm_mul _ _
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
            (sum_mul_sq_le_sq_mul_sq univ (fun k => ‖A i k‖) (fun k => ‖B k j‖))
      _ = (∑ i : Fin d, ∑ k : Fin d, ‖A i k‖ ^ 2) * (∑ k : Fin d, ∑ j : Fin d, ‖B k j‖ ^ 2) := by
          rw [sum_mul]
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum, sum_comm]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (frobSq_nonneg A)] at h

lemma frob_opBound_mul_left {d : ℕ} {P A : Mat (Fin d)} {M : ℝ}
    (hP : OpBound P M) : frob (P * A) ≤ M * frob A := by
  have hsq : frobSq (P * A) ≤ M ^ 2 * frobSq A := by
    unfold frobSq
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hcol := hP.2 (fun i => A i j)
    simpa [normSq, mulVec, dotProduct, mul_apply] using hcol
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hP.1] at h

lemma frob_opBound_mul_right {d : ℕ} {P A : Mat (Fin d)} {M : ℝ}
    (hP : OpBound Pᴴ M) : frob (A * P) ≤ M * frob A := by
  rw [← frob_conjTranspose (A * P), conjTranspose_mul]
  exact (frob_opBound_mul_left hP).trans_eq (by rw [frob_conjTranspose])

lemma frob_trace_inner_le {d : ℕ} (A B : Mat (Fin d)) :
    |(Aᴴ * B).trace.re| ≤ frob A * frob B := by
  have h1 : |(Aᴴ * B).trace.re| ≤ ‖(Aᴴ * B).trace‖ := Complex.abs_re_le_norm _
  have h2 : ‖(Aᴴ * B).trace‖ ≤ ∑ i : Fin d, ∑ j : Fin d, ‖A j i‖ * ‖B j i‖ := by
    simp only [trace, diag_apply, mul_apply, conjTranspose_apply]
    calc ‖∑ i, ∑ j, star (A j i) * B j i‖
        ≤ ∑ i, ‖∑ j, star (A j i) * B j i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖star (A j i) * B j i‖ := sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ i, ∑ j, ‖A j i‖ * ‖B j i‖ :=
          sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [norm_mul, norm_star]
  have hcs : (∑ i : Fin d, ∑ j : Fin d, ‖A j i‖ * ‖B j i‖) ^ 2 ≤ frobSq A * frobSq B := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d × Fin d))
      (fun p => ‖A p.2 p.1‖) (fun p => ‖B p.2 p.1‖)
    have hA : ∑ p : Fin d × Fin d, ‖A p.2 p.1‖ ^ 2 = frobSq A := by
      rw [Fintype.sum_prod_type, sum_comm]; rfl
    have hB : ∑ p : Fin d × Fin d, ‖B p.2 p.1‖ ^ 2 = frobSq B := by
      rw [Fintype.sum_prod_type, sum_comm]; rfl
    rw [hA, hB, Fintype.sum_prod_type] at h
    exact h
  have h3 := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.sqrt_mul (frobSq_nonneg A)] at h3
  exact h1.trans (h2.trans h3)

lemma trace_mul_state_le_frob {d : ℕ} (A : Mat (Fin d)) {ρ : Mat (Fin d)} (hρ : IsState ρ) :
    |(A * ρ).trace.re| ≤ frob A := by
  -- frobSq ρ = ∑ λ_i^2 ≤ (∑ λ_i)^2 = 1
  have hρ_frob : frob ρ ≤ 1 := by
    have hH := hρ.1.isHermitian
    let U : Mat (Fin d) := hH.eigenvectorUnitary
    let lam : Fin d → ℝ := hH.eigenvalues
    have hUl : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
    have hUr : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property)
    have hspec : ρ = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
      simpa [U, lam, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
    have htr1 : ∑ i, lam i = 1 := by
      have h1 := hH.trace_eq_sum_eigenvalues
      rw [hρ.2] at h1
      exact (Complex.ofReal_injective (by push_cast; exact h1)).symm
    have hnn : ∀ i, 0 ≤ lam i := hρ.1.eigenvalues_nonneg
    have hle1 : ∀ i, lam i ≤ 1 := fun i => by
      rw [← htr1]; exact single_le_sum (fun j _ => hnn j) (mem_univ i)
    have hf : frobSq ρ = ∑ i, (lam i) ^ 2 := by
      apply Complex.ofReal_injective
      rw [frobSq_eq_trace, hH.eq, hspec]
      calc (U * diagonal (fun i => (lam i : ℂ)) * Uᴴ * (U * diagonal (fun i => (lam i : ℂ)) * Uᴴ)).trace
          = (U * (diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) * diagonal (fun i => (lam i : ℂ))) * Uᴴ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (U * diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) * Uᴴ).trace := by
            rw [hUl, Matrix.mul_one, diagonal_mul_diagonal]
            have hdiag : diagonal (fun i => (lam i : ℂ) * (lam i : ℂ)) =
                diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ)) := by
              congr 1; ext i; push_cast; ring
            rw [hdiag]
        _ = (diagonal (fun i => ((lam i ^ 2 : ℝ) : ℂ))).trace := by
            rw [Matrix.trace_mul_cycle, hUl, Matrix.one_mul]
        _ = ((∑ i, lam i ^ 2 : ℝ) : ℂ) := by simp [trace]
    have hsq1 : frobSq ρ ≤ 1 := by
      rw [hf]
      calc ∑ i, lam i ^ 2 ≤ ∑ i, lam i := sum_le_sum fun i _ => by nlinarith [hnn i, hle1 i]
        _ = 1 := htr1
    calc frob ρ = Real.sqrt (frobSq ρ) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq1
      _ = 1 := Real.sqrt_one
  have h1 := frob_trace_inner_le Aᴴ ρ
  rw [conjTranspose_conjTranspose, frob_conjTranspose] at h1
  calc |(A * ρ).trace.re| ≤ frob A * frob ρ := h1
    _ ≤ frob A * 1 := mul_le_mul_of_nonneg_left hρ_frob (frob_nonneg A)
    _ = frob A := mul_one _

lemma frob_entry_le {d : ℕ} (A : Mat (Fin d)) (i j : Fin d) : ‖A i j‖ ≤ frob A := by
  have h1 : ‖A i j‖ ^ 2 ≤ frobSq A := by
    calc ‖A i j‖ ^ 2 ≤ ∑ b : Fin d, ‖A i b‖ ^ 2 :=
          single_le_sum (f := fun b => ‖A i b‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
      _ ≤ frobSq A := single_le_sum (f := fun a => ∑ b : Fin d, ‖A a b‖ ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq (norm_nonneg _)] at h2

/-! ### Section 2: Spectral Matrix Functions & Exact 2nd-Order Sylvester Taylor Expansion -/

/-- Functional calculus `matFunc hH f = U * diag(f ∘ λ) * Uᴴ` for Hermitian `H`. -/
def matFunc {d : ℕ} {H : Mat (Fin d)} (hH : H.IsHermitian) (f : ℝ → ℝ) : Mat (Fin d) :=
  (hH.eigenvectorUnitary : Mat (Fin d)) *
    diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) *
    (hH.eigenvectorUnitary : Mat (Fin d))ᴴ

lemma matFunc_isHermitian {d : ℕ} {H : Mat (Fin d)} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (matFunc hH f).IsHermitian := by
  let U : Mat (Fin d) := hH.eigenvectorUnitary
  change (U * diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ)ᴴ =
    U * diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij]

lemma matFunc_mul {d : ℕ} {H : Mat (Fin d)} (hH : H.IsHermitian) (f g : ℝ → ℝ) :
    matFunc hH f * matFunc hH g = matFunc hH (fun t => f t * g t) := by
  let U : Mat (Fin d) := hH.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
  unfold matFunc
  change U * diagonal _ * Uᴴ * (U * diagonal _ * Uᴴ) = _
  calc U * diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * Uᴴ *
        (U * diagonal (fun i => (g (hH.eigenvalues i) : ℂ)) * Uᴴ)
      = U * (diagonal (fun i => (f (hH.eigenvalues i) : ℂ)) * (Uᴴ * U) *
          diagonal (fun i => (g (hH.eigenvalues i) : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => ((f (hH.eigenvalues i) * g (hH.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
        rw [hUl, Matrix.mul_one, diagonal_mul_diagonal]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [diagonal_apply_ne _ hij]

lemma matFunc_id {d : ℕ} {H : Mat (Fin d)} (hH : H.IsHermitian) : matFunc hH id = H := by
  simpa [matFunc, Matrix.star_eq_conjTranspose] using hH.spectral_theorem.symm

lemma matFunc_one {d : ℕ} {H : Mat (Fin d)} (hH : H.IsHermitian) :
    matFunc hH (fun _ => 1) = 1 := by
  let U : Mat (Fin d) := hH.eigenvectorUnitary
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property)
  unfold matFunc
  change U * diagonal (fun _ => (1 : ℂ)) * Uᴴ = 1
  rw [diagonal_one, Matrix.mul_one, hUr]

/-- Any matrix commuting with `H` commutes with `matFunc hH f`. -/
lemma matFunc_commute {d : ℕ} {H B : Mat (Fin d)} (hH : H.IsHermitian) (f : ℝ → ℝ)
    (hcomm : B * H = H * B) : B * matFunc hH f = matFunc hH f * B := by
  let U : Mat (Fin d) := hH.eigenvectorUnitary
  let lam : Fin d → ℝ := hH.eigenvalues
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property)
  have hspec : H = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let C := Uᴴ * B * U
  have hC_comm : C * diagonal (fun i => (lam i : ℂ)) = diagonal (fun i => (lam i : ℂ)) * C := by
    have h1 : Uᴴ * (B * H) * U = Uᴴ * (H * B) * U := by rw [hcomm]
    rw [hspec] at h1
    calc C * diagonal (fun i => (lam i : ℂ))
        = Uᴴ * (B * (U * diagonal (fun i => (lam i : ℂ)) * Uᴴ)) * U := by
          simp only [C, Matrix.mul_assoc, hUl, Matrix.mul_one]
      _ = Uᴴ * (U * diagonal (fun i => (lam i : ℂ)) * Uᴴ * B) * U := h1
      _ = diagonal (fun i => (lam i : ℂ)) * C := by
          simp only [C, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul]
  have hCf : C * diagonal (fun i => (f (lam i) : ℂ)) = diagonal (fun i => (f (lam i) : ℂ)) * C := by
    ext i j
    simp only [mul_diagonal, diagonal_mul]
    by_cases hlam : lam i = lam j
    · rw [hlam, mul_comm]
    · have hij := congrFun (congrFun hC_comm i) j
      simp only [mul_diagonal, diagonal_mul] at hij
      have hC0 : C i j = 0 := by
        have hdiff : ((lam j - lam i : ℝ) : ℂ) * C i j = 0 := by
          push_cast; linear_combination hij
        have hne : ((lam j - lam i : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (sub_ne_zero.mpr (Ne.symm hlam))
        exact (mul_eq_zero.mp hdiff).resolve_left hne
      simp [hC0]
  have hB_eq : B = U * C * Uᴴ := by
    simp only [C, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, Matrix.mul_one]
  unfold matFunc
  change B * (U * diagonal (fun i => (f (lam i) : ℂ)) * Uᴴ) =
    (U * diagonal (fun i => (f (lam i) : ℂ)) * Uᴴ) * B
  rw [hB_eq]
  calc U * C * Uᴴ * (U * diagonal (fun i => (f (lam i) : ℂ)) * Uᴴ)
      = U * (C * (Uᴴ * U) * diagonal (fun i => (f (lam i) : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => (f (lam i) : ℂ)) * C) * Uᴴ := by rw [hUl, Matrix.mul_one, hCf]
    _ = U * diagonal (fun i => (f (lam i) : ℂ)) * Uᴴ * (U * C * Uᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hUl, Matrix.one_mul]

private lemma star_vecMul_eq_star_mulVec_conjTranspose {d : ℕ} (M : Mat (Fin d)) (v : Fin d → ℂ) :
    star v ᵥ* M = star (Mᴴ.mulVec v) := by
  ext j
  simp [vecMul, mulVec, dotProduct, conjTranspose_apply, star_sum, star_mul', mul_comm]

/-- Lower bound on Hermitian eigenvalues from quadratic form `c * ‖v‖^2 ≤ Re ⟨v, H v⟩`. -/
lemma hermitian_eig_ge {d : ℕ} {H : Mat (Fin d)} (hH : H.IsHermitian) {c : ℝ}
    (hquad : ∀ v : Fin d → ℂ, c * normSq v ≤ (star v ⬝ᵥ H.mulVec v).re) (i : Fin d) :
    c ≤ hH.eigenvalues i := by
  let U : Mat (Fin d) := hH.eigenvectorUnitary
  let lam : Fin d → ℝ := hH.eigenvalues
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
  have hspec : H = U * diagonal (fun j => (lam j : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let u : Fin d → ℂ := fun a => U a i
  have hu_norm : normSq u = 1 := by
    apply Complex.ofReal_injective
    rw [ofReal_normSq, Complex.ofReal_one]
    have h := congrFun (congrFun hUl i) i
    simpa [u, dotProduct, mul_apply, conjTranspose_apply] using h
  have hUu : Uᴴ.mulVec u = Pi.single i 1 := by
    ext j
    have h := congrFun (congrFun hUl j) i
    simp only [u, mulVec, dotProduct, mul_apply, conjTranspose_apply, one_apply] at h ⊢
    by_cases hij : j = i
    · subst hij; simpa using h
    · rw [Pi.single_eq_of_ne hij]; simpa [hij] using h
  have hHu : star u ⬝ᵥ H.mulVec u = (lam i : ℂ) := by
    have hdiag : (diagonal (fun j => (lam j : ℂ))).mulVec (Pi.single i 1) =
        (lam i : ℂ) • (Pi.single i (1 : ℂ) : Fin d → ℂ) := by
      ext a; rw [mulVec_diagonal]; by_cases ha : a = i
      · subst ha; simp
      · simp [ha]
    rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, hUu, hdiag, mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hUei : U.mulVec (Pi.single i 1) = u := by
      ext a; simp [u, mulVec, dotProduct, Pi.single_apply]
    rw [hUei, ← ofReal_normSq, hu_norm, Complex.ofReal_one, mul_one]
  have hq := hquad u
  rw [hu_norm, mul_one, hHu, Complex.ofReal_re] at hq
  exact hq

lemma hermitian_quad_ge_of_eig {d : ℕ} {H : Mat (Fin d)} (hH : H.IsHermitian) {c : ℝ}
    (heig : ∀ i, c ≤ hH.eigenvalues i) (v : Fin d → ℂ) :
    c * normSq v ≤ (star v ⬝ᵥ H.mulVec v).re := by
  let U : Mat (Fin d) := hH.eigenvectorUnitary
  let lam : Fin d → ℝ := hH.eigenvalues
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property)
  have hspec : H = U * diagonal (fun j => (lam j : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  let w : Fin d → ℂ := Uᴴ.mulVec v
  have hw_norm : normSq w = normSq v :=
    normSq_isometry (by rw [conjTranspose_conjTranspose]; exact hUr) v
  have hval : (star v ⬝ᵥ H.mulVec v).re = ∑ i, lam i * ‖w i‖ ^ 2 := by
    have h1 : star v ⬝ᵥ H.mulVec v = star w ⬝ᵥ (diagonal (fun j => (lam j : ℂ))).mulVec w := by
      rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec]
      change star v ⬝ᵥ U.mulVec ((diagonal (fun j => (lam j : ℂ))).mulVec w) = _
      rw [dotProduct_mulVec, star_vecMul_eq_star_mulVec_conjTranspose]
    rw [h1]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    have h2 : star (w i) * ((lam i : ℂ) * w i) = ((lam i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [← Complex.conj_mul', Complex.star_def]; ring
    rw [h2, Complex.ofReal_re]
  rw [hval, ← hw_norm, normSq, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (heig i) (sq_nonneg _)

/-- Unique positive-definite square root: if `S` is Hermitian positive definite and `S^2 = H`,
then `S = matFunc hH Real.sqrt`. -/
lemma matSqrt_unique {d : ℕ} {H S : Mat (Fin d)} (hH : H.IsHermitian) (hS : S.IsHermitian)
    (hH_pos : ∀ i, 0 < hH.eigenvalues i) (hS_pos : ∀ i, 0 < hS.eigenvalues i)
    (hsq : S * S = H) : S = matFunc hH Real.sqrt := by
  let T := matFunc hH Real.sqrt
  have hT_herm : T.IsHermitian := matFunc_isHermitian hH Real.sqrt
  have hT_sq : T * T = H := by
    rw [matFunc_mul]
    have heq : matFunc hH (fun t => Real.sqrt t * Real.sqrt t) = matFunc hH id := by
      unfold matFunc; congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, id_eq]; rw [Real.mul_self_sqrt (hH_pos i).le]
      · simp [diagonal_apply_ne _ hij]
    rw [heq, matFunc_id]
  have hST_comm : S * T = T * S :=
    matFunc_commute hH Real.sqrt (by rw [← hsq, Matrix.mul_assoc])
  have hprod0 : (S + T) * (S - T) = 0 := by
    rw [add_mul, mul_sub, mul_sub, hsq, hT_sq, hST_comm]; abel
  -- Show (S + T) *ᵥ v = 0 → v = 0 using positivity of quadratic forms
  have hT_quad : ∀ v : Fin d → ℂ, 0 ≤ (star v ⬝ᵥ T.mulVec v).re := by
    intro v
    let U : Mat (Fin d) := hH.eigenvectorUnitary
    let w : Fin d → ℂ := Uᴴ.mulVec v
    have hval : (star v ⬝ᵥ T.mulVec v).re = ∑ i, Real.sqrt (hH.eigenvalues i) * ‖w i‖ ^ 2 := by
      have h1 : star v ⬝ᵥ T.mulVec v =
          star w ⬝ᵥ (diagonal (fun j => (Real.sqrt (hH.eigenvalues j) : ℂ))).mulVec w := by
        unfold T matFunc; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          star_vecMul_eq_star_mulVec_conjTranspose]
      rw [h1]; simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      have h2 : star (w i) * ((Real.sqrt (hH.eigenvalues i) : ℂ) * w i) =
          ((Real.sqrt (hH.eigenvalues i) * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rw [← Complex.conj_mul', Complex.star_def]; ring
      rw [h2, Complex.ofReal_re]
    rw [hval]; exact sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  -- Minimum eigenvalue μ_S of S is strictly positive (when d > 0)
  by_cases hd0 : d = 0
  · subst hd0; ext i; exact i.elim0
  · have hne : (univ : Finset (Fin d)).Nonempty := by
      rw [univ_nonempty_iff]; exact ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    let μ : ℝ := univ.inf' hne hS.eigenvalues
    have hμ_pos : 0 < μ := by rw [Finset.lt_inf'_iff]; exact fun i _ => hS_pos i
    have hS_quad : ∀ v : Fin d → ℂ, μ * normSq v ≤ (star v ⬝ᵥ S.mulVec v).re :=
      hermitian_quad_ge_of_eig hS fun i => Finset.inf'_le _ (mem_univ i)
    -- Every column v of (S - T) satisfies (S + T) *ᵥ v = 0 ⇒ v = 0
    have hdiff0 : S - T = 0 := by
      ext i j
      let v : Fin d → ℂ := fun a => (S - T) a j
      have hv0 : (S + T).mulVec v = 0 := by
        ext a
        have h := congrFun (congrFun hprod0 a) j
        simpa [v, mulVec, dotProduct, mul_apply] using h
      have hq0 : (star v ⬝ᵥ (S + T).mulVec v).re = 0 := by rw [hv0, dotProduct_zero, Complex.zero_re]
      rw [add_mulVec, dotProduct_add, Complex.add_re] at hq0
      have hnorm0 : normSq v = 0 := by
        have h1 := hS_quad v
        have h2 := hT_quad v
        nlinarith [normSq_nonneg v]
      have hi : ‖v i‖ ^ 2 ≤ 0 := by
        calc ‖v i‖ ^ 2 ≤ normSq v := single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
          _ = 0 := hnorm0
      have hni : ‖v i‖ = 0 := by nlinarith [norm_nonneg (v i)]
      exact norm_eq_zero.mp hni
    exact sub_eq_zero.mp hdiff0

/-- Hermitian matrix `1 + X * X` for skew-Hermitian `X`. -/
lemma one_add_skew_sq_herm {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) :
    (1 + X * X).IsHermitian := by
  change (1 + X * X)ᴴ = 1 + X * X
  rw [conjTranspose_add, conjTranspose_one, conjTranspose_mul, hX, neg_mul_neg]

lemma one_add_skew_sq_eig {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) (hf : frob X ≤ 1 / 2)
    (i : Fin d) : (3 / 4 : ℝ) ≤ (one_add_skew_sq_herm hX).eigenvalues i := by
  refine hermitian_eig_ge (one_add_skew_sq_herm hX) (fun v => ?_) i
  have hq : star v ⬝ᵥ (1 + X * X).mulVec v = ((normSq v - normSq (X.mulVec v) : ℝ) : ℂ) := by
    push_cast; rw [ofReal_normSq, ofReal_normSq, add_mulVec, one_mulVec, dotProduct_add]
    have h1 : star (X.mulVec v) ⬝ᵥ X.mulVec v = -(star v ⬝ᵥ (X * X).mulVec v) := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hX, neg_mul, ← dotProduct_mulVec,
        neg_mulVec, dotProduct_neg]
    linear_combination h1
  rw [hq, Complex.ofReal_re]
  have hop : normSq (X.mulVec v) ≤ frob X ^ 2 * normSq v := (opBound_frob X).2 v
  have hf2 : frob X ^ 2 ≤ 1 / 4 := by nlinarith [frob_nonneg X]
  have hbound : normSq (X.mulVec v) ≤ (1 / 4) * normSq v := by
    have : frob X ^ 2 * normSq v ≤ (1 / 4) * normSq v :=
      mul_le_mul_of_nonneg_right hf2 (normSq_nonneg v)
    linarith [hop]
  linarith

/-- Parametric unitary `chartU hX = √(1 + X²) + X` for skew-Hermitian `X` with `frob X ≤ 1/2`. -/
def chartSqrt {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) : Mat (Fin d) :=
  matFunc (one_add_skew_sq_herm hX) Real.sqrt

def chartU {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) : Mat (Fin d) :=
  chartSqrt hX + X

lemma chartSqrt_sq {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) (hf : frob X ≤ 1 / 2) :
    chartSqrt hX * chartSqrt hX = 1 + X * X := by
  unfold chartSqrt
  rw [matFunc_mul]
  have heq : matFunc (one_add_skew_sq_herm hX) (fun t => Real.sqrt t * Real.sqrt t) =
      matFunc (one_add_skew_sq_herm hX) id := by
    unfold matFunc; congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      have hpos : 0 ≤ (one_add_skew_sq_herm hX).eigenvalues i := by
        linarith [one_add_skew_sq_eig hX hf i]
      simp only [diagonal_apply_eq, id_eq]; rw [Real.mul_self_sqrt hpos]
    · simp [diagonal_apply_ne _ hij]
  rw [heq, matFunc_id]

lemma chartSqrt_eig_ge {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) (hf : frob X ≤ 1 / 2) (i : Fin d) :
    (1 / 2 : ℝ) ≤ (matFunc_isHermitian (one_add_skew_sq_herm hX) Real.sqrt).eigenvalues i := by
  refine hermitian_eig_ge _ (fun v => ?_) i
  let hH := one_add_skew_sq_herm hX
  let U : Mat (Fin d) := hH.eigenvectorUnitary
  let w : Fin d → ℂ := Uᴴ.mulVec v
  have hw : normSq w = normSq v :=
    normSq_isometry (by rw [conjTranspose_conjTranspose]; simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property)) v
  have hval : (star v ⬝ᵥ (chartSqrt hX).mulVec v).re =
      ∑ j, Real.sqrt (hH.eigenvalues j) * ‖w j‖ ^ 2 := by
    have h1 : star v ⬝ᵥ (chartSqrt hX).mulVec v =
        star w ⬝ᵥ (diagonal (fun j => (Real.sqrt (hH.eigenvalues j) : ℂ))).mulVec w := by
      unfold chartSqrt matFunc
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        star_vecMul_eq_star_mulVec_conjTranspose]
    rw [h1]; simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    have h2 : star (w j) * ((Real.sqrt (hH.eigenvalues j) : ℂ) * w j) =
        ((Real.sqrt (hH.eigenvalues j) * ‖w j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rw [← Complex.conj_mul', Complex.star_def]; ring
    rw [h2, Complex.ofReal_re]
  change (1 / 2 : ℝ) * normSq v ≤ (star v ⬝ᵥ (chartSqrt hX).mulVec v).re
  rw [hval, ← hw, normSq, mul_sum]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h34 := one_add_skew_sq_eig hX hf j
  have h14 : (1 / 2 : ℝ) ^ 2 ≤ hH.eigenvalues j := by linarith
  have h := Real.sqrt_le_sqrt h14
  rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h

lemma chartU_unitary_left {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) (hf : frob X ≤ 1 / 2) :
    (chartU hX)ᴴ * chartU hX = 1 := by
  have hSh : (chartSqrt hX)ᴴ = chartSqrt hX := (matFunc_isHermitian _ _).eq
  have hcomm : X * chartSqrt hX = chartSqrt hX * X :=
    matFunc_commute (one_add_skew_sq_herm hX) Real.sqrt (by rw [mul_add, add_mul, mul_one, one_mul, Matrix.mul_assoc])
  unfold chartU
  rw [conjTranspose_add, hSh, hX, add_mul, mul_add, mul_add, chartSqrt_sq hX hf, neg_mul, neg_mul,
    hcomm]
  abel

lemma chartU_unitary_right {d : ℕ} {X : Mat (Fin d)} (hX : Xᴴ = -X) (hf : frob X ≤ 1 / 2) :
    chartU hX * (chartU hX)ᴴ = 1 := by
  have hSh : (chartSqrt hX)ᴴ = chartSqrt hX := (matFunc_isHermitian _ _).eq
  have hcomm : X * chartSqrt hX = chartSqrt hX * X :=
    matFunc_commute (one_add_skew_sq_herm hX) Real.sqrt (by rw [mul_add, add_mul, mul_one, one_mul, Matrix.mul_assoc])
  unfold chartU
  rw [conjTranspose_add, hSh, hX, add_mul, mul_add, mul_add, chartSqrt_sq hX hf, mul_neg, mul_neg,
    hcomm]
  abel

/-- Sylvester inverse `Syl₀` for `E ↦ S₀ * E + E * S₀` when `S₀` is Hermitian with eigenvalues `≥ 1/2`. -/
def sylvesterInv {d : ℕ} {S : Mat (Fin d)} (hS : S.IsHermitian) (M : Mat (Fin d)) : Mat (Fin d) :=
  let U : Mat (Fin d) := hS.eigenvectorUnitary
  let μ : Fin d → ℝ := hS.eigenvalues
  U * (Matrix.of fun i j => (Uᴴ * M * U) i j / ((μ i + μ j : ℝ) : ℂ)) * Uᴴ

lemma sylvesterInv_zero {d : ℕ} {S : Mat (Fin d)} (hS : S.IsHermitian) :
    sylvesterInv hS 0 = 0 := by
  unfold sylvesterInv; dsimp only
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_apply, zero_div]
  change _ * (0 : Mat (Fin d)) * _ = 0
  simp

lemma sylvesterInv_add {d : ℕ} {S : Mat (Fin d)} (hS : S.IsHermitian) (A B : Mat (Fin d)) :
    sylvesterInv hS (A + B) = sylvesterInv hS A + sylvesterInv hS B := by
  unfold sylvesterInv; dsimp only
  rw [← add_mul, ← mul_add]
  congr 2; ext i j
  simp only [of_apply, add_apply, mul_add, add_mul, add_div]

lemma sylvesterInv_smul {d : ℕ} {S : Mat (Fin d)} (hS : S.IsHermitian) (c : ℝ) (A : Mat (Fin d)) :
    sylvesterInv hS ((c : ℂ) • A) = (c : ℂ) • sylvesterInv hS A := by
  unfold sylvesterInv; dsimp only
  rw [← smul_mul_assoc, ← mul_smul_comm]
  congr 2; ext i j
  simp only [of_apply, smul_apply, smul_eq_mul, mul_smul_comm, smul_mul_assoc, mul_div_assoc]

lemma sylvesterInv_left_inv {d : ℕ} {S E : Mat (Fin d)} (hS : S.IsHermitian)
    (heig : ∀ i, (1 / 2 : ℝ) ≤ hS.eigenvalues i) :
    sylvesterInv hS (S * E + E * S) = E := by
  let U : Mat (Fin d) := hS.eigenvectorUnitary
  let μ : Fin d → ℝ := hS.eigenvalues
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.property)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.property)
  have hspec : S = U * diagonal (fun i => (μ i : ℂ)) * Uᴴ := by
    simpa [U, μ, Matrix.star_eq_conjTranspose] using hS.spectral_theorem
  have hmid : (Matrix.of fun i j => (Uᴴ * (S * E + E * S) * U) i j / ((μ i + μ j : ℝ) : ℂ)) =
      Uᴴ * E * U := by
    have hconj : Uᴴ * (S * E + E * S) * U =
        diagonal (fun i => (μ i : ℂ)) * (Uᴴ * E * U) + (Uᴴ * E * U) * diagonal (fun i => (μ i : ℂ)) := by
      rw [hspec, mul_add, add_mul]
      congr 1
      · calc Uᴴ * (U * diagonal (fun i => (μ i : ℂ)) * Uᴴ * E) * U
            = (Uᴴ * U) * diagonal (fun i => (μ i : ℂ)) * (Uᴴ * E * U) := by simp only [Matrix.mul_assoc]
          _ = diagonal (fun i => (μ i : ℂ)) * (Uᴴ * E * U) := by rw [hUl, Matrix.one_mul]
      · calc Uᴴ * (E * (U * diagonal (fun i => (μ i : ℂ)) * Uᴴ)) * U
            = (Uᴴ * E * U) * diagonal (fun i => (μ i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = (Uᴴ * E * U) * diagonal (fun i => (μ i : ℂ)) := by rw [hUl, Matrix.mul_one]
    ext i j
    rw [of_apply, hconj, add_apply, diagonal_mul, mul_diagonal]
    have hne : ((μ i + μ j : ℝ) : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < μ i + μ j := by linarith [heig i, heig j]
      exact_mod_cast hpos.ne'
    have hnum : (μ i : ℂ) * (Uᴴ * E * U) i j + (Uᴴ * E * U) i j * (μ j : ℂ) =
        ((μ i + μ j : ℝ) : ℂ) * (Uᴴ * E * U) i j := by push_cast; ring
    rw [hnum, mul_div_cancel_left₀ _ hne]
  unfold sylvesterInv
  change U * (Matrix.of fun i j => (Uᴴ * (S * E + E * S) * U) i j / ((μ i + μ j : ℝ) : ℂ)) * Uᴴ = E
  rw [hmid]
  calc U * (Uᴴ * E * U) * Uᴴ = (U * Uᴴ) * E * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = E := by rw [hUr, Matrix.one_mul, Matrix.mul_one]

lemma frob_sylvesterInv_le {d : ℕ} {S M : Mat (Fin d)} (hS : S.IsHermitian)
    (heig : ∀ i, (1 / 2 : ℝ) ≤ hS.eigenvalues i) :
    frob (sylvesterInv hS M) ≤ frob M := by
  let U : Mat (Fin d) := hS.eigenvectorUnitary
  let μ : Fin d → ℝ := hS.eigenvalues
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hS.eigenvectorUnitary.property)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.property)
  unfold sylvesterInv
  change frob (U * (Matrix.of fun i j => (Uᴴ * M * U) i j / ((μ i + μ j : ℝ) : ℂ)) * Uᴴ) ≤ frob M
  rw [frob_unitary_mul_right (by rw [conjTranspose_conjTranspose]; exact hUl),
    frob_unitary_mul_left hUl]
  have hM : frob (Uᴴ * M * U) = frob M := by
    rw [frob_unitary_mul_right hUr,
      frob_unitary_mul_left (by rw [conjTranspose_conjTranspose]; exact hUr)]
  rw [← hM]
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
  simp only [of_apply, norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hge1 : (1 : ℝ) ≤ |μ i + μ j| := by
    have : (1 : ℝ) ≤ μ i + μ j := by linarith [heig i, heig j]
    rwa [abs_of_nonneg (by linarith)]
  exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (abs_nonneg _))
    (div_le_self (norm_nonneg _) hge1) 2

lemma skew_add {d : ℕ} {X Δ : Mat (Fin d)} (hX : Xᴴ = -X) (hΔ : Δᴴ = -Δ) :
    (X + Δ)ᴴ = -(X + Δ) := by
  rw [conjTranspose_add, hX, hΔ]; abel

/-- **Exact 2nd-order Sylvester Taylor expansion of `chartU`**: for skew-Hermitian `X, Δ` with
`frob X ≤ 1/4` and `frob Δ ≤ 1/4`, `chartU (X + Δ) = chartU X + L Δ + R` with `L` ℝ-linear,
`frob (L Δ) ≤ 2 * frob Δ`, and `frob R ≤ 5 * (frob Δ)^2`. -/
lemma chartU_taylor2 {d : ℕ} {X Δ : Mat (Fin d)} (hX : Xᴴ = -X) (hΔ : Δᴴ = -Δ)
    (hfX : frob X ≤ 1 / 4) (hfΔ : frob Δ ≤ 1 / 4) :
    let hS₀ := matFunc_isHermitian (one_add_skew_sq_herm hX) Real.sqrt
    let L := fun D : Mat (Fin d) => D + sylvesterInv hS₀ (X * D + D * X)
    frob (L Δ) ≤ 2 * frob Δ ∧
    frob (chartU (skew_add hX hΔ) - chartU hX - L Δ) ≤ 5 * frob Δ ^ 2 := by
  intro hS₀ L
  have hXΔ : (X + Δ)ᴴ = -(X + Δ) := skew_add hX hΔ
  have hfXΔ : frob (X + Δ) ≤ 1 / 2 := (frob_add_le X Δ).trans (by linarith)
  have hfX_half : frob X ≤ 1 / 2 := hfX.trans (by norm_num)
  let S₀ := chartSqrt hX
  let S₁ := chartSqrt hXΔ
  have hS₁ : S₁.IsHermitian := matFunc_isHermitian (one_add_skew_sq_herm hXΔ) Real.sqrt
  have hS₀_eig : ∀ i, (1 / 2 : ℝ) ≤ hS₀.eigenvalues i := chartSqrt_eig_ge hX hfX_half
  have hS₁_eig : ∀ i, (1 / 2 : ℝ) ≤ hS₁.eigenvalues i := chartSqrt_eig_ge hXΔ hfXΔ
  let E := S₁ - S₀
  have hE_herm : E.IsHermitian := hS₁.sub hS₀
  have hsq_diff : S₁ * S₁ - S₀ * S₀ = X * Δ + Δ * X + Δ * Δ := by
    rw [chartSqrt_sq hXΔ hfXΔ, chartSqrt_sq hX hfX_half, add_mul, mul_add, mul_add]; abel
  -- Step 1: Lipschitz bound frob E ≤ frob (S₁^2 - S₀^2) ≤ frob Δ via S₁ E + E S₀ = S₁^2 - S₀^2
  have hSE : S₁ * E + E * S₀ = S₁ * S₁ - S₀ * S₀ := by
    simp only [E, mul_sub, sub_mul]; abel
  have htr_ge : frobSq E ≤ (Eᴴ * (S₁ * E + E * S₀)).trace.re := by
    have htr_one : ∀ (S : Mat (Fin d)) (hS : S.IsHermitian),
        (∀ i, (1 / 2 : ℝ) ≤ hS.eigenvalues i) → (1 / 2) * frobSq E ≤ (Eᴴ * S * E).trace.re := by
      intro S hS heig
      have hcol : (Eᴴ * S * E).trace.re = ∑ j : Fin d, (star (fun i => E i j) ⬝ᵥ S.mulVec (fun i => E i j)).re := by
        have hcomplex : (Eᴴ * S * E).trace = ∑ j : Fin d, star (fun i => E i j) ⬝ᵥ S.mulVec (fun i => E i j) := by
          simp only [trace, diag_apply, mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply]
          refine sum_congr rfl fun j _ => ?_
          calc ∑ k, (∑ i, star (E i j) * S i k) * E k j
              = ∑ k, ∑ i, star (E i j) * (S i k * E k j) :=
                sum_congr rfl fun k _ => by rw [sum_mul]; refine sum_congr rfl fun i _ => by ring
            _ = ∑ i, star (E i j) * ∑ k, S i k * E k j := by rw [sum_comm]; exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
        rw [hcomplex, Complex.re_sum]
      rw [hcol]
      have hfE : frobSq E = ∑ j : Fin d, normSq (fun i => E i j) := by
        unfold frobSq normSq; rw [sum_comm]
      rw [hfE, mul_sum]
      exact sum_le_sum fun j _ => hermitian_quad_ge_of_eig hS heig (fun i => E i j)
    have h1 := htr_one S₁ hS₁ hS₁_eig
    have h2 := htr_one S₀ hS₀ hS₀_eig
    have hcyc : (Eᴴ * (E * S₀)).trace = (Eᴴ * S₀ * E).trace := by
      rw [hE_herm.eq, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    rw [mul_add, trace_add, Complex.add_re, ← Matrix.mul_assoc Eᴴ S₁ E, hcyc]
    linarith
  have hE_le_diff : frob E ≤ frob (S₁ * S₁ - S₀ * S₀) := by
    have hup := frob_trace_inner_le E (S₁ * E + E * S₀)
    rw [hSE] at hup htr_ge
    have h1 : frob E ^ 2 ≤ frob E * frob (S₁ * S₁ - S₀ * S₀) := by
      rw [frob_sq E]; exact htr_ge.trans (le_abs_self _ |>.trans hup)
    by_cases hE0 : frob E = 0
    · rw [hE0]; exact frob_nonneg _
    · have hpos : 0 < frob E := lt_of_le_of_ne (frob_nonneg E) (Ne.symm hE0)
      nlinarith
  have hdiff_le : frob (S₁ * S₁ - S₀ * S₀) ≤ frob Δ := by
    rw [hsq_diff]
    calc frob (X * Δ + Δ * X + Δ * Δ)
        ≤ frob (X * Δ) + frob (Δ * X) + frob (Δ * Δ) :=
          (frob_add_le _ _).trans (add_le_add_right (frob_add_le _ _) _)
      _ ≤ frob X * frob Δ + frob Δ * frob X + frob Δ * frob Δ :=
          add_le_add (add_le_add (frob_mul_le _ _) (frob_mul_le _ _)) (frob_mul_le _ _)
      _ ≤ (1 / 4) * frob Δ + frob Δ * (1 / 4) + (1 / 4) * frob Δ := by
          nlinarith [frob_nonneg X, frob_nonneg Δ]
      _ ≤ frob Δ := by linarith [frob_nonneg Δ]
  have hE_le : frob E ≤ frob Δ := hE_le_diff.trans hdiff_le
  -- Step 2: Sylvester expansion S₀ E + E S₀ = (X Δ + Δ X) + (Δ^2 - E^2)
  have hSyl : S₀ * E + E * S₀ = (X * Δ + Δ * X) + (Δ * Δ - E * E) := by
    have h1 : S₀ * E + E * S₀ = (S₁ * S₁ - S₀ * S₀) - E * E := by
      simp only [E, mul_sub, sub_mul]; abel
    rw [h1, hsq_diff]; abel
  have hE_eq : E = sylvesterInv hS₀ (X * Δ + Δ * X) + sylvesterInv hS₀ (Δ * Δ - E * E) := by
    calc E = sylvesterInv hS₀ (S₀ * E + E * S₀) := (sylvesterInv_left_inv hS₀ hS₀_eig).symm
      _ = sylvesterInv hS₀ ((X * Δ + Δ * X) + (Δ * Δ - E * E)) := by rw [hSyl]
      _ = sylvesterInv hS₀ (X * Δ + Δ * X) + sylvesterInv hS₀ (Δ * Δ - E * E) := sylvesterInv_add hS₀ _ _
  constructor
  · -- frob (L Δ) ≤ 2 * frob Δ
    calc frob (Δ + sylvesterInv hS₀ (X * Δ + Δ * X))
        ≤ frob Δ + frob (sylvesterInv hS₀ (X * Δ + Δ * X)) := frob_add_le _ _
      _ ≤ frob Δ + frob (X * Δ + Δ * X) := add_le_add_left (frob_sylvesterInv_le hS₀ hS₀_eig) _
      _ ≤ frob Δ + (frob X * frob Δ + frob Δ * frob X) :=
          add_le_add_left ((frob_add_le _ _).trans (add_le_add (frob_mul_le _ _) (frob_mul_le _ _))) _
      _ ≤ 2 * frob Δ := by nlinarith only [hfX, frob_nonneg X, frob_nonneg Δ]
  · -- frob (chartU hXΔ - chartU hX - L Δ) = frob (sylvesterInv hS₀ (Δ^2 - E^2)) ≤ 5 * (frob Δ)^2
    have hrem : chartU (skew_add hX hΔ) - chartU hX - L Δ = sylvesterInv hS₀ (Δ * Δ - E * E) := by
      have h1 : chartU (skew_add hX hΔ) - chartU hX = E + Δ := by
        change (S₁ + (X + Δ)) - (S₀ + X) = (S₁ - S₀) + Δ; abel
      have hsub_eq : ∀ (a b c : Mat (Fin d)), (a + b) + c - (c + a) = b := fun a b c => by abel
      conv_lhs => rw [h1, hE_eq]
      dsimp only [L]
      exact hsub_eq _ _ _
    rw [hrem]
    calc frob (sylvesterInv hS₀ (Δ * Δ - E * E))
        ≤ frob (Δ * Δ - E * E) := frob_sylvesterInv_le hS₀ hS₀_eig
      _ ≤ frob (Δ * Δ) + frob (E * E) := frob_sub_le _ _
      _ ≤ frob Δ * frob Δ + frob E * frob E := add_le_add (frob_mul_le _ _) (frob_mul_le _ _)
      _ ≤ 5 * frob Δ ^ 2 := by nlinarith only [hE_le, frob_nonneg E, frob_nonneg Δ]

/-! ### Section 3: Explicit Polar-Decomposition Local Surjectivity onto `IsProjMeas r` -/

/-- For Hermitian `H` with `frob (H - 1) ≤ ε ≤ 1/2`, `H` has eigenvalues `≥ 1 - ε` and
`frob (matFunc hH (fun t => (√t)⁻¹) - 1) ≤ 2 * ε`, `frob (matFunc hH √· - 1) ≤ 2 * ε`. -/
lemma matFunc_close_one {d : ℕ} {H : Mat (Fin d)} (hH : H.IsHermitian) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hclose : frob (H - 1) ≤ ε) :
    (∀ i, 1 - ε ≤ hH.eigenvalues i) ∧
    frob (matFunc hH (fun t => (Real.sqrt t)⁻¹) - 1) ≤ 2 * ε ∧
    frob (matFunc hH Real.sqrt - 1) ≤ 2 * ε := by
  let U : Mat (Fin d) := hH.eigenvectorUnitary
  let lam : Fin d → ℝ := hH.eigenvalues
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property)
  have hspec : H = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hf_diag : ∀ g : ℝ → ℝ, frobSq (matFunc hH g - 1) = ∑ i, (g (lam i) - 1) ^ 2 := by
    intro g
    have hsub : matFunc hH g - 1 = U * diagonal (fun i => ((g (lam i) - 1 : ℝ) : ℂ)) * Uᴴ := by
      rw [← matFunc_one hH]; unfold matFunc
      rw [← sub_mul, ← mul_sub]
      congr 2; ext i j
      by_cases hij : i = j
      · subst hij; simp [lam]
      · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
    have hinv : frob (matFunc hH g - 1) = frob (diagonal (fun i => ((g (lam i) - 1 : ℝ) : ℂ))) := by
      rw [hsub, frob_unitary_mul_right (by rw [conjTranspose_conjTranspose]; exact hUl),
        frob_unitary_mul_left hUl]
    have hsq : frob (matFunc hH g - 1) ^ 2 = frob (diagonal (fun i => ((g (lam i) - 1 : ℝ) : ℂ))) ^ 2 := by
      rw [hinv]
    rw [frob_sq, frob_sq] at hsq
    rw [hsq]
    unfold frobSq
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single i]
    · simp only [diagonal_apply_eq]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro j _ hji; simp [diagonal_apply_ne _ (Ne.symm hji)]
    · simp
  have hlam_sum : ∑ i, (lam i - 1) ^ 2 ≤ ε ^ 2 := by
    have h1 := hf_diag id
    rw [matFunc_id] at h1
    dsimp only [id] at h1
    rw [← h1, ← frob_sq]
    exact pow_le_pow_left₀ (frob_nonneg _) hclose 2
  have hlam_ge : ∀ i, 1 - ε ≤ lam i := by
    intro i
    have h1 : (lam i - 1) ^ 2 ≤ ε ^ 2 :=
      (single_le_sum (f := fun j => (lam j - 1) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hlam_sum
    have h2 : |lam i - 1| ≤ ε := by
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hε0] at this
    linarith [(abs_le.mp h2).1]
  refine ⟨hlam_ge, ?_, ?_⟩
  · -- |(√t)⁻¹ - 1| ≤ 2 * |t - 1| for t ≥ 1/2
    have hsq : frobSq (matFunc hH (fun t => (Real.sqrt t)⁻¹) - 1) ≤ (2 * ε) ^ 2 := by
      rw [hf_diag]
      calc ∑ i, ((Real.sqrt (lam i))⁻¹ - 1) ^ 2
          ≤ ∑ i, 4 * (lam i - 1) ^ 2 := by
            refine sum_le_sum fun i _ => ?_
            have ht : (1 / 2 : ℝ) ≤ lam i := by linarith [hlam_ge i]
            have hst_pos : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (by linarith)
            have hst_ge : (1 / 2 : ℝ) ≤ Real.sqrt (lam i) := by
              have := Real.sqrt_le_sqrt (by linarith : (1 / 2 : ℝ) ^ 2 ≤ lam i)
              rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
            have hdiff : (Real.sqrt (lam i))⁻¹ - 1 = (1 - lam i) / (Real.sqrt (lam i) * (1 + Real.sqrt (lam i))) := by
              have h1 : 1 - lam i = (1 - Real.sqrt (lam i)) * (1 + Real.sqrt (lam i)) := by
                have := Real.sq_sqrt (by linarith : 0 ≤ lam i); nlinarith
              rw [h1]; field_simp [hst_pos.ne', (by linarith : 1 + Real.sqrt (lam i) ≠ 0)]
            have hden : (1 / 2 : ℝ) ≤ Real.sqrt (lam i) * (1 + Real.sqrt (lam i)) := by nlinarith
            have habs : |(Real.sqrt (lam i))⁻¹ - 1| ≤ 2 * |lam i - 1| := by
              rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (by linarith : 0 < Real.sqrt (lam i) * (1 + Real.sqrt (lam i)))]
              rw [div_le_iff₀ (by linarith : 0 < Real.sqrt (lam i) * (1 + Real.sqrt (lam i)))]
              nlinarith [abs_nonneg (lam i - 1)]
            have hsq' := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rw [sq_abs, mul_pow, sq_abs] at hsq'; linarith
        _ = 4 * ∑ i, (lam i - 1) ^ 2 := by rw [← mul_sum]
        _ ≤ 4 * ε ^ 2 := by linarith
        _ = (2 * ε) ^ 2 := by ring
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith)] at h
  · -- |√t - 1| ≤ |t - 1| ≤ 2 * |t - 1| for t ≥ 1/2
    have hsq : frobSq (matFunc hH Real.sqrt - 1) ≤ (2 * ε) ^ 2 := by
      rw [hf_diag]
      calc ∑ i, (Real.sqrt (lam i) - 1) ^ 2
          ≤ ∑ i, 4 * (lam i - 1) ^ 2 := by
            refine sum_le_sum fun i _ => ?_
            have ht : (1 / 2 : ℝ) ≤ lam i := by linarith [hlam_ge i]
            have hst_nn : 0 ≤ Real.sqrt (lam i) := Real.sqrt_nonneg _
            have hdiff : Real.sqrt (lam i) - 1 = (lam i - 1) / (Real.sqrt (lam i) + 1) := by
              have h1 : lam i - 1 = (Real.sqrt (lam i) - 1) * (Real.sqrt (lam i) + 1) := by
                have := Real.sq_sqrt (by linarith : 0 ≤ lam i); nlinarith
              rw [h1]; field_simp [(by linarith : Real.sqrt (lam i) + 1 ≠ 0)]
            have habs : |Real.sqrt (lam i) - 1| ≤ |lam i - 1| := by
              rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (lam i) + 1)]
              exact div_le_self (abs_nonneg _) (by linarith)
            have hsq' := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rw [sq_abs, sq_abs] at hsq'; nlinarith [sq_nonneg (lam i - 1)]
        _ = 4 * ∑ i, (lam i - 1) ^ 2 := by rw [← mul_sum]
        _ ≤ 4 * ε ^ 2 := by linarith
        _ = (2 * ε) ^ 2 := by ring
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by linarith)] at h

private lemma matFunc_invSqrt_sq {d : ℕ} {H : Mat (Fin d)} (hH : H.IsHermitian)
    (hpos : ∀ i, 0 < hH.eigenvalues i) :
    matFunc hH (fun t => (Real.sqrt t)⁻¹) * matFunc hH (fun t => (Real.sqrt t)⁻¹) * H = 1 := by
  have hid : H = matFunc hH id := (matFunc_id hH).symm
  conv_lhs => rhs; rw [hid]
  rw [matFunc_mul, matFunc_mul]
  have heq : matFunc hH (fun t => (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ * id t) =
      matFunc hH (fun _ => 1) := by
    unfold matFunc; congr 2; ext i j
    by_cases hij : i = j
    · subst hij
      simp only [diagonal_apply_eq, id_eq]
      have h1 : (Real.sqrt (hH.eigenvalues i))⁻¹ * (Real.sqrt (hH.eigenvalues i))⁻¹ *
          hH.eigenvalues i = 1 := by
        rw [← mul_inv, Real.mul_self_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne']
      rw [h1, Complex.ofReal_one]
    · simp [diagonal_apply_ne _ hij]
  rw [heq, matFunc_one]

private lemma matFunc_mul_invSqrt_eq_sqrt {d : ℕ} {H : Mat (Fin d)} (hH : H.IsHermitian)
    (hpos : ∀ i, 0 < hH.eigenvalues i) :
    H * matFunc hH (fun t => (Real.sqrt t)⁻¹) = matFunc hH Real.sqrt := by
  have hid : H = matFunc hH id := (matFunc_id hH).symm
  conv_lhs => lhs; rw [hid]
  rw [matFunc_mul]
  unfold matFunc; congr 2; ext i j
  by_cases hij : i = j
  · subst hij
    simp only [diagonal_apply_eq, id_eq]
    have h1 : hH.eigenvalues i * (Real.sqrt (hH.eigenvalues i))⁻¹ =
        Real.sqrt (hH.eigenvalues i) := by
      rw [mul_inv_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr (hpos i)).ne', Real.mul_self_sqrt (hpos i).le]
    rw [h1]
  · simp [diagonal_apply_ne _ hij]

/-- **Explicit local chart surjectivity**: every `P ∈ IsProjMeas r` within Frobenius distance
`η₀ = 1 / (500 * m + 1)` of `canonProj r hsum` equals `chartU (skewMat x) * canonProj j * (chartU (skewMat x))ᴴ`
for an explicit `x : CoordIdx → ℝ` with `frob (skewMat x) ≤ 1 / 8` (and hence `∀ c, |x c| ≤ 1 / 8`). -/
theorem local_chart_surjective {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d)
    {P : Fin m → Mat (Fin d)} (hP : IsProjMeas r P)
    (hclose : ∀ j, frob (P j - canonProj r hsum j) ≤ 1 / (500 * (m : ℝ) + 1)) :
    ∃ x : CoordIdx r hsum → ℝ,
      frob (skewMat r hsum x) ≤ 1 / 8 ∧
      (∀ c, |x c| ≤ 1 / 8) ∧
      ∀ j, chartU (skewMat_skew r hsum x) * canonProj r hsum j *
        (chartU (skewMat_skew r hsum x))ᴴ = P j := by
  let P0 := canonProj r hsum
  have hP0 := canonProj_isProjMeas r hsum
  let η : ℝ := 1 / (500 * (m : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  have hmη : (m : ℝ) * η ≤ 1 / 500 := by
    simp only [η]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 500)]
    linarith
  have hP0_op : ∀ j, OpBound (P0 j) 1 := fun j => ⟨zero_le_one, fun v => by
    rw [one_pow, one_mul]
    have : normSq ((P0 j).mulVec v) ≤ normSq v := by
      unfold normSq; refine sum_le_sum fun a _ => ?_
      simp only [P0, canonProj, mulVec_diagonal]
      split_ifs <;> simp
    exact this⟩
  -- Step 1: A = ∑ j, P j * P0 j intertwines P j and P0 j, and frob (A - 1) ≤ m * η ≤ 1/500
  let A : Mat (Fin d) := ∑ j, P j * P0 j
  have hA_close : frob (A - 1) ≤ 1 / 500 := by
    have hsub : A - 1 = ∑ j, (P j - P0 j) * P0 j := by
      simp only [A, sub_mul, sum_sub_distrib]
      congr 1; conv_lhs => rw [← hP0.2.2.2.1]
      exact sum_congr rfl fun j _ => (hP0.2.1 j).symm
    rw [hsub]
    calc frob (∑ j, (P j - P0 j) * P0 j)
        ≤ ∑ j, frob ((P j - P0 j) * P0 j) := frob_sum_le _ _
      _ ≤ ∑ j, 1 * frob (P j - P0 j) := sum_le_sum fun j _ =>
          frob_opBound_mul_right (by rw [(hP0.1 j).eq]; exact hP0_op j)
      _ ≤ ∑ _j : Fin m, η := sum_le_sum fun j _ => by rw [one_mul]; exact hclose j
      _ = (m : ℝ) * η := by simp
      _ ≤ 1 / 500 := hmη
  have hA_inter : ∀ j, P j * A = A * P0 j := by
    intro j
    simp only [A, mul_sum, sum_mul]
    rw [sum_eq_single j, sum_eq_single j]
    · rw [← Matrix.mul_assoc, hP.2.1 j, Matrix.mul_assoc, hP0.2.1 j]
    · intro i _ hij; rw [Matrix.mul_assoc, hP0.2.2.1 i j hij, mul_zero]
    · simp
    · intro i _ hij; rw [← Matrix.mul_assoc, hP.2.2.1 j i (Ne.symm hij), zero_mul]
    · simp
  -- Step 2: Polar unitary W = A * (Aᴴ * A)^(-1/2) satisfies W * P0 j * Wᴴ = P j and frob (W - 1) ≤ 1/60
  have hAhA_herm : (Aᴴ * A).IsHermitian := by
    change (Aᴴ * A)ᴴ = Aᴴ * A; rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hAhA_close : frob (Aᴴ * A - 1) ≤ 1 / 200 := by
    have hid : Aᴴ * A - 1 = (A - 1)ᴴ + (A - 1) + (A - 1)ᴴ * (A - 1) := by
      rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, one_mul, mul_one]; abel
    rw [hid]
    calc frob ((A - 1)ᴴ + (A - 1) + (A - 1)ᴴ * (A - 1))
        ≤ frob (A - 1)ᴴ + frob (A - 1) + frob ((A - 1)ᴴ * (A - 1)) :=
          (frob_add_le _ _).trans (add_le_add_right (frob_add_le _ _) _)
      _ ≤ frob (A - 1) + frob (A - 1) + frob (A - 1) * frob (A - 1) := by
          rw [frob_conjTranspose]
          have hmul := frob_mul_le (A - 1)ᴴ (A - 1)
          rw [frob_conjTranspose] at hmul; linarith
      _ ≤ 1 / 200 := by nlinarith only [hA_close, frob_nonneg (A - 1)]
  obtain ⟨hAhA_eig, hinv_close, _⟩ := matFunc_close_one hAhA_herm (by norm_num) (by norm_num) hAhA_close
  let R := matFunc hAhA_herm (fun t => (Real.sqrt t)⁻¹)
  have hR_close : frob (R - 1) ≤ 1 / 100 := by linarith only [hinv_close]
  have hR_herm : Rᴴ = R := (matFunc_isHermitian hAhA_herm _).eq
  have hR_sq : R * R * (Aᴴ * A) = 1 :=
    matFunc_invSqrt_sq hAhA_herm fun i => by linarith [hAhA_eig i]
  let W : Mat (Fin d) := A * R
  have hW_ul : Wᴴ * W = 1 := by
    simp only [W, conjTranspose_mul, hR_herm]
    have hcomm : R * (Aᴴ * A) = (Aᴴ * A) * R :=
      (matFunc_commute hAhA_herm _ rfl).symm
    calc R * Aᴴ * (A * R) = R * ((Aᴴ * A) * R) := by simp only [Matrix.mul_assoc]
      _ = R * (R * (Aᴴ * A)) := by rw [hcomm]
      _ = 1 := by rw [← Matrix.mul_assoc, hR_sq]
  have hW_ur : W * Wᴴ = 1 := Matrix.mul_eq_one_comm.mp hW_ul
  have hW_close : frob (W - 1) ≤ 1 / 60 := by
    have hid : W - 1 = (A - 1) + (R - 1) + (A - 1) * (R - 1) := by
      simp only [W, sub_mul, mul_sub, one_mul, mul_one]; abel
    rw [hid]
    calc frob ((A - 1) + (R - 1) + (A - 1) * (R - 1))
        ≤ frob (A - 1) + frob (R - 1) + frob ((A - 1) * (R - 1)) :=
          (frob_add_le _ _).trans (add_le_add_right (frob_add_le _ _) _)
      _ ≤ frob (A - 1) + frob (R - 1) + frob (A - 1) * frob (R - 1) :=
          add_le_add_left (frob_mul_le _ _) _
      _ ≤ 1 / 60 := by nlinarith only [hA_close, hR_close, frob_nonneg (A - 1), frob_nonneg (R - 1)]
  have hR_comm_P0 : ∀ j, P0 j * R = R * P0 j := fun j =>
    matFunc_commute hAhA_herm _ (by
      have hAh : P0 j * Aᴴ = Aᴴ * P j := by
        have h := congrArg conjTranspose (hA_inter j)
        rw [conjTranspose_mul, conjTranspose_mul, (hP.1 j).eq, (hP0.1 j).eq] at h
        exact h.symm
      calc P0 j * (Aᴴ * A) = (P0 j * Aᴴ) * A := by rw [Matrix.mul_assoc]
        _ = Aᴴ * (P j * A) := by rw [hAh, Matrix.mul_assoc]
        _ = (Aᴴ * A) * P0 j := by rw [hA_inter j, Matrix.mul_assoc])
  have hW_conj : ∀ j, W * P0 j * Wᴴ = P j := fun j => by
    have h1 : P j * W = W * P0 j := by
      calc P j * (A * R) = (P j * A) * R := (Matrix.mul_assoc _ _ _).symm
        _ = A * (P0 j * R) := by rw [hA_inter j, Matrix.mul_assoc]
        _ = (A * R) * P0 j := by rw [hR_comm_P0 j, Matrix.mul_assoc]
    rw [← h1, Matrix.mul_assoc, hW_ur, Matrix.mul_one]
  -- Step 3: Block-diagonal Hermitianization M = ∑ j, P0 j * W * P0 j, V0 = Mᴴ * (M Mᴴ)^(-1/2)
  let M : Mat (Fin d) := ∑ j, P0 j * W * P0 j
  have hM_comm : ∀ j, P0 j * M = M * P0 j := fun j => by
    simp only [M, mul_sum, sum_mul]
    rw [sum_eq_single j, sum_eq_single j]
    · calc P0 j * (P0 j * W * P0 j) = (P0 j * P0 j) * W * P0 j := by simp only [Matrix.mul_assoc]
        _ = P0 j * W * P0 j := by rw [hP0.2.1 j]
        _ = P0 j * W * (P0 j * P0 j) := by rw [hP0.2.1 j]
        _ = (P0 j * W * P0 j) * P0 j := by simp only [Matrix.mul_assoc]
    · intro i _ hij; rw [Matrix.mul_assoc, hP0.2.2.1 i j hij, mul_zero]
    · simp
    · intro i _ hij; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP0.2.2.1 j i (Ne.symm hij), zero_mul, zero_mul]
    · simp
  have hM_close : frob (M - 1) ≤ 1 / 60 := by
    have hsub : M - 1 = ∑ j, P0 j * (W - 1) * P0 j := by
      simp only [M, mul_sub, sub_mul, mul_one, sum_sub_distrib]
      congr 1; conv_lhs => rw [← hP0.2.2.2.1]
      exact sum_congr rfl fun j _ => (hP0.2.1 j).symm
    have hsq : frobSq (M - 1) ≤ frobSq (W - 1) := by
      rw [hsub]
      unfold frobSq
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      have hent : (∑ j, P0 j * (W - 1) * P0 j) a b =
          if blockOf r hsum a = blockOf r hsum b then (W - 1) a b else 0 := by
        rw [Matrix.sum_apply]
        rw [sum_eq_single (blockOf r hsum a)]
        · simp only [P0, canonProj, diagonal_mul, mul_diagonal]
          by_cases hab : blockOf r hsum a = blockOf r hsum b
          · simp [hab]
          · simp [hab, Ne.symm hab]
        · intro j _ hj; simp [P0, canonProj, diagonal_mul, mul_diagonal, Ne.symm hj]
        · simp
      rw [hent]; split_ifs <;> simp
    exact (Real.sqrt_le_sqrt hsq).trans hW_close
  have hMMh_herm : (M * Mᴴ).IsHermitian := by
    change (M * Mᴴ)ᴴ = M * Mᴴ; rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hMMh_close : frob (M * Mᴴ - 1) ≤ 1 / 25 := by
    have hid : M * Mᴴ - 1 = (M - 1) + (M - 1)ᴴ + (M - 1) * (M - 1)ᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, one_mul, mul_one]; abel
    rw [hid]
    calc frob ((M - 1) + (M - 1)ᴴ + (M - 1) * (M - 1)ᴴ)
        ≤ frob (M - 1) + frob (M - 1)ᴴ + frob ((M - 1) * (M - 1)ᴴ) :=
          (frob_add_le _ _).trans (add_le_add_right (frob_add_le _ _) _)
      _ ≤ frob (M - 1) + frob (M - 1) + frob (M - 1) * frob (M - 1) := by
          rw [frob_conjTranspose]
          have hm := frob_mul_le (M - 1) (M - 1)ᴴ; rw [frob_conjTranspose] at hm; linarith
      _ ≤ 1 / 25 := by nlinarith only [hM_close, frob_nonneg (M - 1)]
  obtain ⟨hMMh_eig, hRm_close, _⟩ := matFunc_close_one hMMh_herm (by norm_num) (by norm_num) hMMh_close
  let Rm := matFunc hMMh_herm (fun t => (Real.sqrt t)⁻¹)
  have hRm_le : frob (Rm - 1) ≤ 2 / 25 := by linarith only [hRm_close]
  let V0 : Mat (Fin d) := Mᴴ * Rm
  have hRm_herm : Rmᴴ = Rm := (matFunc_isHermitian hMMh_herm _).eq
  have hRm_sq : Rm * Rm * (M * Mᴴ) = 1 :=
    matFunc_invSqrt_sq hMMh_herm fun i => by linarith [hMMh_eig i]
  have hV0_ur : V0 * V0ᴴ = 1 := by
    have hcomm : (M * Mᴴ) * Rm = Rm * (M * Mᴴ) := matFunc_commute hMMh_herm _ rfl
    have hleft : V0ᴴ * V0 = 1 := by
      simp only [V0, conjTranspose_mul, conjTranspose_conjTranspose, hRm_herm]
      calc Rm * M * (Mᴴ * Rm) = Rm * ((M * Mᴴ) * Rm) := by simp only [Matrix.mul_assoc]
        _ = Rm * Rm * (M * Mᴴ) := by rw [hcomm, Matrix.mul_assoc]
        _ = 1 := hRm_sq
    exact Matrix.mul_eq_one_comm.mp hleft
  have hV0_ul : V0ᴴ * V0 = 1 := Matrix.mul_eq_one_comm.mp hV0_ur
  have hV0_comm : ∀ j, P0 j * V0 = V0 * P0 j := fun j => by
    have hMh : P0 j * Mᴴ = Mᴴ * P0 j := by
      have h := congrArg conjTranspose (hM_comm j)
      rw [conjTranspose_mul, conjTranspose_mul, (hP0.1 j).eq] at h; exact h.symm
    have hRm : P0 j * Rm = Rm * P0 j :=
      matFunc_commute hMMh_herm _ (by rw [← Matrix.mul_assoc, hM_comm j, Matrix.mul_assoc, hMh, ← Matrix.mul_assoc])
    calc P0 j * (Mᴴ * Rm) = (P0 j * Mᴴ) * Rm := (Matrix.mul_assoc _ _ _).symm
      _ = Mᴴ * (P0 j * Rm) := by rw [hMh, Matrix.mul_assoc]
      _ = (Mᴴ * Rm) * P0 j := by rw [hRm, Matrix.mul_assoc]
  have hMV0_herm : (M * V0).IsHermitian := by
    have heq : M * V0 = matFunc hMMh_herm Real.sqrt := by
      simp only [V0, ← Matrix.mul_assoc]
      exact matFunc_mul_invSqrt_eq_sqrt hMMh_herm fun i => by linarith [hMMh_eig i]
    rw [heq]; exact matFunc_isHermitian hMMh_herm Real.sqrt
  have hV0_close : frob (V0 - 1) ≤ 1 / 10 := by
    have hid : V0 - 1 = (M - 1)ᴴ + (Rm - 1) + (M - 1)ᴴ * (Rm - 1) := by
      simp only [V0, conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, one_mul, mul_one]; abel
    rw [hid]
    calc frob ((M - 1)ᴴ + (Rm - 1) + (M - 1)ᴴ * (Rm - 1))
        ≤ frob (M - 1)ᴴ + frob (Rm - 1) + frob ((M - 1)ᴴ * (Rm - 1)) :=
          (frob_add_le _ _).trans (add_le_add_right (frob_add_le _ _) _)
      _ ≤ frob (M - 1) + frob (Rm - 1) + frob (M - 1) * frob (Rm - 1) := by
          rw [frob_conjTranspose]
          have hm := frob_mul_le (M - 1)ᴴ (Rm - 1); rw [frob_conjTranspose] at hm; linarith
      _ ≤ 1 / 10 := by nlinarith only [hM_close, hRm_le, frob_nonneg (M - 1), frob_nonneg (Rm - 1)]
  -- Step 4: Gauge-fixed unitary Wt = W * V0 has Hermitian diagonal blocks and frob (Wt - 1) ≤ 1/8
  let Wt : Mat (Fin d) := W * V0
  have hWt_ul : Wtᴴ * Wt = 1 := by
    simp only [Wt, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW_ul, Matrix.one_mul, hV0_ul]
  have hWt_ur : Wt * Wtᴴ = 1 := Matrix.mul_eq_one_comm.mp hWt_ul
  have hWt_conj : ∀ j, Wt * P0 j * Wtᴴ = P j := fun j => by
    simp only [Wt, conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V0 (P0 j), ← hV0_comm j, Matrix.mul_assoc (P0 j) V0,
      ← Matrix.mul_assoc V0 V0ᴴ, hV0_ur, Matrix.one_mul, ← Matrix.mul_assoc, hW_conj j]
  have hWt_close : frob (Wt - 1) ≤ 1 / 8 := by
    have hid : Wt - 1 = (W - 1) * V0 + (V0 - 1) := by simp only [Wt, sub_mul, one_mul]; abel
    rw [hid]
    calc frob ((W - 1) * V0 + (V0 - 1))
        ≤ frob ((W - 1) * V0) + frob (V0 - 1) := frob_add_le _ _
      _ = frob (W - 1) + frob (V0 - 1) := by rw [frob_unitary_mul_right hV0_ur]
      _ ≤ 1 / 8 := by linarith
  -- Decompose Wt = S + X with S Hermitian, X skew-Hermitian
  let S : Mat (Fin d) := ((1 / 2 : ℝ) : ℂ) • (Wt + Wtᴴ)
  let X : Mat (Fin d) := ((1 / 2 : ℝ) : ℂ) • (Wt - Wtᴴ)
  have hWt_split : Wt = S + X := by
    ext i j; simp only [S, X, add_apply, sub_apply, smul_apply, smul_eq_mul]
    push_cast; ring
  have hS_herm : S.IsHermitian := by
    change (((1 / 2 : ℝ) : ℂ) • (Wt + Wtᴴ))ᴴ = ((1 / 2 : ℝ) : ℂ) • (Wt + Wtᴴ)
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm,
      Complex.star_def, Complex.conj_ofReal]
  have hX_skew : Xᴴ = -X := by
    change (((1 / 2 : ℝ) : ℂ) • (Wt - Wtᴴ))ᴴ = -(((1 / 2 : ℝ) : ℂ) • (Wt - Wtᴴ))
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, ← neg_sub, smul_neg,
      Complex.star_def, Complex.conj_ofReal]
  have hX_frob : frob X ≤ 1 / 8 := by
    have hid : X = ((1 / 2 : ℝ) : ℂ) • ((Wt - 1) - (Wt - 1)ᴴ) := by
      simp only [X, conjTranspose_sub, conjTranspose_one]; congr 1; abel
    rw [hid, frob_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : frob ((Wt - 1) - (Wt - 1)ᴴ) ≤ frob (Wt - 1) + frob (Wt - 1)ᴴ := frob_sub_le _ _
    rw [frob_conjTranspose] at h1; linarith
  have hS_close : frob (S - 1) ≤ 1 / 8 := by
    have hid : S - 1 = ((1 / 2 : ℝ) : ℂ) • ((Wt - 1) + (Wt - 1)ᴴ) := by
      ext i j; simp only [S, sub_apply, add_apply, smul_apply, smul_eq_mul, conjTranspose_apply,
        one_apply]
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    rw [hid, frob_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : frob ((Wt - 1) + (Wt - 1)ᴴ) ≤ frob (Wt - 1) + frob (Wt - 1)ᴴ := frob_add_le _ _
    rw [frob_conjTranspose] at h1; linarith
  have hS_pos : ∀ i, 0 < hS_herm.eigenvalues i := fun i => by
    have h1 := (matFunc_close_one hS_herm (by norm_num) (by norm_num) hS_close).1 i
    linarith
  have hS_sq : S * S = 1 + X * X := by
    have h1 : S * S - X * X = 1 := by
      simp only [S, X, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [← smul_sub]
      have hmid : (Wt + Wtᴴ) * (Wt + Wtᴴ) - (Wt - Wtᴴ) * (Wt - Wtᴴ) = (4 : ℂ) • (1 : Mat (Fin d)) := by
        rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, hWt_ur, hWt_ul]
        ext i j; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
      rw [hmid, smul_smul]
      have hcoeff : ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) * 4 = 1 := by push_cast; ring
      rw [hcoeff, one_smul]
    exact eq_add_of_sub_eq h1
  have hS_eq : S = chartSqrt hX_skew := by
    apply matSqrt_unique (one_add_skew_sq_herm hX_skew) hS_herm
    · intro i; linarith [one_add_skew_sq_eig hX_skew (hX_frob.trans (by norm_num)) i]
    · exact hS_pos
    · exact hS_sq
  have hWt_eq : Wt = chartU hX_skew := by rw [hWt_split, hS_eq]; rfl
  -- Step 5: Show X has zero diagonal blocks (since M * V0 is Hermitian) ⇒ X = skewMat r hsum x
  have hX_diag0 : ∀ a b : Fin d, blockOf r hsum a = blockOf r hsum b → X a b = 0 := by
    intro a b hab
    have hMV0_ent : ∀ u v : Fin d, blockOf r hsum u = blockOf r hsum v → (M * V0) u v = Wt u v := by
      intro u v huv
      have hMV0_sum : M * V0 = ∑ j, P0 j * Wt * P0 j := by
        simp only [M, sum_mul, Wt]
        refine sum_congr rfl fun j _ => ?_
        calc P0 j * W * P0 j * V0 = P0 j * W * (P0 j * V0) := by simp only [Matrix.mul_assoc]
          _ = P0 j * W * (V0 * P0 j) := by rw [hV0_comm j]
          _ = P0 j * (W * V0) * P0 j := by simp only [Matrix.mul_assoc]
      rw [hMV0_sum, Matrix.sum_apply, sum_eq_single (blockOf r hsum u)]
      · simp [P0, canonProj, diagonal_mul, mul_diagonal, huv]
      · intro j _ hj; simp [P0, canonProj, diagonal_mul, mul_diagonal, Ne.symm hj]
      · simp
    have hWt_sym : Wtᴴ a b = Wt a b := by
      have h1 := hMV0_ent a b hab
      have h2 := hMV0_ent b a hab.symm
      have h3 := congrFun (congrFun hMV0_herm.eq a) b
      simp only [conjTranspose_apply] at h3 ⊢
      rw [← h2, h3, h1]
    simp only [X, smul_apply, sub_apply, smul_eq_mul, hWt_sym, sub_self, mul_zero]
  let x : CoordIdx r hsum → ℝ := fun c =>
    if c.2 = 0 then (X c.1.val.1 c.1.val.2).re else (X c.1.val.1 c.1.val.2).im
  have hx_eq : skewMat r hsum x = X := by
    ext a b
    rcases lt_trichotomy (blockOf r hsum a) (blockOf r hsum b) with hlt | heq | hgt
    · let p : OffPair r hsum := ⟨(a, b), hlt⟩
      have h1 := skewMat_entry_off r hsum x p
      change skewMat r hsum x a b = X a b
      rw [h1]
      simp only [x, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      rw [mul_comm Complex.I]; exact Complex.re_add_im (X a b)
    · rw [skewMat_entry_diag_block r hsum x a b heq, hX_diag0 a b heq]
    · let p : OffPair r hsum := ⟨(b, a), hgt⟩
      have hsk1 := congrFun (congrFun (skewMat_skew r hsum x) a) b
      have hsk2 := congrFun (congrFun hX_skew a) b
      simp only [conjTranspose_apply, neg_apply] at hsk1 hsk2
      have hba : skewMat r hsum x b a = X b a := by
        have h1 := skewMat_entry_off r hsum x p
        change skewMat r hsum x b a = X b a
        rw [h1]
        simp only [x, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        rw [mul_comm Complex.I]; exact Complex.re_add_im (X b a)
      rw [hba] at hsk1
      linear_combination hsk1 - hsk2
  refine ⟨x, by rw [hx_eq]; exact hX_frob, fun c => ?_, fun j => ?_⟩
  · have hent : ‖X c.1.val.1 c.1.val.2‖ ≤ 1 / 8 := (frob_entry_le X _ _).trans hX_frob
    simp only [x]
    split_ifs
    · exact (Complex.abs_re_le_norm _).trans hent
    · exact (Complex.abs_im_le_norm _).trans hent
  · have hchart_congr : ∀ {A B : Mat (Fin d)} (hA : Aᴴ = -A) (hB : Bᴴ = -B), A = B → chartU hA = chartU hB := by
      rintro A _ hA hB rfl; rfl
    have hchart : chartU (skewMat_skew r hsum x) = chartU hX_skew := hchart_congr _ _ hx_eq
    rw [hchart, ← hWt_eq]
    exact hWt_conj j

/-! ### Section 4: Compactness Covering & Coordinatewise Randomized Rounding (`universal_upper_bound`) -/

/-- Every rank-`r` projective measurement is unitarily conjugate to `canonProj r hsum`. -/
lemma projMeas_unitary_conj {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d)
    {P : Fin m → Mat (Fin d)} (hP : IsProjMeas r P) :
    ∃ U : Mat (Fin d), Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ j, U * canonProj r hsum j * Uᴴ = P j := by
  -- For each j, eigenvalues of P j are in {0, 1} and exactly r j of them equal 1
  have heig01 : ∀ (j : Fin m) (i : Fin d), (hP.1 j).eigenvalues i = 0 ∨ (hP.1 j).eigenvalues i = 1 := by
    intro j i
    let V : Mat (Fin d) := (hP.1 j).eigenvectorUnitary
    let lam : Fin d → ℝ := (hP.1 j).eigenvalues
    have hVl : Vᴴ * V = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp (hP.1 j).eigenvectorUnitary.property)
    let D0 : Mat (Fin d) := diagonal (fun a => (lam a : ℂ))
    have hspec : P j = V * D0 * Vᴴ := by
      simpa [V, D0, lam, Matrix.star_eq_conjTranspose] using (hP.1 j).spectral_theorem
    have hsq : diagonal (fun a => ((lam a ^ 2 : ℝ) : ℂ)) = D0 := by
      have h1 : Vᴴ * (P j * P j) * V = Vᴴ * P j * V := by rw [hP.2.1 j]
      have hL : Vᴴ * (P j * P j) * V = diagonal (fun a => ((lam a ^ 2 : ℝ) : ℂ)) := by
        rw [hspec]
        calc Vᴴ * (V * D0 * Vᴴ * (V * D0 * Vᴴ)) * V
            = (Vᴴ * V) * D0 * (Vᴴ * V) * D0 * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = D0 * D0 := by rw [hVl, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
          _ = _ := by simp only [D0, diagonal_mul_diagonal]; congr 1; ext a; push_cast; ring
      have hR : Vᴴ * P j * V = D0 := by
        rw [hspec]
        calc Vᴴ * (V * D0 * Vᴴ) * V
            = (Vᴴ * V) * D0 * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = D0 := by rw [hVl, Matrix.one_mul, Matrix.mul_one]
      rw [← hL, ← hR, h1]
    have hi := congrFun (congrFun hsq i) i
    simp only [D0, diagonal_apply_eq] at hi
    have hreal : lam i ^ 2 = lam i := Complex.ofReal_injective hi
    have hfac : lam i * (lam i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hS_card : ∀ j : Fin m, (univ.filter fun i : Fin d => (hP.1 j).eigenvalues i = 1).card = r j := by
    intro j
    have htr : ((r j : ℝ) : ℂ) = ∑ i : Fin d, ((hP.1 j).eigenvalues i : ℂ) := by
      have h1 := (hP.1 j).trace_eq_sum_eigenvalues
      rw [hP.2.2.2.2 j] at h1
      simpa using h1
    have htrR : (r j : ℝ) = ∑ i : Fin d, (hP.1 j).eigenvalues i := by
      apply Complex.ofReal_injective; push_cast; exact htr
    have hsum1 : ∑ i : Fin d, (hP.1 j).eigenvalues i =
        ((univ.filter fun i : Fin d => (hP.1 j).eigenvalues i = 1).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rcases heig01 j i with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hsum1] at htrR
    exact_mod_cast htrR.symm
  have hB_card : ∀ j : Fin m, (univ.filter fun a : Fin d => blockOf r hsum a = j).card = r j := by
    intro j
    have htr := (canonProj_isProjMeas r hsum).2.2.2.2 j
    simp only [canonProj, trace, diag_apply, diagonal_apply_eq] at htr
    have hsum1 : (∑ a : Fin d, if blockOf r hsum a = j then (1 : ℂ) else 0) =
        (((univ.filter fun a : Fin d => blockOf r hsum a = j).card : ℕ) : ℂ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_filter]; simp
    rw [hsum1] at htr
    exact Nat.cast_injective htr
  -- Choose bijections φ j : B_j ≃ S_j for each j
  have hbij : ∀ j : Fin m, Nonempty
      ({a : Fin d // blockOf r hsum a = j} ≃ {i : Fin d // (hP.1 j).eigenvalues i = 1}) := fun j => by
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype, Fintype.card_subtype, hB_card j, hS_card j]
  let φ : ∀ j : Fin m, {a : Fin d // blockOf r hsum a = j} ≃ {i : Fin d // (hP.1 j).eigenvalues i = 1} :=
    fun j => Classical.choice (hbij j)
  -- Define U with column a equal to eigenvector φ (blockOf a) a of P (blockOf a)
  let colIdx (a : Fin d) : Fin d := (φ (blockOf r hsum a) ⟨a, rfl⟩).val
  let U : Mat (Fin d) := Matrix.of fun row a =>
    ((hP.1 (blockOf r hsum a)).eigenvectorUnitary : Mat (Fin d)) row (colIdx a)
  have hcol_eig : ∀ a : Fin d, (P (blockOf r hsum a)).mulVec (fun row => U row a) = (fun row => U row a) := by
    intro a
    let j := blockOf r hsum a
    let V : Mat (Fin d) := (hP.1 j).eigenvectorUnitary
    have hVl : Vᴴ * V = 1 := by
      simpa [V, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp (hP.1 j).eigenvectorUnitary.property)
    have hspec : P j = V * diagonal (fun i => ((hP.1 j).eigenvalues i : ℂ)) * Vᴴ := by
      simpa [V, Matrix.star_eq_conjTranspose] using (hP.1 j).spectral_theorem
    have hu_eq : (fun row => U row a) = V.mulVec (Pi.single (colIdx a) 1) := by
      ext row; simp [U, V, j, mulVec, dotProduct, Pi.single_apply]
    have hval1 : (hP.1 j).eigenvalues (colIdx a) = 1 := (φ j ⟨a, rfl⟩).property
    have hdiag : (diagonal (fun i => ((hP.1 j).eigenvalues i : ℂ))).mulVec (Pi.single (colIdx a) 1) =
        Pi.single (colIdx a) 1 := by
      ext i; rw [mulVec_diagonal]; by_cases hi : i = colIdx a
      · subst hi; simp [hval1]
      · simp [Pi.single_eq_of_ne hi]
    rw [hu_eq, hspec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec (Pi.single (colIdx a) 1) Vᴴ V,
      hVl, one_mulVec, hdiag]
  have hU_ul : Uᴴ * U = 1 := by
    ext a b
    simp only [mul_apply, conjTranspose_apply, one_apply]
    by_cases hab : blockOf r hsum a = blockOf r hsum b
    · -- Same block: columns of the same unitary V
      let j := blockOf r hsum b
      let V : Mat (Fin d) := (hP.1 j).eigenvectorUnitary
      have hVl : Vᴴ * V = 1 := by
        simpa [V, Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff'.mp (hP.1 j).eigenvectorUnitary.property)
      have hcol_a : ∀ row, U row a = V row (φ j ⟨a, hab⟩).val := fun row => by
        have hsub : ∀ {j₁ j₂ : Fin m} (h : j₁ = j₂) (ha : blockOf r hsum a = j₁),
            ((hP.1 j₁).eigenvectorUnitary : Mat (Fin d)) row (φ j₁ ⟨a, ha⟩).val =
            ((hP.1 j₂).eigenvectorUnitary : Mat (Fin d)) row (φ j₂ ⟨a, h ▸ ha⟩).val := by
          rintro j₁ _ rfl ha; rfl
        exact hsub hab rfl
      have hcol_b : ∀ row, U row b = V row (φ j ⟨b, rfl⟩).val := fun row => rfl
      have hinner : ∑ row, star (U row a) * U row b = (Vᴴ * V) (φ j ⟨a, hab⟩).val (φ j ⟨b, rfl⟩).val := by
        simp only [mul_apply, conjTranspose_apply]
        exact sum_congr rfl fun row _ => by rw [hcol_a row, hcol_b row]
      rw [hinner, hVl, one_apply]
      by_cases h : a = b
      · subst h; simp
      · have hne : (φ j ⟨a, hab⟩).val ≠ (φ j ⟨b, rfl⟩).val := by
          intro heq
          have hsub : (⟨a, hab⟩ : {x : Fin d // blockOf r hsum x = j}) = ⟨b, rfl⟩ :=
            (φ j).injective (Subtype.ext heq)
          exact h (congrArg Subtype.val hsub)
        simp [h, hne]
    · -- Distinct blocks: eigenvectors of orthogonal projections P (blockOf a) and P (blockOf b)
      have hne : a ≠ b := fun h => hab (congrArg _ h)
      rw [if_neg hne]
      let ua : Fin d → ℂ := fun row => U row a
      let ub : Fin d → ℂ := fun row => U row b
      have h0 : star ua ⬝ᵥ ub = 0 := by
        calc star ua ⬝ᵥ ub
            = star ((P (blockOf r hsum a)).mulVec ua) ⬝ᵥ ((P (blockOf r hsum b)).mulVec ub) := by
              rw [hcol_eig a, hcol_eig b]
          _ = star ua ⬝ᵥ (((P (blockOf r hsum a))ᴴ * P (blockOf r hsum b)).mulVec ub) := by
              rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec]
          _ = 0 := by rw [(hP.1 _).eq, hP.2.2.1 _ _ hab, zero_mulVec, dotProduct_zero]
      exact h0
  have hU_ur : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp hU_ul
  refine ⟨U, hU_ul, hU_ur, fun j => ?_⟩
  -- Prove U * canonProj j = P j * U column-by-column, then multiply right by Uᴴ
  have hinter : U * canonProj r hsum j = P j * U := by
    ext row a
    have hcol : (P j * U) row a = ((P j).mulVec (fun r' => U r' a)) row := rfl
    rw [hcol]
    simp only [canonProj, mul_diagonal]
    by_cases ha : blockOf r hsum a = j
    · rw [if_pos ha, mul_one]
      have h1 := congrFun (hcol_eig a) row
      rw [ha] at h1; exact h1.symm
    · rw [if_neg ha, mul_zero]
      have h0 : (P j).mulVec (fun r' => U r' a) = 0 := by
        rw [← hcol_eig a, mulVec_mulVec, hP.2.2.1 j (blockOf r hsum a) (Ne.symm ha), zero_mulVec]
      rw [h0]; rfl
  rw [hinter, Matrix.mul_assoc, hU_ur, Matrix.mul_one]

/-- Continuity of `frob` on `Mat (Fin d)`. -/
lemma continuous_frob {d : ℕ} : Continuous (frob : Mat (Fin d) → ℝ) := by
  unfold frob frobSq
  refine Continuous.sqrt (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_)
  exact ((continuous_apply j).comp (continuous_apply i)).norm.pow 2

/-- Compactness of `{P : Fin m → Mat (Fin d) | IsProjMeas r P}` in the product topology. -/
lemma isCompact_isProjMeas {d m : ℕ} (r : Fin m → ℕ) :
    IsCompact {P : Fin m → Mat (Fin d) | IsProjMeas r P} := by
  let K : Set (Fin m → Mat (Fin d)) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ =>
      Metric.closedBall (0 : ℂ) (Real.sqrt (d : ℝ) + 1)
  have hK : IsCompact K :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall (0 : ℂ) _
  have hsub : {P : Fin m → Mat (Fin d) | IsProjMeas r P} ⊆ K := by
    intro P hP j _ a _ b _
    rw [Metric.mem_closedBall, dist_zero_right]
    have htr_le : (r j : ℝ) ≤ (d : ℝ) := by
      have hsum_tr : (∑ i : Fin m, (r i : ℂ)) = (d : ℂ) := by
        have h1 : (∑ i : Fin m, (P i).trace) = (1 : Mat (Fin d)).trace := by
          rw [← Matrix.trace_sum, hP.2.2.2.1]
        simp only [hP.2.2.2.2, trace_one, Fintype.card_fin] at h1
        exact h1
      have hsumR : ∑ i : Fin m, r i = d := by
        have h2 : ((∑ i : Fin m, r i : ℕ) : ℂ) = (d : ℂ) := by push_cast; exact hsum_tr
        exact Nat.cast_injective h2
      exact_mod_cast (single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hsumR.le
    have hf_le : frob (P j) ≤ Real.sqrt (d : ℝ) := by
      have hfsq : frobSq (P j) = (r j : ℝ) := by
        apply Complex.ofReal_injective
        rw [frobSq_eq_trace, (hP.1 j).eq, hP.2.1 j, hP.2.2.2.2 j]
        simp
      rw [frob, hfsq]
      exact Real.sqrt_le_sqrt htr_le
    exact (frob_entry_le (P j) a b).trans (hf_le.trans (by linarith))
  have hclosed : IsClosed {P : Fin m → Mat (Fin d) | IsProjMeas r P} := by
    have hent : ∀ (j : Fin m) (a b : Fin d),
        Continuous (fun P : Fin m → Mat (Fin d) => P j a b) := fun j a b =>
      (continuous_apply b).comp ((continuous_apply a).comp (continuous_apply j))
    have hmul : ∀ (i j : Fin m) (a b : Fin d),
        Continuous (fun P : Fin m → Mat (Fin d) => (P i * P j) a b) := fun i j a b => by
      simp only [mul_apply]
      exact continuous_finset_sum _ fun k _ => (hent i a k).mul (hent j k b)
    have h1 : IsClosed {P : Fin m → Mat (Fin d) | ∀ j, (P j).IsHermitian} := by
      have heq : {P : Fin m → Mat (Fin d) | ∀ j, (P j).IsHermitian} =
          ⋂ j : Fin m, ⋂ a : Fin d, ⋂ b : Fin d, {P | star (P j b a) = P j a b} := by
        ext P; simp only [Set.mem_setOf_eq, Set.mem_iInter, Matrix.IsHermitian]
        constructor
        · intro h j a b; exact congrFun (congrFun (h j) a) b
        · intro h j; ext a b; exact h j a b
      rw [heq]
      exact isClosed_iInter fun j => isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (continuous_star.comp (hent j b a)) (hent j a b)
    have h2 : IsClosed {P : Fin m → Mat (Fin d) | ∀ j, P j * P j = P j} := by
      have heq : {P : Fin m → Mat (Fin d) | ∀ j, P j * P j = P j} =
          ⋂ j : Fin m, ⋂ a : Fin d, ⋂ b : Fin d, {P | (P j * P j) a b = P j a b} := by
        ext P; simp only [Set.mem_setOf_eq, Set.mem_iInter]
        exact ⟨fun h j a b => congrFun (congrFun (h j) a) b, fun h j => by ext a b; exact h j a b⟩
      rw [heq]
      exact isClosed_iInter fun j => isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (hmul j j a b) (hent j a b)
    have h3 : IsClosed {P : Fin m → Mat (Fin d) | ∀ i j, i ≠ j → P i * P j = 0} := by
      have heq : {P : Fin m → Mat (Fin d) | ∀ i j, i ≠ j → P i * P j = 0} =
          ⋂ i : Fin m, ⋂ j : Fin m, ⋂ (_ : i ≠ j), ⋂ a : Fin d, ⋂ b : Fin d,
            {P | (P i * P j) a b = 0} := by
        ext P; simp only [Set.mem_setOf_eq, Set.mem_iInter]
        exact ⟨fun h i j hij a b => congrFun (congrFun (h i j hij) a) b,
          fun h i j hij => by ext a b; exact h i j hij a b⟩
      rw [heq]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (hmul i j a b) continuous_const
    have h4 : IsClosed {P : Fin m → Mat (Fin d) | ∑ j, P j = 1} := by
      have heq : {P : Fin m → Mat (Fin d) | ∑ j, P j = 1} =
          ⋂ a : Fin d, ⋂ b : Fin d, {P | (∑ j, P j a b) = (1 : Mat (Fin d)) a b} := by
        ext P; simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro h a b; have := congrFun (congrFun h a) b; simpa [Matrix.sum_apply] using this
        · intro h; ext a b; simpa [Matrix.sum_apply] using h a b
      rw [heq]
      exact isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (continuous_finset_sum _ fun j _ => hent j a b) continuous_const
    have h5 : IsClosed {P : Fin m → Mat (Fin d) | ∀ j, (P j).trace = (r j : ℂ)} := by
      have heq : {P : Fin m → Mat (Fin d) | ∀ j, (P j).trace = (r j : ℂ)} =
          ⋂ j : Fin m, {P | (∑ a : Fin d, P j a a) = (r j : ℂ)} := by
        ext P; simp [trace]
      rw [heq]
      exact isClosed_iInter fun j =>
        isClosed_eq (continuous_finset_sum _ fun a _ => hent j a a) continuous_const
    have hall : {P : Fin m → Mat (Fin d) | IsProjMeas r P} =
        {P | ∀ j, (P j).IsHermitian} ∩
        ({P | ∀ j, P j * P j = P j} ∩
        ({P | ∀ i j, i ≠ j → P i * P j = 0} ∩
        ({P | ∑ j, P j = 1} ∩ {P | ∀ j, (P j).trace = (r j : ℂ)}))) := by
      ext P; rfl
    rw [hall]
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  exact hK.of_isClosed_subset hclosed hsub

/-- Finite atlas cover of `IsProjMeas r`: finitely many unitaries `U_0, ..., U_{M-1}` whose
charts `{U_c * chartU (skewMat x) * canonProj j * (chartU (skewMat x))ᴴ * U_cᴴ | frob (skewMat x) ≤ 1/8}`
cover all of `IsProjMeas r`. -/
lemma projMeas_finite_atlas {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d) :
    ∃ (M : ℕ) (U : Fin M → Mat (Fin d)),
      (∀ c, (U c)ᴴ * U c = 1 ∧ U c * (U c)ᴴ = 1) ∧
      ∀ P : Fin m → Mat (Fin d), IsProjMeas r P →
        ∃ (c : Fin M) (x : CoordIdx r hsum → ℝ),
          frob (skewMat r hsum x) ≤ 1 / 8 ∧
          (∀ idx, |x idx| ≤ 1 / 8) ∧
          ∀ j, U c * chartU (skewMat_skew r hsum x) * canonProj r hsum j *
            (chartU (skewMat_skew r hsum x))ᴴ * (U c)ᴴ = P j := by
  let η : ℝ := 1 / (500 * (m : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  let ball (Q : Fin m → Mat (Fin d)) : Set (Fin m → Mat (Fin d)) :=
    {P | ∀ j, frob (P j - Q j) < η}
  have hball_open : ∀ Q, IsOpen (ball Q) := fun Q => by
    have heq : ball Q = ⋂ j : Fin m, {P | frob (P j - Q j) < η} := by ext P; simp [ball]
    rw [heq]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_frob.comp ((continuous_apply j).sub continuous_const)) continuous_const
  have hcov : {P : Fin m → Mat (Fin d) | IsProjMeas r P} ⊆
      ⋃ Q ∈ {P : Fin m → Mat (Fin d) | IsProjMeas r P}, ball Q := by
    intro P hP
    exact Set.mem_biUnion hP fun j => by simp [frob_zero, hη_pos]
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_isProjMeas r).elim_finite_subcover_image
    (fun Q _ => hball_open Q) hcov
  let tf : Finset (Fin m → Mat (Fin d)) := ht_fin.toFinset
  let e : Fin tf.card ≃ tf := (Fintype.equivFinOfCardEq (Fintype.card_coe tf)).symm
  have hU_ex : ∀ c : Fin tf.card, ∃ Uc : Mat (Fin d), Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1 ∧
      ∀ j, Uc * canonProj r hsum j * Ucᴴ = (e c).val j := fun c =>
    projMeas_unitary_conj r hsum (ht_sub (ht_fin.mem_toFinset.mp (e c).property))
  choose U hUl hUr hUconj using hU_ex
  refine ⟨tf.card, U, fun c => ⟨hUl c, hUr c⟩, fun P hP => ?_⟩
  obtain ⟨Q, hQt, hPQ⟩ := Set.mem_iUnion₂.mp (ht_cov hP)
  let c : Fin tf.card := e.symm ⟨Q, ht_fin.mem_toFinset.mpr hQt⟩
  have hQc : (e c).val = Q := by simp [c]
  -- Rotate P back to a neighborhood of canonProj via U c
  let P' : Fin m → Mat (Fin d) := fun j => (U c)ᴴ * P j * U c
  have hP' : IsProjMeas r P' := by
    refine ⟨fun j => ?_, fun j => ?_, fun i j hij => ?_, ?_, fun j => ?_⟩
    · change ((U c)ᴴ * P j * U c)ᴴ = (U c)ᴴ * P j * U c
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hP.1 j).eq, Matrix.mul_assoc]
    · calc (U c)ᴴ * P j * U c * ((U c)ᴴ * P j * U c)
          = (U c)ᴴ * P j * (U c * (U c)ᴴ) * P j * U c := by simp only [Matrix.mul_assoc]
        _ = (U c)ᴴ * (P j * P j) * U c := by rw [hUr c, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U c)ᴴ * P j * U c := by rw [hP.2.1 j]
    · calc (U c)ᴴ * P i * U c * ((U c)ᴴ * P j * U c)
          = (U c)ᴴ * P i * (U c * (U c)ᴴ) * P j * U c := by simp only [Matrix.mul_assoc]
        _ = (U c)ᴴ * (P i * P j) * U c := by rw [hUr c, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP.2.2.1 i j hij, Matrix.mul_zero, Matrix.zero_mul]
    · simp only [P', ← sum_mul, ← mul_sum, hP.2.2.2.1, Matrix.mul_one, hUl c]
    · rw [Matrix.trace_mul_cycle, hUr c, Matrix.one_mul, hP.2.2.2.2 j]
  have hP'_close : ∀ j, frob (P' j - canonProj r hsum j) ≤ η := fun j => by
    have hdiff : P' j - canonProj r hsum j = (U c)ᴴ * (P j - Q j) * U c := by
      have hQ : canonProj r hsum j = (U c)ᴴ * Q j * U c := by
        rw [← hQc, ← hUconj c j]
        calc canonProj r hsum j = ((U c)ᴴ * U c) * canonProj r hsum j * ((U c)ᴴ * U c) := by
              rw [hUl c, Matrix.one_mul, Matrix.mul_one]
          _ = (U c)ᴴ * (U c * canonProj r hsum j * (U c)ᴴ) * U c := by simp only [Matrix.mul_assoc]
      rw [hQ]; simp only [P', mul_sub, sub_mul]
    rw [hdiff, frob_unitary_mul_right (hUr c),
      frob_unitary_mul_left (by rw [conjTranspose_conjTranspose]; exact hUr c)]
    exact (hPQ j).le
  obtain ⟨x, hxf, hx_le, hx_eq⟩ := local_chart_surjective r hsum hP' hP'_close
  refine ⟨c, x, hxf, hx_le, fun j => ?_⟩
  have h1 := hx_eq j
  calc U c * chartU (skewMat_skew r hsum x) * canonProj r hsum j *
        (chartU (skewMat_skew r hsum x))ᴴ * (U c)ᴴ
      = U c * (chartU (skewMat_skew r hsum x) * canonProj r hsum j *
        (chartU (skewMat_skew r hsum x))ᴴ) * (U c)ᴴ := by simp only [Matrix.mul_assoc]
    _ = U c * ((U c)ᴴ * P j * U c) * (U c)ᴴ := by rw [h1]
    _ = (U c * (U c)ᴴ) * P j * (U c * (U c)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = P j := by rw [hUr c, Matrix.one_mul, Matrix.mul_one]

/-- Block-diagonal classical-program universal POVM implementing any convex mixture of
`D` projective measurements `P_grid : Fin D → Fin m → Mat (Fin d)`. -/
private def blockDiagPOVM {d m D : ℕ} (P_grid : Fin D → Fin m → Mat (Fin d)) :
    Fin m → Mat (Fin d × Fin D) :=
  fun j => Matrix.of fun x y => if x.2 = y.2 then P_grid x.2 j x.1 y.1 else 0

private lemma blockDiagPOVM_isPOVM {d m D : ℕ} {P_grid : Fin D → Fin m → Mat (Fin d)}
    (hP : ∀ p, IsPOVM (P_grid p)) : IsPOVM (blockDiagPOVM P_grid) := by
  constructor
  · intro j
    constructor
    · change (blockDiagPOVM P_grid j)ᴴ = blockDiagPOVM P_grid j
      ext ⟨a, p⟩ ⟨b, q⟩
      simp only [blockDiagPOVM, conjTranspose_apply, of_apply]
      by_cases hpq : p = q
      · subst hpq
        have h := congrFun (congrFun (((hP p).1 j).isHermitian.eq) a) b
        simpa [conjTranspose_apply] using h
      · simp [hpq, Ne.symm hpq]
    · intro v
      have hquad : star v ⬝ᵥ (blockDiagPOVM P_grid j).mulVec v =
          ∑ p : Fin D, star (fun a => v (a, p)) ⬝ᵥ (P_grid p j).mulVec (fun a => v (a, p)) := by
        simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => sum_congr rfl fun a _ => ?_
        congr 1
        rw [sum_comm]
        rw [sum_eq_single p]
        · simp [blockDiagPOVM]
        · intro q _ hqp; exact sum_eq_zero fun b _ => by simp [blockDiagPOVM, Ne.symm hqp]
        · simp
      rw [hquad]
      exact Finset.sum_nonneg fun p _ => ((hP p).1 j).2 (fun a => v (a, p))
  · ext ⟨a, p⟩ ⟨b, q⟩
    simp only [Matrix.sum_apply, blockDiagPOVM, of_apply, one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, Prod.mk.injEq, and_true]
      have h := congrFun (congrFun (hP p).2 a) b
      simpa [Matrix.sum_apply, one_apply] using h
    · simp [hpq]

private lemma inducedEffect_blockDiag {d m D : ℕ} (P_grid : Fin D → Fin m → Mat (Fin d))
    (w : Fin D → ℝ) (j : Fin m) :
    inducedEffect (blockDiagPOVM P_grid j) (diagonal fun p => (w p : ℂ)) =
      ∑ p : Fin D, (w p : ℂ) • P_grid p j := by
  ext a b
  simp only [inducedEffect, blockDiagPOVM, Matrix.sum_apply, smul_apply, smul_eq_mul, of_apply]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single p]
  · simp [diagonal_apply_eq, mul_comm]
  · intro q _ hqp; simp [diagonal_apply_ne _ hqp]
  · simp

private lemma isState_diagonal_prob {D : ℕ} {w : Fin D → ℝ}
    (hnn : ∀ p, 0 ≤ w p) (hsum : ∑ p, w p = 1) :
    IsState (diagonal fun p => (w p : ℂ)) := by
  refine ⟨⟨?_, fun v => ?_⟩, ?_⟩
  · change (diagonal fun p => (w p : ℂ))ᴴ = diagonal fun p => (w p : ℂ)
    ext p q; by_cases h : p = q
    · subst h; simp [conjTranspose_apply]
    · simp [conjTranspose_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
  · have hq : star v ⬝ᵥ (diagonal fun p => (w p : ℂ)).mulVec v =
        ((∑ p : Fin D, w p * ‖v p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum]
      refine sum_congr rfl fun p _ => ?_
      push_cast; rw [← Complex.conj_mul', Complex.star_def]; ring
    rw [hq, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sum_nonneg fun p _ => mul_nonneg (hnn p) (sq_nonneg _), rfl⟩
  · simp only [trace, diag_apply, diagonal_apply_eq]
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]

/-- Product-distribution identity for independent Bernoulli weights on `ι → Bool`. -/
private lemma prod_bool_sum_weights {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) :
    ∑ b : ι → Bool, (∏ i : ι, if b i then θ i else 1 - θ i) = 1 := by
  have h := Fintype.prod_add (fun i => θ i) (fun i => 1 - θ i)
  -- Alternatively, prove by induction on Finset s of active coordinates
  have hgen : ∀ s : Finset ι,
      ∑ b : {i // i ∈ s} → Bool, (∏ i : {i // i ∈ s}, if b i then θ i.val else 1 - θ i.val) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      haveI : Unique ({i // i ∈ (∅ : Finset ι)} → Bool) := inferInstance
      simp
    | insert a s ha ih =>
      let e : ({i // i ∈ insert a s} → Bool) ≃ Bool × ({i // i ∈ s} → Bool) :=
        { toFun := fun b => (b ⟨a, mem_insert_self a s⟩, fun i => b ⟨i.val, mem_insert_of_mem i.property⟩)
          invFun := fun p i => if h : i.val = a then p.1 else p.2 ⟨i.val, (mem_insert.mp i.property).resolve_left h⟩
          left_inv := fun b => by
            ext ⟨i, hi⟩; by_cases h : i = a
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨ba, bs⟩ => by
            ext
            · simp
            · rename_i i; have hne : i.val ≠ a := fun h => ha (h ▸ i.property); simp [hne] }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hfac : ∀ (ba : Bool) (bs : {i // i ∈ s} → Bool),
          (∏ i : {i // i ∈ insert a s}, if e.symm (ba, bs) i then θ i.val else 1 - θ i.val) =
          (if ba then θ a else 1 - θ a) *
            (∏ i : {i // i ∈ s}, if bs i then θ i.val else 1 - θ i.val) := by
        intro ba bs
        let eidx : {i // i ∈ insert a s} ≃ Option {i // i ∈ s} :=
          { toFun := fun i => if h : i.val = a then none else some ⟨i.val, (mem_insert.mp i.property).resolve_left h⟩
            invFun := fun o => o.elim ⟨a, mem_insert_self a s⟩ fun i => ⟨i.val, mem_insert_of_mem i.property⟩
            left_inv := fun ⟨i, hi⟩ => by by_cases h : i = a <;> [subst h; skip] <;> simp [h]
            right_inv := fun o => by
              cases o with
              | none => simp
              | some i => have hne : i.val ≠ a := fun h => ha (h ▸ i.property); simp [hne] }
        rw [← Equiv.prod_comp eidx.symm, Fintype.prod_option]
        congr 1
        · simp [e, eidx]
        · refine prod_congr rfl fun i _ => ?_
          have hne : i.val ≠ a := fun h => ha (h ▸ i.property)
          simp [e, eidx, hne]
      simp_rw [hfac, ← mul_sum, ih, mul_one]
      simp
  let eAll : (ι → Bool) ≃ ({i // i ∈ (univ : Finset ι)} → Bool) :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv mem_univ).symm (Equiv.refl Bool)
  rw [← Equiv.sum_comp eAll.symm]
  have heq : ∀ b : {i // i ∈ (univ : Finset ι)} → Bool,
      (∏ i : ι, if eAll.symm b i then θ i else 1 - θ i) =
      (∏ i : {i // i ∈ (univ : Finset ι)}, if b i then θ i.val else 1 - θ i.val) := by
    intro b
    exact (Equiv.prod_comp (Equiv.subtypeUnivEquiv mem_univ) (fun i => if eAll.symm b i then θ i else 1 - θ i)).symm
  simp_rw [heq]
  exact hgen univ

/-- Zero-mean identity for coordinatewise randomized rounding: `∑ b, w_b * Δ_b(c) = 0`. -/
private lemma prod_bool_zero_mean {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) (h : ℝ) (c : ι) :
    ∑ b : ι → Bool, (∏ i : ι, if b i then θ i else 1 - θ i) *
      (if b c then (1 - θ c) * h else -(θ c * h)) = 0 := by
  let e : (ι → Bool) ≃ Bool × ({i : ι // i ≠ c} → Bool) :=
    { toFun := fun b => (b c, fun i => b i.val)
      invFun := fun p i => if h' : i = c then p.1 else p.2 ⟨i, h'⟩
      left_inv := fun b => by
        ext i; by_cases h' : i = c
        · subst h'; simp
        · simp [h']
      right_inv := fun ⟨bc, br⟩ => by
        ext
        · simp
        · rename_i i; simp [i.property] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hfac : ∀ (bc : Bool) (br : {i : ι // i ≠ c} → Bool),
      (∏ i : ι, if e.symm (bc, br) i then θ i else 1 - θ i) *
        (if e.symm (bc, br) c then (1 - θ c) * h else -(θ c * h)) =
      ((if bc then θ c else 1 - θ c) * (if bc then (1 - θ c) * h else -(θ c * h))) *
        (∏ i : {i : ι // i ≠ c}, if br i then θ i.val else 1 - θ i.val) := by
    intro bc br
    let eidx : ι ≃ Option {i : ι // i ≠ c} :=
      { toFun := fun i => if h' : i = c then none else some ⟨i, h'⟩
        invFun := fun o => o.elim c Subtype.val
        left_inv := fun i => by
          by_cases h' : i = c
          · subst h'; simp
          · simp [h']
        right_inv := fun o => by cases o with | none => simp | some i => simp [i.property] }
    have hprod : (∏ i : ι, if e.symm (bc, br) i then θ i else 1 - θ i) =
        (if bc then θ c else 1 - θ c) *
          (∏ i : {i : ι // i ≠ c}, if br i then θ i.val else 1 - θ i.val) := by
      rw [← Equiv.prod_comp eidx.symm, Fintype.prod_option]
      congr 1
      · simp [e, eidx]
      · refine prod_congr rfl fun i _ => by simp [e, eidx, i.property]
    have hc_val : e.symm (bc, br) c = bc := by simp [e]
    rw [hprod, hc_val]; ring
  simp_rw [hfac, ← mul_sum, prod_bool_sum_weights (fun i : {i : ι // i ≠ c} => θ i.val), mul_one]
  simp; ring

/-- Frobenius bound on `skewMat`: `frob (skewMat x) ≤ √(2 * q) * B` when `∀ c, |x c| ≤ B`. -/
lemma frob_skewMat_le {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d)
    (x : CoordIdx r hsum → ℝ) {B : ℝ} (hB : 0 ≤ B) (hx : ∀ c, |x c| ≤ B) :
    frob (skewMat r hsum x) ≤ Real.sqrt (2 * (paramDim d r : ℝ)) * B := by
  have hsq : frobSq (skewMat r hsum x) ≤ 2 * (paramDim d r : ℝ) * B ^ 2 := by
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
    have hsum_split : frobSq (skewMat r hsum x) =
        (∑ i : Fin d, ∑ j : Fin d,
          if blockOf r hsum i < blockOf r hsum j then ‖skewMat r hsum x i j‖ ^ 2 else 0) +
        (∑ i : Fin d, ∑ j : Fin d,
          if blockOf r hsum j < blockOf r hsum i then ‖skewMat r hsum x i j‖ ^ 2 else 0) := by
      unfold frobSq
      calc ∑ i : Fin d, ∑ j : Fin d, ‖skewMat r hsum x i j‖ ^ 2
          = ∑ i : Fin d, ∑ j : Fin d,
              ((if blockOf r hsum i < blockOf r hsum j then ‖skewMat r hsum x i j‖ ^ 2 else 0) +
               (if blockOf r hsum j < blockOf r hsum i then ‖skewMat r hsum x i j‖ ^ 2 else 0)) :=
            sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsplit i j
        _ = _ := by simp_rw [sum_add_distrib]
    rw [hsum_split]
    have hskew_norm : ∀ i j : Fin d, ‖skewMat r hsum x j i‖ = ‖skewMat r hsum x i j‖ := fun i j => by
      have h := congrFun (congrFun (skewMat_skew r hsum x) i) j
      simp only [conjTranspose_apply, neg_apply] at h
      simpa using congrArg norm h
    have hsym : (∑ i : Fin d, ∑ j : Fin d,
          if blockOf r hsum j < blockOf r hsum i then ‖skewMat r hsum x i j‖ ^ 2 else 0) =
        ∑ i : Fin d, ∑ j : Fin d,
          if blockOf r hsum i < blockOf r hsum j then ‖skewMat r hsum x i j‖ ^ 2 else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hskew_norm]
    rw [hsym, ← two_mul]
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
        ∑ _p : OffPair r hsum, (2 * B ^ 2) := by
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
  calc frob (skewMat r hsum x) = Real.sqrt (frobSq (skewMat r hsum x)) := rfl
    _ ≤ Real.sqrt (2 * (paramDim d r : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 * (paramDim d r : ℝ)) * Real.sqrt (B ^ 2) := Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (2 * (paramDim d r : ℝ)) * B := by rw [Real.sqrt_sq hB]

lemma skewMat_add {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d)
    (x y : CoordIdx r hsum → ℝ) :
    skewMat r hsum (fun c => x c + y c) = skewMat r hsum x + skewMat r hsum y := by
  simp only [skewMat, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  push_cast; rw [add_smul]

private lemma isProjMeas_conj {d m : ℕ} {r : Fin m → ℕ} {P : Fin m → Mat (Fin d)}
    (hP : IsProjMeas r P) {V : Mat (Fin d)} (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) :
    IsProjMeas r (fun j => V * P j * Vᴴ) := by
  refine ⟨fun j => ?_, fun j => ?_, fun i j hij => ?_, ?_, fun j => ?_⟩
  · change (V * P j * Vᴴ)ᴴ = V * P j * Vᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hP.1 j).eq, Matrix.mul_assoc]
  · calc V * P j * Vᴴ * (V * P j * Vᴴ) = V * P j * (Vᴴ * V) * P j * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (P j * P j) * Vᴴ := by rw [hVl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * P j * Vᴴ := by rw [hP.2.1 j]
  · calc V * P i * Vᴴ * (V * P j * Vᴴ) = V * P i * (Vᴴ * V) * P j * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (P i * P j) * Vᴴ := by rw [hVl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP.2.2.1 i j hij, Matrix.mul_zero, Matrix.zero_mul]
  · rw [← sum_mul, ← mul_sum, hP.2.2.2.1, Matrix.mul_one, hVr]
  · rw [Matrix.trace_mul_cycle, hVl, Matrix.one_mul, hP.2.2.2.2 j]

private lemma conj_expand {d : ℕ} (U0 P L R : Mat (Fin d)) :
    (U0 + L + R) * P * (U0 + L + R)ᴴ - U0 * P * U0ᴴ =
      (L * P * U0ᴴ + U0 * P * Lᴴ) + (R * P * U0ᴴ + U0 * P * Rᴴ + (L + R) * P * (L + R)ᴴ) := by
  rw [conjTranspose_add, conjTranspose_add, conjTranspose_add]
  simp only [add_mul, mul_add]; abel

/-- Core 2nd-order Frobenius error bound for coordinatewise randomized rounding in a single chart. -/
lemma chart_rounding_frob_bound {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d)
    {U : Mat (Fin d)} (hUl : Uᴴ * U = 1)
    (x : CoordIdx r hsum → ℝ) (hxf : frob (skewMat r hsum x) ≤ 1 / 8)
    (θ : CoordIdx r hsum → ℝ) (hθ0 : ∀ idx, 0 ≤ θ idx) (hθ1 : ∀ idx, θ idx ≤ 1)
    {h : ℝ} (hh_pos : 0 < h) (hstep_small : Real.sqrt (2 * (paramDim d r : ℝ)) * h ≤ 1 / 4)
    (j : Fin m) :
    let P0 := canonProj r hsum
    let w_corner (b : CoordIdx r hsum → Bool) : ℝ :=
      ∏ idx : CoordIdx r hsum, if b idx then θ idx else 1 - θ idx
    let Δ (b : CoordIdx r hsum → Bool) : CoordIdx r hsum → ℝ :=
      fun idx => if b idx then (1 - θ idx) * h else -(θ idx * h)
    let corner_x (b : CoordIdx r hsum → Bool) : CoordIdx r hsum → ℝ :=
      fun idx => x idx + Δ b idx
    frob ((∑ b : CoordIdx r hsum → Bool,
            (w_corner b : ℂ) •
              (U * chartU (skewMat_skew r hsum (corner_x b)) * P0 j *
                (chartU (skewMat_skew r hsum (corner_x b)))ᴴ * Uᴴ)) -
          (U * chartU (skewMat_skew r hsum x) * P0 j *
            (chartU (skewMat_skew r hsum x))ᴴ * Uᴴ)) ≤
      42 * (paramDim d r : ℝ) * h ^ 2 := by
  intro P0 w_corner Δ corner_x
  let q : ℕ := paramDim d r
  have hP0 := canonProj_isProjMeas r hsum
  have hP0_op : OpBound (P0 j) 1 := ⟨zero_le_one, fun v => by
    rw [one_pow, one_mul]
    unfold normSq; refine sum_le_sum fun a _ => ?_
    simp only [P0, canonProj, mulVec_diagonal]; split_ifs <;> simp⟩
  have hw_nn : ∀ b, 0 ≤ w_corner b := fun b =>
    prod_nonneg fun idx _ => by split_ifs <;> linarith [hθ0 idx, hθ1 idx]
  have hw_sum : ∑ b : CoordIdx r hsum → Bool, w_corner b = 1 := prod_bool_sum_weights θ
  have hΔ_le : ∀ b idx, |Δ b idx| ≤ h := fun b idx => by
    simp only [Δ]
    cases b idx
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, abs_mul, abs_of_nonneg (hθ0 idx),
        abs_of_pos hh_pos]
      nlinarith only [hθ1 idx, hh_pos]
    · simp only [↓reduceIte, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hθ1 idx)), abs_of_pos hh_pos]
      nlinarith only [hθ0 idx, hh_pos]
  have hfΔ : ∀ b, frob (skewMat r hsum (Δ b)) ≤ Real.sqrt (2 * (q : ℝ)) * h := fun b =>
    frob_skewMat_le r hsum (Δ b) hh_pos.le (hΔ_le b)
  have hfΔ_quarter : ∀ b, frob (skewMat r hsum (Δ b)) ≤ 1 / 4 := fun b =>
    (hfΔ b).trans hstep_small
  let X := skewMat r hsum x
  have hX := skewMat_skew r hsum x
  let U0 := chartU hX
  have hU0_ul : U0ᴴ * U0 = 1 := chartU_unitary_left hX (hxf.trans (by norm_num))
  let hS0 := matFunc_isHermitian (one_add_skew_sq_herm hX) Real.sqrt
  let L : Mat (Fin d) → Mat (Fin d) := fun D => D + sylvesterInv hS0 (X * D + D * X)
  have hL_add : ∀ A B, L (A + B) = L A + L B := fun A B => by
    simp only [L, mul_add, add_mul]
    have h1 : X * A + X * B + (A * X + B * X) = (X * A + A * X) + (X * B + B * X) := by abel
    rw [h1, sylvesterInv_add]; abel
  have hL_smul : ∀ (a : ℝ) (A : Mat (Fin d)), L ((a : ℂ) • A) = (a : ℂ) • L A := fun a A => by
    simp only [L, mul_smul_comm, smul_mul_assoc, ← smul_add, sylvesterInv_smul]
  have hL_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Mat (Fin d)),
      L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
    intro ι s f; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty, L, mul_zero, zero_mul, add_zero, sylvesterInv_zero]
    | insert a s ha ih => rw [sum_insert ha, hL_add, ih, sum_insert ha]
  have hlin_zero : ∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • skewMat r hsum (Δ b) = 0 := by
    simp only [skewMat, smul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun idx _ => ?_
    have hcomb : ∑ b : CoordIdx r hsum → Bool,
        (w_corner b : ℂ) • ((Δ b idx : ℂ) • basisMat r hsum idx) =
        ((∑ b : CoordIdx r hsum → Bool, w_corner b * Δ b idx : ℝ) : ℂ) • basisMat r hsum idx := by
      simp only [smul_smul, ← sum_smul, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hcomb, prod_bool_zero_mean θ h idx, Complex.ofReal_zero, zero_smul]
  have hL_zero : ∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • L (skewMat r hsum (Δ b)) = 0 := by
    have h1 : (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • L (skewMat r hsum (Δ b))) =
        L (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • skewMat r hsum (Δ b)) := by
      rw [hL_sum]; exact sum_congr rfl fun b _ => (hL_smul (w_corner b) _).symm
    rw [h1, hlin_zero]
    simp only [L, mul_zero, zero_mul, add_zero, sylvesterInv_zero]
  have hLh_zero : ∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (L (skewMat r hsum (Δ b)))ᴴ = 0 := by
    have h1 : (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • L (skewMat r hsum (Δ b)))ᴴ =
        ∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (L (skewMat r hsum (Δ b)))ᴴ := by
      rw [conjTranspose_sum]; refine sum_congr rfl fun b _ => ?_
      rw [conjTranspose_smul]; simp
    rw [← h1, hL_zero, conjTranspose_zero]
  let Ub (b : CoordIdx r hsum → Bool) : Mat (Fin d) := chartU (skewMat_skew r hsum (corner_x b))
  let Lb (b : CoordIdx r hsum → Bool) : Mat (Fin d) := L (skewMat r hsum (Δ b))
  let Rb (b : CoordIdx r hsum → Bool) : Mat (Fin d) := Ub b - U0 - Lb b
  have hUb_eq : ∀ b, Ub b = U0 + Lb b + Rb b := fun b => by simp only [Rb]; abel
  have hchart_congr : ∀ {A B : Mat (Fin d)} (hA : Aᴴ = -A) (hB : Bᴴ = -B), A = B → chartU hA = chartU hB := by
    rintro A _ hA hB rfl; rfl
  have htaylor : ∀ b, frob (Lb b) ≤ 2 * frob (skewMat r hsum (Δ b)) ∧
      frob (Rb b) ≤ 5 * frob (skewMat r hsum (Δ b)) ^ 2 := fun b => by
    have ht := chartU_taylor2 hX (skewMat_skew r hsum (Δ b)) (hxf.trans (by norm_num)) (hfΔ_quarter b)
    have hUeq : Ub b = chartU (skew_add hX (skewMat_skew r hsum (Δ b))) :=
      hchart_congr _ _ (skewMat_add r hsum x (Δ b))
    simpa only [Rb, Lb, U0, hUeq] using ht
  let Qb (b : CoordIdx r hsum → Bool) : Mat (Fin d) :=
    Rb b * P0 j * U0ᴴ + U0 * P0 j * (Rb b)ᴴ + (Lb b + Rb b) * P0 j * (Lb b + Rb b)ᴴ
  have hdiff_j :
      (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (U * Ub b * P0 j * (Ub b)ᴴ * Uᴴ)) -
        (U * U0 * P0 j * U0ᴴ * Uᴴ) =
      U * (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • Qb b) * Uᴴ := by
    have hpull : (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (U * (Ub b * P0 j * (Ub b)ᴴ) * Uᴴ)) -
        U * U0 * P0 j * U0ᴴ * Uᴴ =
        U * (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (Ub b * P0 j * (Ub b)ᴴ - U0 * P0 j * U0ᴴ)) * Uᴴ := by
      have h1 : U * U0 * P0 j * U0ᴴ * Uᴴ =
          ∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (U * (U0 * P0 j * U0ᴴ) * Uᴴ) := by
        rw [← sum_smul, ← Complex.ofReal_sum, hw_sum, Complex.ofReal_one, one_smul]
        simp only [Matrix.mul_assoc]
      rw [h1, ← sum_sub_distrib, mul_sum, sum_mul]
      refine sum_congr rfl fun b _ => ?_
      rw [← smul_sub, mul_smul_comm, smul_mul_assoc, ← sub_mul, ← mul_sub]
    have hreassoc : (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (U * Ub b * P0 j * (Ub b)ᴴ * Uᴴ)) =
        ∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (U * (Ub b * P0 j * (Ub b)ᴴ) * Uᴴ) :=
      sum_congr rfl fun b _ => by simp only [Matrix.mul_assoc]
    rw [hreassoc, hpull]
    refine congrArg (fun M => U * M * Uᴴ) ?_
    have hexpand : ∀ b, Ub b * P0 j * (Ub b)ᴴ - U0 * P0 j * U0ᴴ =
        (Lb b * P0 j * U0ᴴ + U0 * P0 j * (Lb b)ᴴ) + Qb b := fun b => by
      rw [hUb_eq b]; exact conj_expand U0 (P0 j) (Lb b) (Rb b)
    simp_rw [hexpand, smul_add, sum_add_distrib]
    have hlin_kill : (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (Lb b * P0 j * U0ᴴ)) +
        (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (U0 * P0 j * (Lb b)ᴴ)) = 0 := by
      have hL1 : ∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (Lb b * P0 j * U0ᴴ) =
          (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • Lb b) * P0 j * U0ᴴ := by
        rw [sum_mul, sum_mul]; exact sum_congr rfl fun b _ => by simp only [smul_mul_assoc]
      have hL2 : ∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (U0 * P0 j * (Lb b)ᴴ) =
          U0 * P0 j * (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (Lb b)ᴴ) := by
        rw [mul_sum]; exact sum_congr rfl fun b _ => by simp only [mul_smul_comm]
      rw [hL1, hL2, hL_zero, hLh_zero, zero_mul, zero_mul, mul_zero, add_zero]
    rw [hlin_kill, zero_add]
  change frob ((∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • (U * Ub b * P0 j * (Ub b)ᴴ * Uᴴ)) -
    (U * U0 * P0 j * U0ᴴ * Uᴴ)) ≤ 42 * (q : ℝ) * h ^ 2
  rw [hdiff_j, frob_unitary_mul_right (by rw [conjTranspose_conjTranspose]; exact hUl),
    frob_unitary_mul_left hUl]
  have hQb_le : ∀ b, frob (Qb b) ≤ 42 * (q : ℝ) * h ^ 2 := fun b => by
    have hL := (htaylor b).1
    have hR := (htaylor b).2
    have hd := hfΔ b
    have hd4 := hfΔ_quarter b
    have hd_nn := frob_nonneg (skewMat r hsum (Δ b))
    have h1 : frob (Rb b * P0 j * U0ᴴ) ≤ 5 * frob (skewMat r hsum (Δ b)) ^ 2 := by
      rw [frob_unitary_mul_right (by rw [conjTranspose_conjTranspose]; exact hU0_ul)]
      exact (frob_opBound_mul_right (by rw [(hP0.1 j).eq]; exact hP0_op)).trans (by rw [one_mul]; exact hR)
    have h2 : frob (U0 * P0 j * (Rb b)ᴴ) ≤ 5 * frob (skewMat r hsum (Δ b)) ^ 2 := by
      rw [Matrix.mul_assoc, frob_unitary_mul_left hU0_ul]
      exact (frob_opBound_mul_left hP0_op).trans (by rw [one_mul, frob_conjTranspose]; exact hR)
    have hLR : frob (Lb b + Rb b) ≤ (13 / 4 : ℝ) * frob (skewMat r hsum (Δ b)) := by
      have hadd := frob_add_le (Lb b) (Rb b); nlinarith only [hadd, hL, hR, hd4, hd_nn]
    have h3 : frob ((Lb b + Rb b) * P0 j * (Lb b + Rb b)ᴴ) ≤ 11 * frob (skewMat r hsum (Δ b)) ^ 2 := by
      calc frob ((Lb b + Rb b) * P0 j * (Lb b + Rb b)ᴴ)
          ≤ frob ((Lb b + Rb b) * P0 j) * frob (Lb b + Rb b)ᴴ := frob_mul_le _ _
        _ ≤ (1 * frob (Lb b + Rb b)) * frob (Lb b + Rb b) := by
            rw [frob_conjTranspose]
            exact mul_le_mul_of_nonneg_right
              (frob_opBound_mul_right (by rw [(hP0.1 j).eq]; exact hP0_op)) (frob_nonneg _)
        _ ≤ ((13 / 4) * frob (skewMat r hsum (Δ b))) * ((13 / 4) * frob (skewMat r hsum (Δ b))) := by
            rw [one_mul]; exact mul_le_mul hLR hLR (frob_nonneg _) (by positivity)
        _ ≤ 11 * frob (skewMat r hsum (Δ b)) ^ 2 := by nlinarith only [sq_nonneg (frob (skewMat r hsum (Δ b)))]
    have hd_sq : frob (skewMat r hsum (Δ b)) ^ 2 ≤ 2 * (q : ℝ) * h ^ 2 := by
      have hsq := pow_le_pow_left₀ hd_nn hd 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      exact hsq
    calc frob (Qb b)
        ≤ frob (Rb b * P0 j * U0ᴴ) + frob (U0 * P0 j * (Rb b)ᴴ) +
            frob ((Lb b + Rb b) * P0 j * (Lb b + Rb b)ᴴ) :=
          (frob_add_le _ _).trans (add_le_add_right (frob_add_le _ _) _)
      _ ≤ 21 * frob (skewMat r hsum (Δ b)) ^ 2 := by linarith only [h1, h2, h3]
      _ ≤ 21 * (2 * (q : ℝ) * h ^ 2) := by linarith only [hd_sq]
      _ = 42 * (q : ℝ) * h ^ 2 := by ring
  calc frob (∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • Qb b)
      ≤ ∑ b : CoordIdx r hsum → Bool, frob ((w_corner b : ℂ) • Qb b) := frob_sum_le _ _
    _ = ∑ b : CoordIdx r hsum → Bool, w_corner b * frob (Qb b) := by
        refine sum_congr rfl fun b _ => ?_
        rw [frob_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn b)]
    _ ≤ ∑ b : CoordIdx r hsum → Bool, w_corner b * (42 * (q : ℝ) * h ^ 2) :=
        sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hQb_le b) (hw_nn b)
    _ = (∑ b : CoordIdx r hsum → Bool, w_corner b) * (42 * (q : ℝ) * h ^ 2) := (sum_mul _ _ _).symm
    _ = 42 * (q : ℝ) * h ^ 2 := by rw [hw_sum, one_mul]

/-- **Universal Upper Bound with Classical Programs for Rank-`r` Projective Measurements**:
there exists `C > 0` (depending only on `d, m, r`) such that for every `0 < δ ≤ 1`,
there is a universal projective processor of program dimension `D` with
`D * (√δ)^q ≤ C` (`q = paramDim d r = d^2 - ∑ r_j^2`) whose program states are all
classical, i.e. diagonal in the computational basis of the program register. -/
theorem universal_classical_upper_bound {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ D : ℕ, 1 ≤ D ∧
          (D : ℝ) * (Real.sqrt δ) ^ paramDim d r ≤ C ∧
          IsUniversalClassicalProgram d D r δ := by
  obtain ⟨M, U, hU, hcov⟩ := projMeas_finite_atlas r hsum
  let q : ℕ := paramDim d r
  by_cases hM0 : M = 0
  · exfalso
    obtain ⟨c, _⟩ := hcov (canonProj r hsum) (canonProj_isProjMeas r hsum)
    subst hM0; exact c.elim0
  have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM0
  let P0 := canonProj r hsum
  have hP0 := canonProj_isProjMeas r hsum
  let K : ℝ := Real.sqrt (21 * (m : ℝ) * (q : ℝ)) + Real.sqrt (2 * (q : ℝ)) + 2
  have hK_pos : 0 < K := by positivity
  let C : ℝ := (M : ℝ) * K ^ q
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun δ hδ0 hδ1 => ?_⟩
  have hsqδ_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have hsqδ_le1 : Real.sqrt δ ≤ 1 := by
    calc Real.sqrt δ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hδ1
      _ = 1 := Real.sqrt_one
  let num : ℝ := Real.sqrt (21 * (m : ℝ) * (q : ℝ)) + Real.sqrt (2 * (q : ℝ))
  have hnum_nn : 0 ≤ num := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  let N : ℕ := max 1 (Nat.ceil (num / Real.sqrt δ))
  have hN_pos : 1 ≤ N := le_max_left _ _
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_ge : num / Real.sqrt δ ≤ (N : ℝ) := by
    have h1 : num / Real.sqrt δ ≤ (Nat.ceil (num / Real.sqrt δ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (num / Real.sqrt δ) ≤ N := le_max_right 1 _
    exact h1.trans (by exact_mod_cast h2)
  have hN_le : ((N + 1 : ℕ) : ℝ) * Real.sqrt δ ≤ K := by
    have hceil : (N : ℝ) ≤ num / Real.sqrt δ + 1 := by
      have h1 : (N : ℝ) = max (1 : ℝ) ((Nat.ceil (num / Real.sqrt δ) : ℕ) : ℝ) := by simp [N]
      rw [h1]
      apply max_le
      · have hpos : 0 ≤ num / Real.sqrt δ := div_nonneg hnum_nn hsqδ_pos.le
        linarith only [hpos]
      · exact (Nat.ceil_lt_add_one (div_nonneg hnum_nn hsqδ_pos.le)).le
    have h2 : ((N + 1 : ℕ) : ℝ) ≤ num / Real.sqrt δ + 2 := by push_cast; linarith only [hceil]
    calc ((N + 1 : ℕ) : ℝ) * Real.sqrt δ
        ≤ (num / Real.sqrt δ + 2) * Real.sqrt δ := mul_le_mul_of_nonneg_right h2 hsqδ_pos.le
      _ = num + 2 * Real.sqrt δ := by field_simp [hsqδ_pos.ne']
      _ ≤ K := by simp only [K, num]; linarith only [hsqδ_le1]
  let Idx : Type := Fin M × (CoordIdx r hsum → Fin (N + 1))
  let D : ℕ := Fintype.card Idx
  have hD_eq : D = M * (N + 1) ^ q := by simp [D, Idx, card_coordIdx r hsum, q]
  have hD_pos : 1 ≤ D := by rw [hD_eq]; exact Nat.mul_pos hM_pos (pow_pos (Nat.succ_pos N) q)
  have hD_bound : (D : ℝ) * (Real.sqrt δ) ^ q ≤ C := by
    rw [hD_eq]; push_cast
    calc (M : ℝ) * ((N : ℝ) + 1) ^ q * (Real.sqrt δ) ^ q
        = (M : ℝ) * (((N + 1 : ℕ) : ℝ) * Real.sqrt δ) ^ q := by push_cast; rw [mul_pow]; ring
      _ ≤ (M : ℝ) * K ^ q := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hN_le q) (Nat.cast_nonneg M)
  let h : ℝ := (1 / 4 : ℝ) / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  let gridPt (idx : CoordIdx r hsum → Fin (N + 1)) : CoordIdx r hsum → ℝ :=
    fun c => -(1 / 8 : ℝ) + ((idx c).val : ℝ) * h
  let P_idx (p : Idx) : Fin m → Mat (Fin d) :=
    if frob (skewMat r hsum (gridPt p.2)) ≤ 1 / 2 then
      fun j => U p.1 * chartU (skewMat_skew r hsum (gridPt p.2)) * P0 j *
        (chartU (skewMat_skew r hsum (gridPt p.2)))ᴴ * (U p.1)ᴴ
    else P0
  have hP_idx_proj : ∀ p : Idx, IsProjMeas r (P_idx p) := fun p => by
    simp only [P_idx]
    split_ifs with hf
    · let V := U p.1 * chartU (skewMat_skew r hsum (gridPt p.2))
      have hVl : Vᴴ * V = 1 := by
        simp only [V, conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U p.1)ᴴ (U p.1), (hU p.1).1, Matrix.one_mul,
          chartU_unitary_left (skewMat_skew r hsum _) hf]
      have hVr : V * Vᴴ = 1 := Matrix.mul_eq_one_comm.mp hVl
      have hPV : IsProjMeas r (fun j => V * P0 j * Vᴴ) := isProjMeas_conj hP0 hVl hVr
      have hVeq : (fun j => U p.1 * chartU (skewMat_skew r hsum (gridPt p.2)) * P0 j *
          (chartU (skewMat_skew r hsum (gridPt p.2)))ᴴ * (U p.1)ᴴ) = (fun j => V * P0 j * Vᴴ) := by
        ext j a b; simp only [V, conjTranspose_mul, Matrix.mul_assoc]
      rw [hVeq]; exact hPV
    · exact hP0
  let eD : Fin D ≃ Idx := (Fintype.equivFin Idx).symm
  let G : Fin m → Mat (Fin d × Fin D) := blockDiagPOVM (fun p => P_idx (eD p))
  refine ⟨D, hD_pos, hD_bound, G, blockDiagPOVM_isPOVM (fun p => isProjMeas_isPOVM (hP_idx_proj (eD p))), ?_⟩
  intro P hP
  obtain ⟨c, x, hxf, hx_le, hx_eq⟩ := hcov P hP
  have hcell : ∀ idx : CoordIdx r hsum, ∃ k : Fin N, ∃ θ : ℝ,
      0 ≤ θ ∧ θ ≤ 1 ∧ x idx = -(1 / 8 : ℝ) + ((k.val : ℝ) + θ) * h := fun idx => by
    let u : ℝ := (x idx + 1 / 8) / h
    have hu0 : 0 ≤ u := div_nonneg (by linarith [(abs_le.mp (hx_le idx)).1]) hh_pos.le
    have huN : u ≤ (N : ℝ) := by
      have h1 : x idx + 1 / 8 ≤ 1 / 4 := by linarith [(abs_le.mp (hx_le idx)).2]
      calc (x idx + 1 / 8) / h ≤ (1 / 4) / ((1 / 4) / (N : ℝ)) := div_le_div_of_nonneg_right h1 hh_pos.le
        _ = (N : ℝ) := by field_simp [hNR_pos.ne']
    by_cases htop : u = (N : ℝ)
    · refine ⟨⟨N - 1, by omega⟩, 1, zero_le_one, le_rfl, ?_⟩
      have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
        have : (N - 1 : ℕ) + 1 = N := Nat.sub_add_cancel hN_pos
        exact_mod_cast this
      rw [hN1]
      have hx' : x idx + 1 / 8 = (N : ℝ) * h := by
        have := (div_eq_iff hh_pos.ne').mp htop; linarith
      linarith
    · have hu_lt : u < (N : ℝ) := lt_of_le_of_ne huN htop
      let kN : ℕ := Nat.floor u
      have hk_lt : kN < N := (Nat.floor_lt hu0).mpr hu_lt
      refine ⟨⟨kN, hk_lt⟩, u - (kN : ℝ), sub_nonneg.mpr (Nat.floor_le hu0),
        by linarith [Nat.lt_floor_add_one u], ?_⟩
      have hx' : x idx + 1 / 8 = u * h := by simp only [u]; field_simp [hh_pos.ne']
      have : ((kN : ℝ) + (u - (kN : ℝ))) * h = u * h := by ring
      linarith
  choose k_coord θ hθ0 hθ1 hx_cell using hcell
  let corner (b : CoordIdx r hsum → Bool) : CoordIdx r hsum → Fin (N + 1) :=
    fun idx => if b idx then ⟨(k_coord idx).val + 1, by omega⟩ else ⟨(k_coord idx).val, by omega⟩
  let w_corner (b : CoordIdx r hsum → Bool) : ℝ :=
    ∏ idx : CoordIdx r hsum, if b idx then θ idx else 1 - θ idx
  have hw_nn : ∀ b, 0 ≤ w_corner b := fun b =>
    prod_nonneg fun idx _ => by split_ifs <;> linarith [hθ0 idx, hθ1 idx]
  have hw_sum : ∑ b : CoordIdx r hsum → Bool, w_corner b = 1 := prod_bool_sum_weights θ
  let wD (p : Fin D) : ℝ :=
    ∑ b : CoordIdx r hsum → Bool, if eD p = (c, corner b) then w_corner b else 0
  have hwD_nn : ∀ p, 0 ≤ wD p := fun p => sum_nonneg fun b _ => by split_ifs; exact hw_nn b; exact le_rfl
  have hwD_sum : ∑ p : Fin D, wD p = 1 := by
    simp only [wD]; rw [sum_comm]
    have h1 : ∀ b : CoordIdx r hsum → Bool,
        (∑ p : Fin D, if eD p = (c, corner b) then w_corner b else 0) = w_corner b := fun b => by
      rw [sum_eq_single (eD.symm (c, corner b))]
      · simp
      · intro p _ hp; rw [if_neg]; intro heq; exact hp (by rw [← heq, Equiv.symm_apply_apply])
      · simp
    simp_rw [h1]; exact hw_sum
  let σ : Mat (Fin D) := diagonal fun p => (wD p : ℂ)
  have hσ_diag : ∀ p p' : Fin D, p ≠ p' → σ p p' = 0 := fun p p' hpp => by
    change (diagonal fun p => (wD p : ℂ)) p p' = 0
    exact diagonal_apply_ne _ hpp
  refine ⟨σ, ⟨isState_diagonal_prob hwD_nn hwD_sum, hσ_diag⟩, fun ρ hρ => ?_⟩
  have hind : ∀ j : Fin m, inducedEffect (G j) σ =
      ∑ b : CoordIdx r hsum → Bool, (w_corner b : ℂ) • P_idx (c, corner b) j := fun j => by
    rw [inducedEffect_blockDiag]
    simp only [wD, Complex.ofReal_sum, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single (eD.symm (c, corner b))]
    · simp
    · intro p _ hp
      have hne : eD p ≠ (c, corner b) := fun heq => hp (by rw [← heq, Equiv.symm_apply_apply])
      simp [hne]
    · simp
  have hstep_small : Real.sqrt (2 * (q : ℝ)) * h ≤ 1 / 4 := by
    have hN1 : Real.sqrt (2 * (q : ℝ)) ≤ (N : ℝ) := by
      have h1 : Real.sqrt (2 * (q : ℝ)) ≤ num := by
        simp only [num]; linarith only [Real.sqrt_nonneg (21 * (m : ℝ) * (q : ℝ))]
      have h2 : num ≤ num / Real.sqrt δ := by
        rw [le_div_iff₀ hsqδ_pos]; nlinarith only [hnum_nn, hsqδ_le1]
      linarith only [h1, h2, hN_ge]
    simp only [h]
    rw [mul_div_assoc', div_le_iff₀ hNR_pos]
    nlinarith only [hN1, Real.sqrt_nonneg (2 * (q : ℝ))]
  have herr_quad : 21 * (m : ℝ) * (q : ℝ) * h ^ 2 ≤ δ := by
    have hN2 : Real.sqrt (21 * (m : ℝ) * (q : ℝ)) / Real.sqrt δ ≤ (N : ℝ) := by
      have h1 : Real.sqrt (21 * (m : ℝ) * (q : ℝ)) ≤ num := by
        simp only [num]; linarith only [Real.sqrt_nonneg (2 * (q : ℝ))]
      exact (div_le_div_of_nonneg_right h1 hsqδ_pos.le).trans hN_ge
    have hsq : 21 * (m : ℝ) * (q : ℝ) / δ ≤ (N : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hsqδ_pos.le) hN2 2
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ0.le] at h1
      exact h1
    have hmul : 21 * (m : ℝ) * (q : ℝ) ≤ (N : ℝ) ^ 2 * δ := (div_le_iff₀ hδ0).mp hsq
    simp only [h, div_pow]
    rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hNR_pos)]
    nlinarith only [hmul, hδ0, hNR_pos]
  let Δ (b : CoordIdx r hsum → Bool) : CoordIdx r hsum → ℝ :=
    fun idx => if b idx then (1 - θ idx) * h else -(θ idx * h)
  have hgrid_eq : ∀ b, gridPt (corner b) = fun idx => x idx + Δ b idx := fun b => funext fun idx => by
    simp only [gridPt, corner, Δ, hx_cell idx]
    cases b idx <;> simp <;> ring
  have hΔ_le : ∀ b idx, |Δ b idx| ≤ h := fun b idx => by
    simp only [Δ]
    cases b idx
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, abs_mul, abs_of_nonneg (hθ0 idx),
        abs_of_pos hh_pos]
      nlinarith only [hθ1 idx, hh_pos]
    · simp only [↓reduceIte, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hθ1 idx)), abs_of_pos hh_pos]
      nlinarith only [hθ0 idx, hh_pos]
  have hgrid_frob : ∀ b, frob (skewMat r hsum (gridPt (corner b))) ≤ 1 / 2 := fun b => by
    rw [hgrid_eq b, skewMat_add]
    have hfΔ := (frob_skewMat_le r hsum (Δ b) hh_pos.le (hΔ_le b)).trans hstep_small
    exact (frob_add_le _ _).trans (by linarith only [hxf, hfΔ])
  have herr_j : ∀ j : Fin m, frob (inducedEffect (G j) σ - P j) ≤ 42 * (q : ℝ) * h ^ 2 := fun j => by
    rw [hind j, ← hx_eq j]
    have hP_idx_eq : ∀ b, P_idx (c, corner b) j =
        U c * chartU (skewMat_skew r hsum (fun idx => x idx + Δ b idx)) * P0 j *
          (chartU (skewMat_skew r hsum (fun idx => x idx + Δ b idx)))ᴴ * (U c)ᴴ := fun b => by
      simp only [P_idx, if_pos (hgrid_frob b)]
      have hcong : ∀ f g : CoordIdx r hsum → ℝ, f = g →
          U c * chartU (skewMat_skew r hsum f) * P0 j * (chartU (skewMat_skew r hsum f))ᴴ * (U c)ᴴ =
          U c * chartU (skewMat_skew r hsum g) * P0 j * (chartU (skewMat_skew r hsum g))ᴴ * (U c)ᴴ := by
        rintro f _ rfl; rfl
      exact hcong _ _ (hgrid_eq b)
    simp_rw [hP_idx_eq]
    exact chart_rounding_frob_bound r hsum (hU c).1 x hxf θ hθ0 hθ1 hh_pos hstep_small j
  unfold tvDist
  have hterm : ∀ j : Fin m,
      |((G j * (ρ ⊗ₖ σ)).trace).re - ((P j * ρ).trace).re| ≤ 42 * (q : ℝ) * h ^ 2 := fun j => by
    rw [trace_mul_kron]
    have hsub : ((inducedEffect (G j) σ * ρ).trace).re - ((P j * ρ).trace).re =
        (((inducedEffect (G j) σ - P j) * ρ).trace).re := by
      rw [sub_mul, Matrix.trace_sub, Complex.sub_re]
    rw [hsub]
    exact (trace_mul_state_le_frob _ hρ).trans (herr_j j)
  calc (1 / 2 : ℝ) * ∑ j : Fin m, |((G j * (ρ ⊗ₖ σ)).trace).re - ((P j * ρ).trace).re|
      ≤ (1 / 2 : ℝ) * ∑ _j : Fin m, (42 * (q : ℝ) * h ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hterm j) (by norm_num)
    _ = 21 * (m : ℝ) * (q : ℝ) * h ^ 2 := by simp; ring
    _ ≤ δ := herr_quad

/-- **Universal Upper Bound for Rank-`r` Projective Measurements**:
there exists `C > 0` (depending only on `d, m, r`) such that for every `0 < δ ≤ 1`,
there is a universal projective processor of program dimension `D` with
`D * (√δ)^q ≤ C` (`q = paramDim d r = d^2 - ∑ r_j^2`). -/
theorem universal_upper_bound {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ D : ℕ, 1 ≤ D ∧
          (D : ℝ) * (Real.sqrt δ) ^ paramDim d r ≤ C ∧
          IsUniversalProgram d D r δ := by
  obtain ⟨C, hC, hub⟩ := universal_classical_upper_bound r hsum
  refine ⟨C, hC, fun δ hδ0 hδ1 => ?_⟩
  obtain ⟨D, hD, hDC, hcl⟩ := hub δ hδ0 hδ1
  exact ⟨D, hD, hDC, hcl.toUniversal⟩

/-! ### Section 5: All Binary POVMs — Exact Scaling `Θ(δ^{-⌊d²/4⌋})` -/

/-- Every finite real tuple admits a sorting permutation making it non-increasing. -/
private lemma exists_antitone_perm : ∀ {n : ℕ} (f : Fin n → ℝ),
    ∃ σ : Equiv.Perm (Fin n), Antitone (f ∘ σ)
  | 0, _ => ⟨Equiv.refl _, fun i => i.elim0⟩
  | n + 1, f => by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (univ : Finset (Fin (n + 1))) f univ_nonempty
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
    let f' : Fin n → ℝ := fun k => f (τ k.succ)
    obtain ⟨σ', hσ'⟩ := exists_antitone_perm f'
    let σ_ext : Equiv.Perm (Fin (n + 1)) :=
      { toFun := Fin.cases 0 (fun k => (σ' k).succ)
        invFun := Fin.cases 0 (fun k => (σ'.symm k).succ)
        left_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
    refine ⟨σ_ext.trans τ, fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero =>
      simp only [Function.comp_apply, Equiv.trans_apply, σ_ext, Equiv.coe_fn_mk, Fin.cases_zero,
        τ, Equiv.swap_apply_left]
      exact hi₀ _ (mem_univ _)
    | succ a =>
      cases j using Fin.cases with
      | zero => exact False.elim (Nat.not_lt_zero a.val (by simp at hij))
      | succ b =>
        have hab : a ≤ b := by simp at hij; exact hij
        simpa [Function.comp_apply, σ_ext, f'] using hσ' hab

/-- Telescoping sum over a suffix `[a, n)` of `Fin n`. -/
private lemma fin_suffix_telescope {n : ℕ} (t : Fin (n + 1) → ℝ) :
    ∀ a : ℕ, (ha : a ≤ n) →
      (∑ k : Fin n, if a ≤ k.val then t k.castSucc - t k.succ else 0) =
        t ⟨a, Nat.lt_succ_of_le ha⟩ - t (Fin.last n) := by
  induction n with
  | zero =>
    intro a ha
    have ha0 : a = 0 := by omega
    subst ha0; simp [Fin.last]
  | succ n ih =>
    intro a ha
    by_cases han : a = n + 1
    · subst han
      have h0 : ∀ k : Fin (n + 1), ¬ (n + 1 ≤ k.val) := fun k => by omega
      simp [h0, Fin.last]
    · have ha' : a ≤ n := by omega
      rw [Fin.sum_univ_castSucc]
      have hlast : a ≤ (Fin.last n).val := by simpa using ha'
      rw [if_pos hlast]
      have hprev := ih (fun i => t i.castSucc) a ha'
      have hcongr : (∑ k : Fin n, if a ≤ k.castSucc.val then t k.castSucc.castSucc - t k.castSucc.succ else 0) =
          ∑ k : Fin n, if a ≤ k.val then t k.castSucc.castSucc - t k.succ.castSucc else 0 := by
        refine sum_congr rfl fun k _ => ?_
        have h1 : k.castSucc.val = k.val := rfl
        have h2 : k.castSucc.succ = k.succ.castSucc := Fin.ext rfl
        rw [h1, h2]
      rw [hcongr, hprev]
      have hfin1 : (⟨a, Nat.lt_succ_of_le ha'⟩ : Fin (n + 1)).castSucc = ⟨a, Nat.lt_succ_of_le ha⟩ :=
        Fin.ext rfl
      have hfin2 : (Fin.last n).castSucc = (Fin.last n : Fin (n + 1)).castSucc := rfl
      have hfin3 : (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) := Fin.ext rfl
      rw [hfin1, hfin3]
      ring

/-- **Spectral threshold convex decomposition**: every binary POVM `M : Fin 2 → Mat (Fin d)`
is a convex combination `M = ∑ k : Fin (d + 1), w k • P k` of rank-`(k, d - k)` binary
projective measurements. -/
theorem binary_povm_convex_proj {d : ℕ} {M : Fin 2 → Mat (Fin d)} (hM : IsPOVM M) :
    ∃ (w : Fin (d + 1) → ℝ) (P : Fin (d + 1) → Fin 2 → Mat (Fin d)),
      (∀ k, 0 ≤ w k) ∧
      (∑ k : Fin (d + 1), w k = 1) ∧
      (∀ k : Fin (d + 1), IsProjMeas ![k.val, d - k.val] (P k)) ∧
      (∀ j : Fin 2, M j = ∑ k : Fin (d + 1), (w k : ℂ) • P k j) := by
  have hH := (hM.1 0).isHermitian
  let U : Mat (Fin d) := hH.eigenvectorUnitary
  let lam : Fin d → ℝ := hH.eigenvalues
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property)
  have hspec : M 0 = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hM1_eq : M 1 = 1 - M 0 := by
    have hsum := hM.2
    rw [Fin.sum_univ_two] at hsum
    exact eq_sub_of_add_eq' hsum
  have hlam0 : ∀ i, 0 ≤ lam i := (hM.1 0).eigenvalues_nonneg
  have hlam1 : ∀ i, lam i ≤ 1 := fun i => by
    let u : Fin d → ℂ := fun a => U a i
    have hu_norm : normSq u = 1 := by
      apply Complex.ofReal_injective
      rw [ofReal_normSq, Complex.ofReal_one]
      have h := congrFun (congrFun hUl i) i
      simpa [u, dotProduct, mul_apply, conjTranspose_apply] using h
    have hUu : Uᴴ.mulVec u = Pi.single i 1 := by
      ext j
      have h := congrFun (congrFun hUl j) i
      simp only [u, mulVec, dotProduct, mul_apply, conjTranspose_apply, one_apply] at h ⊢
      by_cases hij : j = i
      · subst hij; simpa using h
      · rw [Pi.single_eq_of_ne hij]; simpa [hij] using h
    have hM0u : star u ⬝ᵥ (M 0).mulVec u = (lam i : ℂ) := by
      have hdiag : (diagonal (fun a => (lam a : ℂ))).mulVec (Pi.single i 1) =
          (lam i : ℂ) • (Pi.single i (1 : ℂ) : Fin d → ℂ) := by
        ext a; rw [mulVec_diagonal]; by_cases ha : a = i
        · subst ha; simp
        · simp [ha]
      rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, hUu, hdiag, mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hUei : U.mulVec (Pi.single i 1) = u := by
        ext a; simp [u, mulVec, dotProduct, Pi.single_apply]
      rw [hUei, ← ofReal_normSq, hu_norm, Complex.ofReal_one, mul_one]
    have hM1u : star u ⬝ᵥ (M 1).mulVec u = ((1 - lam i : ℝ) : ℂ) := by
      rw [hM1_eq, sub_mulVec, one_mulVec, dotProduct_sub, ← ofReal_normSq, hu_norm, hM0u]
      push_cast; ring
    have hpsd := (hM.1 1).2 u
    rw [hM1u, Complex.nonneg_iff] at hpsd
    simp only [Complex.ofReal_re] at hpsd
    linarith [hpsd.1]
  obtain ⟨σ, hσ⟩ := exists_antitone_perm lam
  let t : Fin (d + 2) → ℝ := fun idx =>
    if h0 : idx.val = 0 then 1
    else if hlt : idx.val ≤ d then lam (σ ⟨idx.val - 1, by omega⟩)
    else 0
  let w : Fin (d + 1) → ℝ := fun k => t k.castSucc - t k.succ
  have hw_nn : ∀ k : Fin (d + 1), 0 ≤ w k := fun k => by
    have hcs : k.castSucc.val = k.val := rfl
    have hsc : k.succ.val = k.val + 1 := rfl
    simp only [w, sub_nonneg, t, hcs, hsc]
    by_cases hk0 : k.val = 0
    · rw [dif_pos hk0, dif_neg (by omega : ¬ (k.val + 1 = 0))]
      split_ifs with h1
      · exact hlam1 _
      · exact zero_le_one
    · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hk_le : k.val ≤ d := Nat.le_of_lt_succ k.isLt
      rw [dif_neg hk0, dif_pos hk_le, dif_neg (by omega : ¬ (k.val + 1 = 0))]
      split_ifs with h2
      · exact hσ (Fin.mk_le_mk.mpr (by omega))
      · exact hlam0 _
  have hw_sum : ∑ k : Fin (d + 1), w k = 1 := by
    have h := fin_suffix_telescope t 0 (Nat.zero_le _)
    have h0 : ∀ k : Fin (d + 1), 0 ≤ k.val := fun _ => Nat.zero_le _
    simp only [h0, ↓reduceIte] at h
    rw [h]
    simp only [t, ↓reduceDIte, Fin.val_last, Nat.add_eq_zero, one_ne_zero, and_false,
      show ¬ (d + 1 ≤ d) by omega]
    ring
  let P : Fin (d + 1) → Fin 2 → Mat (Fin d) := fun k j =>
    if j = 0 then U * diagonal (fun i => if (σ.symm i).val < k.val then (1 : ℂ) else 0) * Uᴴ
    else U * diagonal (fun i => if (σ.symm i).val < k.val then (0 : ℂ) else 1) * Uᴴ
  have hP_proj : ∀ k : Fin (d + 1), IsProjMeas ![k.val, d - k.val] (P k) := fun k => by
    let D0 : Mat (Fin d) := diagonal (fun i => if (σ.symm i).val < k.val then (1 : ℂ) else 0)
    let D1 : Mat (Fin d) := diagonal (fun i => if (σ.symm i).val < k.val then (0 : ℂ) else 1)
    have hP0 : P k 0 = U * D0 * Uᴴ := by simp [P, D0]
    have hP1 : P k 1 = U * D1 * Uᴴ := by simp [P, D1]
    have hD0_herm : D0ᴴ = D0 := by
      ext a b; by_cases h : a = b
      · subst h; simp only [D0, conjTranspose_apply, diagonal_apply_eq]; split_ifs <;> simp
      · simp [D0, conjTranspose_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
    have hD1_herm : D1ᴴ = D1 := by
      ext a b; by_cases h : a = b
      · subst h; simp only [D1, conjTranspose_apply, diagonal_apply_eq]; split_ifs <;> simp
      · simp [D1, conjTranspose_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]
    have hD0_sq : D0 * D0 = D0 := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
    have hD1_sq : D1 * D1 = D1 := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
    have hD01 : D0 * D1 = 0 := by
      rw [diagonal_mul_diagonal]; ext a b; by_cases h : a = b
      · subst h; simp
      · simp [diagonal_apply_ne _ h]
    have hD10 : D1 * D0 = 0 := by
      rw [diagonal_mul_diagonal]; ext a b; by_cases h : a = b
      · subst h; simp
      · simp [diagonal_apply_ne _ h]
    have hD_sum : D0 + D1 = 1 := by
      ext a b; by_cases h : a = b
      · subst h; simp only [D0, D1, add_apply, diagonal_apply_eq, one_apply_eq]; split_ifs <;> simp
      · simp [D0, D1, diagonal_apply_ne _ h, one_apply_ne h]
    have htr0 : D0.trace = (k.val : ℂ) := by
      simp only [D0, trace, diag_apply, diagonal_apply_eq]
      rw [← Equiv.sum_comp σ]
      simp only [Equiv.symm_apply_apply]
      have hcard : (univ.filter fun a : Fin d => a.val < k.val).card = k.val := by
        have hbij : (univ.filter fun a : Fin d => a.val < k.val).card = (Finset.univ : Finset (Fin k.val)).card := by
          refine Finset.card_bij (fun a ha => ⟨a.val, (mem_filter.mp ha).2⟩)
            (fun _ _ => mem_univ _)
            (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, b.isLt⟩, Fin.ext rfl⟩)
        rw [hbij, Finset.card_fin]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hcard]
    have htr1 : D1.trace = ((d - k.val : ℕ) : ℂ) := by
      have hsum_tr : D0.trace + D1.trace = (d : ℂ) := by
        rw [← Matrix.trace_add, hD_sum, trace_one, Fintype.card_fin]
      rw [htr0] at hsum_tr
      have hk_le : k.val ≤ d := Nat.le_of_lt_succ k.isLt
      have hcast : ((d - k.val : ℕ) : ℂ) = (d : ℂ) - (k.val : ℂ) := by
        rw [Nat.cast_sub hk_le]
      rw [hcast]; linear_combination hsum_tr
    refine ⟨fun j => ?_, fun j => ?_, fun i j hij => ?_, ?_, fun j => ?_⟩
    · fin_cases j
      · change (P k 0)ᴴ = P k 0; rw [hP0, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD0_herm, Matrix.mul_assoc]
      · change (P k 1)ᴴ = P k 1; rw [hP1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD1_herm, Matrix.mul_assoc]
    · fin_cases j <;> dsimp only
      · change P k 0 * P k 0 = P k 0
        rw [hP0]; calc U * D0 * Uᴴ * (U * D0 * Uᴴ) = U * (D0 * (Uᴴ * U) * D0) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * D0 * Uᴴ := by rw [hUl, Matrix.mul_one, hD0_sq]
      · change P k 1 * P k 1 = P k 1
        rw [hP1]; calc U * D1 * Uᴴ * (U * D1 * Uᴴ) = U * (D1 * (Uᴴ * U) * D1) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * D1 * Uᴴ := by rw [hUl, Matrix.mul_one, hD1_sq]
    · fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
      · exact absurd rfl hij
      · change P k 0 * P k 1 = 0
        rw [hP0, hP1]; calc U * D0 * Uᴴ * (U * D1 * Uᴴ) = U * (D0 * (Uᴴ * U) * D1) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hUl, Matrix.mul_one, hD01, Matrix.mul_zero, Matrix.zero_mul]
      · change P k 1 * P k 0 = 0
        rw [hP1, hP0]; calc U * D1 * Uᴴ * (U * D0 * Uᴴ) = U * (D1 * (Uᴴ * U) * D0) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hUl, Matrix.mul_one, hD10, Matrix.mul_zero, Matrix.zero_mul]
      · exact absurd rfl hij
    · rw [Fin.sum_univ_two, hP0, hP1, ← add_mul, ← mul_add, hD_sum, Matrix.mul_one, hUr]
    · fin_cases j <;> dsimp only
      · change (P k 0).trace = (k.val : ℂ)
        rw [hP0, Matrix.trace_mul_cycle, hUl, Matrix.one_mul, htr0]
      · change (P k 1).trace = ((d - k.val : ℕ) : ℂ)
        rw [hP1, Matrix.trace_mul_cycle, hUl, Matrix.one_mul, htr1]
  have hM0_eq : M 0 = ∑ k : Fin (d + 1), (w k : ℂ) • P k 0 := by
    rw [hspec]
    have hdiag : diagonal (fun i => (lam i : ℂ)) =
        ∑ k : Fin (d + 1), (w k : ℂ) • diagonal (fun i => if (σ.symm i).val < k.val then (1 : ℂ) else 0) := by
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab
        simp only [diagonal_apply_eq, smul_apply, smul_eq_mul]
        have htele := fin_suffix_telescope t ((σ.symm a).val + 1) (by omega)
        have hval : t ⟨(σ.symm a).val + 1, by omega⟩ - t (Fin.last (d + 1)) = lam a := by
          simp only [t, Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceDIte,
            show (σ.symm a).val + 1 ≤ d by omega, Nat.add_sub_cancel, Fin.eta,
            Equiv.apply_symm_apply, Fin.val_last, show ¬ (d + 1 ≤ d) by omega, sub_zero]
        rw [hval] at htele
        have hcast : ((lam a : ℝ) : ℂ) = ∑ k : Fin (d + 1), (w k : ℂ) * (if (σ.symm a).val < k.val then (1 : ℂ) else 0) := by
          rw [← htele, Complex.ofReal_sum]
          refine sum_congr rfl fun k _ => ?_
          have hiff : (σ.symm a).val + 1 ≤ k.val ↔ (σ.symm a).val < k.val := by omega
          by_cases hk : (σ.symm a).val < k.val
          · rw [if_pos (hiff.mpr hk), if_pos hk, mul_one]
          · rw [if_neg (mt hiff.mp hk), if_neg hk, mul_zero, Complex.ofReal_zero]
        exact hcast
      · simp [diagonal_apply_ne _ hab]
    rw [hdiag, mul_sum, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    simp only [P, ↓reduceIte, mul_smul_comm, smul_mul_assoc]
  refine ⟨w, P, hw_nn, hw_sum, hP_proj, fun j => ?_⟩
  fin_cases j <;> dsimp only
  · exact hM0_eq
  · change M 1 = ∑ k : Fin (d + 1), (w k : ℂ) • P k 1
    have hP1_sub : ∀ k : Fin (d + 1), P k 1 = 1 - P k 0 := fun k => by
      have hsum := (hP_proj k).2.2.2.1
      rw [Fin.sum_univ_two] at hsum
      exact eq_sub_of_add_eq' hsum
    simp_rw [hP1_sub, smul_sub, sum_sub_distrib, ← sum_smul, ← Complex.ofReal_sum, hw_sum,
      Complex.ofReal_one, one_smul]
    rw [← hM0_eq, hM1_eq]

private def liftPair {ι : Type*} {α : ι → Type*} {A : Type*} (a : A) (x : Σ k, α k) :
    Σ k, A × α k := ⟨x.1, (a, x.2)⟩

private lemma liftPair_mk {ι : Type*} {α : ι → Type*} {A : Type*} (a : A) (k : ι) (x : α k) :
    liftPair a (⟨k, x⟩ : Σ k, α k) = ⟨k, (a, x)⟩ := rfl

private def sigmaEntry {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (M : ∀ k : ι, α k → α k → ℂ) (x y : Σ k, α k) : ℂ :=
  if h : x.1 = y.1 then M x.1 x.2 (h ▸ y.2) else 0

private lemma sigmaEntry_same {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (M : ∀ k : ι, α k → α k → ℂ) (k : ι) (x y : α k) :
    sigmaEntry M ⟨k, x⟩ ⟨k, y⟩ = M k x y := by simp [sigmaEntry]

private lemma sigmaEntry_ne {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (M : ∀ k : ι, α k → α k → ℂ) {k₁ k₂ : ι} (h : k₁ ≠ k₂) (x : α k₁) (y : α k₂) :
    sigmaEntry M ⟨k₁, x⟩ ⟨k₂, y⟩ = 0 := by simp [sigmaEntry, h]

private lemma star_sigmaEntry {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (M : ∀ k : ι, α k → α k → ℂ)
    (hH : ∀ k x y, star (M k y x) = M k x y) (x y : Σ k, α k) :
    star (sigmaEntry M y x) = sigmaEntry M x y := by
  rcases x with ⟨k₁, x⟩; rcases y with ⟨k₂, y⟩
  by_cases h : k₁ = k₂
  · subst h; simp [sigmaEntry_same, hH]
  · simp [sigmaEntry_ne, h, Ne.symm h]

/-- **Universal Upper Bound with Classical Programs for ALL Binary POVMs**:
there exists `C > 0` (depending only on `d`) such that for every `0 < δ ≤ 1`,
there is a universal binary-POVM processor of program dimension `D` with
`D * δ^{⌊d²/4⌋} ≤ C` whose program states are all classical. -/
theorem binary_povm_classical_upper_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ D : ℕ, 1 ≤ D ∧
          (D : ℝ) * δ ^ (d ^ 2 / 4) ≤ C ∧
          IsUniversalClassicalBinaryPOVM d D δ := by
  -- Obtain a classical-program universal projective processor family for each rank k ∈ {0, ..., d}
  have hproj : ∀ k : Fin (d + 1), ∃ Ck : ℝ, 0 < Ck ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ Dk : ℕ, 1 ≤ Dk ∧
          (Dk : ℝ) * (Real.sqrt δ) ^ paramDim d ![k.val, d - k.val] ≤ Ck ∧
          IsUniversalClassicalProgram d Dk ![k.val, d - k.val] δ := fun k =>
    universal_classical_upper_bound ![k.val, d - k.val] (by rw [Fin.sum_univ_two]; simp; omega)
  choose Ck hCk_pos hCk_ex using hproj
  let C : ℝ := ∑ k : Fin (d + 1), Ck k
  have hC_pos : 0 < C :=
    Finset.sum_pos (fun k _ => hCk_pos k) (by simp)
  refine ⟨C, hC_pos, fun δ hδ0 hδ1 => ?_⟩
  choose Dk hDk_pos hDk_bound hGk_ex using fun k => hCk_ex k δ hδ0 hδ1
  choose Gk hGk_povm hGk_univ using hGk_ex
  let Idx : Type := Σ k : Fin (d + 1), Fin (Dk k)
  let D : ℕ := Fintype.card Idx
  have hD_eq : D = ∑ k : Fin (d + 1), Dk k := by simp [D, Idx]
  have hD_pos : 1 ≤ D := by
    rw [hD_eq]
    calc 1 ≤ Dk 0 := hDk_pos 0
      _ ≤ ∑ k : Fin (d + 1), Dk k := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 0)
  have hD_bound : (D : ℝ) * δ ^ (d ^ 2 / 4) ≤ C := by
    rw [hD_eq, Nat.cast_sum, sum_mul]
    refine sum_le_sum fun k _ => ?_
    have hk_le : k.val ≤ d := Nat.le_of_lt_succ k.isLt
    have hpow_le : δ ^ (d ^ 2 / 4) ≤ (Real.sqrt δ) ^ paramDim d ![k.val, d - k.val] := by
      rw [paramDim_binary d k.val hk_le, mul_assoc, pow_mul, Real.sq_sqrt hδ0.le]
      exact pow_le_pow_of_le_one hδ0.le hδ1 (binary_exponent_le d k.val hk_le)
    calc (Dk k : ℝ) * δ ^ (d ^ 2 / 4)
        ≤ (Dk k : ℝ) * (Real.sqrt δ) ^ paramDim d ![k.val, d - k.val] :=
          mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      _ ≤ Ck k := hDk_bound k
  let eD : Fin D ≃ Idx := (Fintype.equivFin Idx).symm
  -- Direct-sum POVM G = ⊕_k Gk k using clean sigmaEntry helper
  let G : Fin 2 → Mat (Fin d × Fin D) := fun j =>
    Matrix.of fun x y =>
      sigmaEntry (fun k (u v : Fin d × Fin (Dk k)) => Gk k j u v)
        (liftPair x.1 (eD x.2)) (liftPair y.1 (eD y.2))
  have hG_povm : IsPOVM G := by
    constructor
    · intro j
      constructor
      · change (G j)ᴴ = G j
        ext ⟨a, p⟩ ⟨b, q⟩
        simp only [G, conjTranspose_apply, of_apply]
        exact star_sigmaEntry (fun k (u v : Fin d × Fin (Dk k)) => Gk k j u v)
          (fun k u v => by
            simpa [conjTranspose_apply] using congrFun (congrFun ((hGk_povm k).1 j).isHermitian.eq u) v)
          (liftPair a (eD p)) (liftPair b (eD q))
      · intro v
        let vk (k : Fin (d + 1)) : Fin d × Fin (Dk k) → ℂ := fun z => v (z.1, eD.symm ⟨k, z.2⟩)
        have hquad : star v ⬝ᵥ (G j).mulVec v =
            ∑ k : Fin (d + 1), star (vk k) ⬝ᵥ (Gk k j).mulVec (vk k) := by
          simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type]
          rw [sum_comm, ← Equiv.sum_comp eD.symm, Fintype.sum_sigma]
          refine sum_congr rfl fun k _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun a _ => sum_congr rfl fun ip _ => ?_
          congr 1
          rw [sum_comm, ← Equiv.sum_comp eD.symm, Fintype.sum_sigma, sum_eq_single k]
          · rw [sum_comm]
            refine sum_congr rfl fun b _ => sum_congr rfl fun iq _ => ?_
            simp only [G, of_apply, Equiv.apply_symm_apply, liftPair_mk, sigmaEntry_same, vk]
          · intro k' _ hk'
            refine sum_eq_zero fun iq _ => sum_eq_zero fun b _ => ?_
            simp only [G, of_apply, Equiv.apply_symm_apply, liftPair_mk, sigmaEntry_ne _ (Ne.symm hk'), zero_mul]
          · simp
        rw [hquad]
        exact Finset.sum_nonneg fun k _ => ((hGk_povm k).1 j).2 (vk k)
    · ext ⟨a, p⟩ ⟨b, q⟩
      simp only [Matrix.sum_apply, G, of_apply, one_apply]
      rcases hp : eD p with ⟨k, ip⟩
      rcases hq : eD q with ⟨k', iq⟩
      by_cases h : k = k'
      · subst h
        have hEq : (∑ j : Fin 2, sigmaEntry (fun k₀ (u v : Fin d × Fin (Dk k₀)) => Gk k₀ j u v)
              (liftPair a ⟨k, ip⟩) (liftPair b ⟨k, iq⟩)) =
            ∑ j : Fin 2, Gk k j (a, ip) (b, iq) := by
          refine sum_congr rfl fun j _ => ?_
          simp only [liftPair_mk, sigmaEntry_same]
        have hsum := congrFun (congrFun (hGk_povm k).2 (a, ip)) (b, iq)
        simp only [Matrix.sum_apply, one_apply] at hsum
        rw [hEq, hsum]
        have hpq : p = q ↔ ip = iq := by
          constructor
          · intro heq; subst heq; rw [hp] at hq; exact eq_of_heq (Sigma.mk.inj_iff.mp hq).2
          · intro heq; subst heq; exact eD.injective (hp.trans hq.symm)
        by_cases h1 : a = b ∧ ip = iq
        · rw [if_pos (Prod.ext h1.1 h1.2), if_pos (Prod.ext h1.1 (hpq.mpr h1.2))]
        · have hne1 : (a, ip) ≠ (b, iq) := fun heq => h1 ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
          have hne2 : (a, p) ≠ (b, q) := fun heq => h1 ⟨congrArg Prod.fst heq, hpq.mp (congrArg Prod.snd heq)⟩
          rw [if_neg hne1, if_neg hne2]
      · have hpq : p ≠ q := fun heq => h (by rw [heq] at hp; exact (Sigma.mk.inj_iff.mp (hp.symm.trans hq)).1)
        have hne : (a, p) ≠ (b, q) := fun heq => hpq (congrArg Prod.snd heq)
        rw [if_neg hne]
        refine sum_eq_zero fun j _ => ?_
        simp only [liftPair_mk, sigmaEntry_ne _ h]
  refine ⟨D, hD_pos, hD_bound, G, hG_povm, fun M hM => ?_⟩
  obtain ⟨w, P, hw_nn, hw_sum, hP_proj, hM_eq⟩ := binary_povm_convex_proj hM
  choose σk hσk_cl hσk_err using fun k => hGk_univ k (P k) (hP_proj k)
  have hσk_state : ∀ k, IsState (σk k) := fun k => (hσk_cl k).1
  -- Block-diagonal program state σ = ⊕_k (w k • σk k)
  let σ : Mat (Fin D) := Matrix.of fun p q =>
    sigmaEntry (fun k ip iq => (w k : ℂ) * σk k ip iq) (eD p) (eD q)
  have hσ_state : IsState σ := by
    refine ⟨⟨?_, fun v => ?_⟩, ?_⟩
    · change σᴴ = σ
      ext p q
      simp only [σ, conjTranspose_apply, of_apply]
      exact star_sigmaEntry (fun k ip iq => (w k : ℂ) * σk k ip iq)
        (fun k ip iq => by
          have hH := congrFun (congrFun (hσk_state k).1.isHermitian.eq ip) iq
          simp only [conjTranspose_apply] at hH
          simp [star_mul', hH]) (eD p) (eD q)
    · let vk (k : Fin (d + 1)) : Fin (Dk k) → ℂ := fun ip => v (eD.symm ⟨k, ip⟩)
      have hquad : star v ⬝ᵥ σ.mulVec v =
          ∑ k : Fin (d + 1), (w k : ℂ) * (star (vk k) ⬝ᵥ (σk k).mulVec (vk k)) := by
        simp only [dotProduct, mulVec, Pi.star_apply]
        rw [← Equiv.sum_comp eD.symm, Fintype.sum_sigma]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun ip _ => ?_
        rw [← Equiv.sum_comp eD.symm, Fintype.sum_sigma, sum_eq_single k]
        · rw [mul_sum, mul_sum, mul_sum]
          refine sum_congr rfl fun iq _ => ?_
          simp only [σ, of_apply, Equiv.apply_symm_apply, sigmaEntry_same, vk]; ring
        · intro k' _ hk'
          exact sum_eq_zero fun iq _ => by
            simp only [σ, of_apply, Equiv.apply_symm_apply, sigmaEntry_ne _ (Ne.symm hk'), zero_mul]
        · simp
      rw [hquad]
      refine Finset.sum_nonneg fun k _ => ?_
      have h1 : (0 : ℂ) ≤ (w k : ℂ) := by rw [Complex.nonneg_iff]; simp [hw_nn k]
      exact mul_nonneg h1 ((hσk_state k).1.2 (vk k))
    · simp only [trace, diag_apply, σ, of_apply]
      rw [← Equiv.sum_comp eD.symm, Fintype.sum_sigma]
      have hinner : ∀ k : Fin (d + 1),
          (∑ ip : Fin (Dk k), sigmaEntry (fun k₀ i₁ i₂ => (w k₀ : ℂ) * σk k₀ i₁ i₂)
            (eD (eD.symm ⟨k, ip⟩)) (eD (eD.symm ⟨k, ip⟩))) = (w k : ℂ) := fun k => by
        simp only [Equiv.apply_symm_apply, sigmaEntry_same, ← mul_sum]
        have htr : ∑ ip : Fin (Dk k), σk k ip ip = 1 := (hσk_state k).2
        rw [htr, mul_one]
      simp_rw [hinner]
      rw [← Complex.ofReal_sum, hw_sum, Complex.ofReal_one]
  -- σ is diagonal: distinct blocks vanish by construction, and each block is classical
  have hσ_diag : ∀ p p' : Fin D, p ≠ p' → σ p p' = 0 := by
    intro p p' hpp
    simp only [σ, of_apply]
    rcases hp : eD p with ⟨k, ip⟩
    rcases hq : eD p' with ⟨k', iq⟩
    by_cases h : k = k'
    · subst h
      have hne : ip ≠ iq := fun heq => hpp (eD.injective (by rw [hp, hq, heq]))
      have hz : σk k ip iq = 0 := (hσk_cl k).2 ip iq hne
      simp only [sigmaEntry_same, hz, mul_zero]
    · exact sigmaEntry_ne (fun k ip iq => (w k : ℂ) * σk k ip iq) h ip iq
  refine ⟨σ, ⟨hσ_state, hσ_diag⟩, fun ρ hρ => ?_⟩
  -- inducedEffect (G j) σ = ∑ k, w k • inducedEffect (Gk k j) (σk k)
  have hind : ∀ j : Fin 2, inducedEffect (G j) σ =
      ∑ k : Fin (d + 1), (w k : ℂ) • inducedEffect (Gk k j) (σk k) := fun j => by
    ext a b
    simp only [inducedEffect, Matrix.sum_apply, smul_apply, smul_eq_mul, of_apply]
    rw [← Equiv.sum_comp eD.symm, Fintype.sum_sigma]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun ip _ => ?_
    rw [← Equiv.sum_comp eD.symm, Fintype.sum_sigma, sum_eq_single k]
    · rw [mul_sum]
      refine sum_congr rfl fun iq _ => ?_
      simp only [G, σ, of_apply, Equiv.apply_symm_apply, liftPair_mk, sigmaEntry_same]
      ring
    · intro k' _ hk'
      refine sum_eq_zero fun iq _ => ?_
      simp only [G, of_apply, Equiv.apply_symm_apply, liftPair_mk, sigmaEntry_ne _ (Ne.symm hk'), zero_mul]
    · simp
  -- Convexity of TV distance
  unfold tvDist
  have hdiff : ∀ j : Fin 2,
      ((G j * (ρ ⊗ₖ σ)).trace).re - ((M j * ρ).trace).re =
        ∑ k : Fin (d + 1), w k * (((Gk k j * (ρ ⊗ₖ σk k)).trace).re - ((P k j * ρ).trace).re) := by
    intro j
    rw [trace_mul_kron, hind j, hM_eq j, sum_mul, sum_mul, Matrix.trace_sum, Matrix.trace_sum,
      Complex.re_sum, Complex.re_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [trace_mul_kron]
    simp only [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  calc (1 / 2 : ℝ) * ∑ j : Fin 2, |((G j * (ρ ⊗ₖ σ)).trace).re - ((M j * ρ).trace).re|
      = (1 / 2 : ℝ) * ∑ j : Fin 2,
          |∑ k : Fin (d + 1), w k * (((Gk k j * (ρ ⊗ₖ σk k)).trace).re - ((P k j * ρ).trace).re)| := by
        congr 1; exact sum_congr rfl fun j _ => by rw [hdiff j]
    _ ≤ (1 / 2 : ℝ) * ∑ j : Fin 2,
          ∑ k : Fin (d + 1), w k * |((Gk k j * (ρ ⊗ₖ σk k)).trace).re - ((P k j * ρ).trace).re| := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (by norm_num)
        calc |∑ k : Fin (d + 1), w k * (((Gk k j * (ρ ⊗ₖ σk k)).trace).re - ((P k j * ρ).trace).re)|
            ≤ ∑ k : Fin (d + 1), |w k * (((Gk k j * (ρ ⊗ₖ σk k)).trace).re - ((P k j * ρ).trace).re)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin (d + 1), w k * |((Gk k j * (ρ ⊗ₖ σk k)).trace).re - ((P k j * ρ).trace).re| :=
              sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (hw_nn k)]
    _ = ∑ k : Fin (d + 1), w k *
          tvDist (fun j => ((Gk k j * (ρ ⊗ₖ σk k)).trace).re) (fun j => ((P k j * ρ).trace).re) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        unfold tvDist
        rw [← mul_sum]; ring
    _ ≤ ∑ k : Fin (d + 1), w k * δ :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hσk_err k ρ hρ) (hw_nn k)
    _ = δ := by rw [← sum_mul, hw_sum, one_mul]

/-- **Universal Upper Bound for ALL Binary POVMs**:
there exists `C > 0` (depending only on `d`) such that for every `0 < δ ≤ 1`,
there is a universal binary-POVM processor of program dimension `D` with
`D * δ^{⌊d²/4⌋} ≤ C`. -/
theorem binary_povm_upper_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ D : ℕ, 1 ≤ D ∧
          (D : ℝ) * δ ^ (d ^ 2 / 4) ≤ C ∧
          IsUniversalBinaryPOVM d D δ := by
  obtain ⟨C, hC, hub⟩ := binary_povm_classical_upper_bound d
  refine ⟨C, hC, fun δ hδ0 hδ1 => ?_⟩
  obtain ⟨D, hD, hDC, hcl⟩ := hub δ hδ0 hδ1
  exact ⟨D, hD, hDC, hcl.toUniversal⟩

/-- **Universal Lower Bound for ALL Binary POVMs**:
for `d ≥ 2`, there exist `c > 0`, `δ₀ > 0` (depending only on `d`) such that every
universal binary-POVM processor at error `0 < δ ≤ δ₀` satisfies `c ≤ D * δ^{⌊d²/4⌋}`. -/
theorem binary_povm_lower_bound (d : ℕ) (_hd : 2 ≤ d) :
    ∃ (c δ₀ : ℝ), 0 < c ∧ 0 < δ₀ ∧
      ∀ (D : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₀ →
        IsUniversalBinaryPOVM d D δ →
        c ≤ (D : ℝ) * δ ^ (d ^ 2 / 4) := by
  let r : Fin 2 → ℕ := ![d / 2, d - d / 2]
  have hsum : ∑ j : Fin 2, r j = d := by rw [Fin.sum_univ_two]; simp [r]; omega
  have hq_eq : paramDim d r = 2 * (d ^ 2 / 4) := by
    rw [paramDim_binary d (d / 2) (by omega), mul_assoc, binary_exponent_attained]
  obtain ⟨c, δ₀, hc, hδ₀, hlb⟩ := universal_lower_bound r hsum
  refine ⟨c, δ₀, hc, hδ₀, fun D δ hδ0 hδle huniv => ?_⟩
  obtain ⟨G, hG_povm, hG_univ⟩ := huniv
  have hproj_univ : IsUniversalProgram d D r δ :=
    ⟨G, hG_povm, fun P hP => hG_univ P (isProjMeas_isPOVM hP)⟩
  have h := hlb D δ hδ0 hδle hproj_univ
  rwa [hq_eq, pow_mul, Real.sq_sqrt hδ0.le] at h

end ProgMeas
