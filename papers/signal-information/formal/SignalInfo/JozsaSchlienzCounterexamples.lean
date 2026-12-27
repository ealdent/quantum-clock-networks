import SignalInfo.VonNeumann

/-!
# Refutation of the Jozsa–Schlienz (1999) p. 10 Conjecture & §5 Capacity-Increase Theorem

We formalize three definitive results on pure-state ensemble deformations from
Jozsa & Schlienz (1999, quant-ph/9911009, pp. 10–11):

1. **D1 Counterexample (`jozsa_schlienz_D1_impossible`)**: For three equiprobable pure states
   with all pairwise inner products `+1/4` (spectrum `(1/2, 1/4, 1/4)`), NO deformation
   increasing all pairwise overlap magnitudes (`|⟨ϕᵢ|ϕⱼ⟩| ≥ 1/4`) can strictly increase
   von Neumann entropy. Proved directly via `dual_certificate` with `K = log G⁺`.

2. **D2 Counterexample (`jozsa_schlienz_D2_impossible`)**: For three equiprobable pure states
   with all pairwise inner products `-1/4` (spectrum `(1/6, 5/12, 5/12)`), NO deformation
   decreasing all pairwise overlap magnitudes (`|⟨ϕᵢ|ϕⱼ⟩| ≤ 1/4`) can strictly decrease
   von Neumann entropy. Proved directly via `negative_offdiag_min_entropy`.

3. **Strict Capacity Increase (`jozsa_schlienz_capacity_increase`)**: Deforming the three
   planar Mercedes-Benz pure states (pairwise overlaps `-1/2`, exact classical capacity `log 2`)
   to three pure states with pairwise overlaps `+5/8` strictly increases every pairwise overlap
   magnitude (`1/2 < 5/8`) AND strictly increases the classical Holevo capacity (over ALL
   input probability distributions `p`) by `(1/4) log (32/27) > 0` nats, with exact deformed
   capacity `log 2 + (1/4) log (32/27)` attained at the uniform prior.
-/

noncomputable section
open Matrix Finset Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator

namespace SignalInfo

/-- Equiangular `3 × 3` real symmetric matrix with diagonal `a` and off-diagonal `b`. -/
def equi3 (a b : ℝ) : RMat (Fin 3) :=
  !![a, b, b;
     b, a, b;
     b, b, a]

/-- Explicit orthogonal eigenvector matrix diagonalizing every `equi3 a b`:
columns are `(1,1,1)/√3`, `(1,-1,0)/√2`, `(1,1,-2)/√6`. -/
def equiU3 : RMat (Fin 3) :=
  !![1 / Real.sqrt 3,  1 / Real.sqrt 2,  1 / Real.sqrt 6;
     1 / Real.sqrt 3, -1 / Real.sqrt 2,  1 / Real.sqrt 6;
     1 / Real.sqrt 3,                0, -2 / Real.sqrt 6]

/-- Eigenvalues of `equi3 a b`: `a + 2b`, `a - b`, `a - b`. -/
def equi3Eig (a b : ℝ) : Fin 3 → ℝ :=
  ![a + 2 * b, a - b, a - b]

private theorem sq_inv_sqrt (c : ℝ) (hc : 0 < c) : (1 / Real.sqrt c) * (1 / Real.sqrt c) = 1 / c := by
  rw [one_div_mul_one_div, Real.mul_self_sqrt hc.le]

private theorem equiU3_orth_left : equiU3ᴴ * equiU3 = 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [equiU3, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hs2, hs3, hs6] <;>
    nlinarith [h2, h3, h6]

private theorem equiU3_orth_right : equiU3 * equiU3ᴴ = 1 :=
  mul_eq_one_comm.mp equiU3_orth_left

theorem equi3_diag (a b : ℝ) :
    equi3 a b = equiU3 * diagonal (equi3Eig a b) * equiU3ᴴ := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [mul_diagonal, conjTranspose_apply, star_trivial]
  fin_cases i <;> fin_cases j <;>
    simp [equi3, equiU3, equi3Eig, Fin.sum_univ_three] <;>
    field_simp [hs2, hs3, hs6] <;>
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] <;>
    ring

theorem equi3_isHermitian (a b : ℝ) : (equi3 a b).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [equi3, conjTranspose_apply]

theorem equi3_posSemidef {a b : ℝ} (h1 : 0 ≤ a + 2 * b) (h2 : 0 ≤ a - b) :
    (equi3 a b).PosSemidef := by
  refine ⟨equi3_isHermitian a b, fun x => ?_⟩
  rw [equi3_diag a b]
  let y : Fin 3 → ℝ := equiU3ᴴ.mulVec x
  have hquad : star x ⬝ᵥ (equiU3 * diagonal (equi3Eig a b) * equiU3ᴴ).mulVec x =
      ∑ i : Fin 3, equi3Eig a b i * (y i) ^ 2 := by
    have hmul : (equiU3 * diagonal (equi3Eig a b) * equiU3ᴴ).mulVec x =
        equiU3.mulVec ((diagonal (equi3Eig a b)).mulVec y) := by
      simp [y, mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, dotProduct_mulVec]
    have hy : star x ᵥ* equiU3 = y := by
      ext i
      simp only [y, mulVec, vecMul, dotProduct, conjTranspose_apply, star_trivial]
      exact sum_congr rfl fun j _ => mul_comm _ _
    rw [hy]
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  rw [hquad]
  refine sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
  fin_cases i <;> simp [equi3Eig, h1, h2]

private theorem toComplex_equiU3_left : (toComplex equiU3)ᴴ * toComplex equiU3 = 1 := by
  have h1 : (toComplex equiU3)ᴴ = toComplex equiU3ᴴ := by
    ext i j; simp [toComplex, conjTranspose_apply]
  have h2 : toComplex (equiU3ᴴ * equiU3) = toComplex equiU3ᴴ * toComplex equiU3 := by
    ext i j; simp [toComplex, Matrix.mul_apply]
  rw [h1, ← h2, equiU3_orth_left]
  ext i j
  by_cases h : i = j
  · subst h; simp [toComplex]
  · simp [toComplex, h]

private theorem toComplex_equiU3_right : toComplex equiU3 * (toComplex equiU3)ᴴ = 1 :=
  mul_eq_one_comm.mp toComplex_equiU3_left

theorem toComplex_equi3_diag (a b : ℝ) :
    toComplex (equi3 a b) =
      toComplex equiU3 * diagonal (fun i => (equi3Eig a b i : ℂ)) * (toComplex equiU3)ᴴ := by
  have h1 : (toComplex equiU3)ᴴ = toComplex equiU3ᴴ := by
    ext i j; simp [toComplex, conjTranspose_apply]
  have h2 : diagonal (fun i => (equi3Eig a b i : ℂ)) = toComplex (diagonal (equi3Eig a b)) := by
    ext i j; by_cases h : i = j <;> simp [toComplex, h]
  have hm : ∀ X Y : RMat (Fin 3), toComplex (X * Y) = toComplex X * toComplex Y := fun X Y => by
    ext i j; simp [toComplex, Matrix.mul_apply]
  rw [h1, h2, ← hm, ← hm, ← equi3_diag a b]

theorem vNEntropy_equi3 {a b : ℝ} (h1 : 0 ≤ a + 2 * b) (h2 : 0 ≤ a - b) :
    vNEntropy (toComplex_posSemidef (equi3_posSemidef h1 h2)).isHermitian =
      -((a + 2 * b) * Real.log (a + 2 * b) + 2 * ((a - b) * Real.log (a - b))) := by
  rw [vNEntropy_eq_of_unitary_diag _ (toComplex equiU3) toComplex_equiU3_left
    toComplex_equiU3_right (equi3Eig a b) (toComplex_equi3_diag a b)]
  simp [Fin.sum_univ_three, equi3Eig]
  ring

/-- Trace of `exp ℝ (equi3 a b)` equals `exp (a + 2b) + 2 * exp (a - b)`. -/
theorem trace_exp_equi3 (a b : ℝ) :
    (NormedSpace.exp ℝ (equi3 a b)).trace = Real.exp (a + 2 * b) + 2 * Real.exp (a - b) := by
  let K := equi3 a b
  let D : RMat (Fin 3) := diagonal (equi3Eig a b)
  have hpow : ∀ m : ℕ, K ^ m = equiU3 * D ^ m * equiU3ᴴ := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, mul_one]; exact equiU3_orth_right.symm
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      conv_lhs => rw [show K = equiU3 * D * equiU3ᴴ from equi3_diag a b]
      calc (equiU3 * D ^ m * equiU3ᴴ) * (equiU3 * D * equiU3ᴴ)
          = equiU3 * D ^ m * (equiU3ᴴ * equiU3) * D * equiU3ᴴ := by simp only [Matrix.mul_assoc]
        _ = equiU3 * (D ^ m * D) * equiU3ᴴ := by rw [equiU3_orth_left, mul_one]; simp only [Matrix.mul_assoc]
  have hpowD : ∀ m : ℕ, D ^ m = diagonal (fun i => (equi3Eig a b i) ^ m) := by
    intro m
    induction m with
    | zero => ext x y; by_cases h : x = y <;> simp [h]
    | succ m ih => rw [pow_succ, ih, diagonal_mul_diagonal]; rfl
  have hhas : HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • K ^ m).trace)
      (NormedSpace.exp ℝ K).trace := by
    have hc : Continuous (Matrix.trace : RMat (Fin 3) → ℝ) := by
      change Continuous (fun A : RMat (Fin 3) => ∑ i : Fin 3, A i i)
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    let trHom : RMat (Fin 3) →+ ℝ :=
      { toFun := Matrix.trace, map_zero' := trace_zero (Fin 3) ℝ, map_add' := trace_add }
    exact (NormedSpace.exp_series_hasSum_exp' K (𝕂 := ℝ)).map trHom hc
  have hterm : ∀ m : ℕ, ((m.factorial : ℝ)⁻¹ • K ^ m).trace =
      ∑ i : Fin 3, (m.factorial : ℝ)⁻¹ * (equi3Eig a b i) ^ m := fun m => by
    rw [trace_smul, hpow m, trace_mul_cycle, equiU3_orth_left, one_mul, hpowD m, trace_diagonal,
      smul_eq_mul, mul_sum]
  simp_rw [hterm] at hhas
  have hhas2 : HasSum (fun m : ℕ => ∑ i : Fin 3, (m.factorial : ℝ)⁻¹ * (equi3Eig a b i) ^ m)
      (∑ i : Fin 3, Real.exp (equi3Eig a b i)) := by
    refine hasSum_sum fun i _ => ?_
    have h1 := NormedSpace.exp_series_hasSum_exp' (equi3Eig a b i) (𝕂 := ℝ)
    rw [← Real.exp_eq_exp_ℝ] at h1
    simpa [smul_eq_mul] using h1
  rw [hhas.unique hhas2]
  simp [Fin.sum_univ_three, equi3Eig]
  ring

/-! ### 1. D1 Counterexample (`+1/4` overlaps, spectrum `(1/2, 1/4, 1/4)`) -/

/-- Weighted Gram matrix for 3 equiprobable pure states with inner products `+1/4`. -/
def jozsaD1Gram : RMat (Fin 3) := equi3 (1 / 3) (1 / 12)

theorem jozsaD1Gram_posSemidef : jozsaD1Gram.PosSemidef :=
  equi3_posSemidef (by norm_num) (by norm_num)

theorem jozsaD1Gram_entropy :
    vNEntropy (toComplex_posSemidef jozsaD1Gram_posSemidef).isHermitian = (3 / 2) * Real.log 2 := by
  rw [vNEntropy_equi3 (by norm_num) (by norm_num)]
  have h1 : (1 / 3 : ℝ) + 2 * (1 / 12) = 1 / 2 := by norm_num
  have h2 : (1 / 3 : ℝ) - 1 / 12 = 1 / 4 := by norm_num
  rw [h1, h2, one_div, one_div, Real.log_inv, Real.log_inv,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast; ring

/-- **Refutation of Jozsa–Schlienz p. 10 Conjecture (D1 impossible)**:
For the 3-state uniform ensemble with overlaps `+1/4` (Gram matrix `jozsaD1Gram`,
entropy `(3/2) log 2`), EVERY complex PSD density matrix `Γ` with uniform diagonal `1/3`
and off-diagonal magnitudes `‖Γ i j‖ ≥ 1/12` (i.e., `|⟨ϕᵢ|ϕⱼ⟩| ≥ 1/4`) satisfies
`vNEntropy Γ ≤ vNEntropy jozsaD1Gram`. Hence no D1 deformation exists. -/
theorem jozsa_schlienz_D1_impossible {Γ : CMat (Fin 3)}
    (hΓ_psd : Γ.PosSemidef) (hΓ_diag : ∀ i, Γ i i = (1 / 3 : ℂ))
    (hΓ_off : ∀ i j, i ≠ j → (1 / 12 : ℝ) ≤ ‖Γ i j‖) :
    vNEntropy hΓ_psd.isHermitian ≤
      vNEntropy (toComplex_posSemidef jozsaD1Gram_posSemidef).isHermitian := by
  have hΓ_tr : Γ.trace = 1 := by
    simp [Matrix.trace, hΓ_diag]
  -- Dual witness K = log (jozsaD1Gram) = equi3 (-5/3 log 2) (+1/3 log 2)
  let K : RMat (Fin 3) := equi3 (-(5 / 3) * Real.log 2) ((1 / 3) * Real.log 2)
  have hK_sym : K.IsHermitian := equi3_isHermitian _ _
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK_off : ∀ i j, i ≠ j → 0 ≤ K i j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [K, equi3]
  have hcert := dual_certificate hΓ_psd hΓ_tr K hK_sym hK_off (fun _ _ => 1 / 12) hΓ_off
  have htrK : (NormedSpace.exp ℝ K).trace = 1 := by
    rw [trace_exp_equi3]
    have h1 : -(5 / 3) * Real.log 2 + 2 * ((1 / 3) * Real.log 2) = Real.log (1 / 2) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]; ring
    have h2 : -(5 / 3) * Real.log 2 - (1 / 3) * Real.log 2 = Real.log (1 / 4) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [h1, h2, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  have hdiag_sum : ∑ i : Fin 3, (Γ i i).re * K i i = -(5 / 3) * Real.log 2 := by
    simp [Fin.sum_univ_three, hΓ_diag, K, equi3]
    ring
  have hoff_sum : ∑ i : Fin 3, ∑ j : Fin 3, (if i ≠ j then K i j * (1 / 12 : ℝ) else 0) =
      (1 / 6) * Real.log 2 := by
    simp [Fin.sum_univ_three, K, equi3]
    ring
  rw [htrK, Real.log_one, hdiag_sum, hoff_sum] at hcert
  rw [jozsaD1Gram_entropy]
  linarith

/-! ### 2. D2 Counterexample (`-1/4` overlaps, spectrum `(1/6, 5/12, 5/12)`) -/

/-- Weighted Gram matrix for 3 equiprobable pure states with inner products `-1/4`. -/
def jozsaD2Gram : RMat (Fin 3) := equi3 (1 / 3) (-(1 / 12))

theorem jozsaD2Gram_posSemidef : jozsaD2Gram.PosSemidef :=
  equi3_posSemidef (by norm_num) (by norm_num)

/-- **Refutation of Jozsa–Schlienz p. 10 Conjecture (D2 impossible)**:
For the 3-state uniform ensemble with overlaps `-1/4` (Gram matrix `jozsaD2Gram`,
spectrum `(1/6, 5/12, 5/12)`), EVERY complex PSD density matrix `H` with uniform diagonal `1/3`
and off-diagonal magnitudes `‖H i j‖ ≤ 1/12` (i.e., `|⟨ϕᵢ|ϕⱼ⟩| ≤ 1/4`) satisfies
`vNEntropy jozsaD2Gram ≤ vNEntropy H`. Hence no D2 deformation exists. -/
theorem jozsa_schlienz_D2_impossible {H : CMat (Fin 3)}
    (hH_psd : H.PosSemidef) (hH_diag : ∀ i, H i i = (1 / 3 : ℂ))
    (hH_off : ∀ i j, i ≠ j → ‖H i j‖ ≤ 1 / 12) :
    vNEntropy (toComplex_posSemidef jozsaD2Gram_posSemidef).isHermitian ≤
      vNEntropy hH_psd.isHermitian := by
  have hG_tr : jozsaD2Gram.trace = 1 := by
    simp [jozsaD2Gram, equi3, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    norm_num
  have hH_tr : H.trace = 1 := by
    simp [Matrix.trace, hH_diag]
  refine negative_offdiag_min_entropy jozsaD2Gram_posSemidef hG_tr hH_psd hH_tr ?_ ?_
  · intro i
    have hgi : jozsaD2Gram i i = 1 / 3 := by fin_cases i <;> simp [jozsaD2Gram, equi3]
    rw [hH_diag i, hgi]; push_cast; rfl
  · intro i j hij
    have hgij : jozsaD2Gram i j = -(1 / 12) := by
      fin_cases i <;> fin_cases j <;> simp_all [jozsaD2Gram, equi3]
    rw [hgij, neg_neg]
    exact hH_off i j hij

/-! ### 3. Strict Classical Capacity Increase under Overlap-Increasing Deformation (§5) -/

/-- Original 3-state ensemble in `ℂ²`: Mercedes-Benz unit vectors with all pairwise
inner products `-1/2`. -/
def mbStates : Fin 3 → Fin 2 → ℂ :=
  ![![1, 0],
    ![-(1 / 2 : ℂ), (Real.sqrt 3 / 2 : ℝ)],
    ![-(1 / 2 : ℂ), (-(Real.sqrt 3 / 2) : ℝ)]]

theorem mbStates_unit (i : Fin 3) : ∑ k : Fin 2, ‖mbStates i k‖ ^ 2 = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;>
    simp [mbStates, Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 3)] <;>
    norm_num <;>
    nlinarith [h3]

theorem mbStates_overlap {i j : Fin 3} (hij : i ≠ j) :
    ∑ k : Fin 2, star (mbStates i k) * mbStates j k = -(1 / 2 : ℂ) := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  fin_cases i <;> fin_cases j <;>
    simp_all [mbStates, Fin.sum_univ_two, map_ofNat] <;>
    (ring_nf; rw [h3]; norm_num)

/-- Average state `ρ̄(p) = ∑ pᵢ |ψᵢ⟩⟨ψᵢ|` for any prior `p` and any family of pure states `ψ`. -/
def avgState {n d : Type*} [Fintype n] (p : n → ℝ) (ψ : n → d → ℂ) : CMat d :=
  ∑ i : n, (p i : ℂ) • Matrix.of (fun a b => ψ i a * star (ψ i b))

theorem avgState_posSemidef {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    {p : n → ℝ} (hp : ∀ i, 0 ≤ p i) (ψ : n → d → ℂ) :
    (avgState p ψ).PosSemidef := by
  -- Express avgState p ψ = M * Mᴴ where M a i = √(p i) * ψ i a
  let M : Matrix d n ℂ := Matrix.of fun a i => ((Real.sqrt (p i) : ℝ) : ℂ) * ψ i a
  have heq : avgState p ψ = M * Mᴴ := by
    ext a b
    simp only [avgState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
      Matrix.mul_apply, conjTranspose_apply, M]
    refine sum_congr rfl fun i _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p i) : ℝ) : ℂ) = (p i : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp i)]
    calc (p i : ℂ) * (ψ i a * (starRingEnd ℂ) (ψ i b))
        = (((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p i) : ℝ) : ℂ)) *
          (ψ i a * (starRingEnd ℂ) (ψ i b)) := by rw [hsq]
      _ = ((Real.sqrt (p i) : ℝ) : ℂ) * ψ i a *
          (((Real.sqrt (p i) : ℝ) : ℂ) * (starRingEnd ℂ) (ψ i b)) := by ring
  rw [heq]
  exact posSemidef_mul_conjTranspose_self' M

theorem avgState_trace {n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    {p : n → ℝ} (hp_sum : ∑ i, p i = 1) {ψ : n → d → ℂ}
    (hunit : ∀ i, ∑ k : d, ‖ψ i k‖ ^ 2 = 1) :
    (avgState p ψ).trace = 1 := by
  simp only [avgState, trace_sum, trace_smul, smul_eq_mul]
  have h1 : ∀ i : n, (Matrix.of (fun a b : d => ψ i a * star (ψ i b))).trace = 1 := fun i => by
    simp only [Matrix.trace, Matrix.diag, of_apply]
    have hsq : ∀ k : d, ψ i k * star (ψ i k) = ((‖ψ i k‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hsq, ← Complex.ofReal_sum, hunit i, Complex.ofReal_one]
  simp_rw [h1, mul_one, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]

/-- Every prior `p` on the 3 Mercedes-Benz states yields entropy `≤ log 2`, with equality
at the uniform prior `p = (1/3, 1/3, 1/3)`. Hence the exact capacity is `log 2`. -/
theorem mbStates_capacity_le {p : Fin 3 → ℝ} (hp : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    vNEntropy (avgState_posSemidef hp mbStates).isHermitian ≤ Real.log 2 := by
  have htr := avgState_trace hp_sum mbStates_unit
  have h0 : (0 : CMat (Fin 2)).IsHermitian := by ext i j; simp
  have hgibbs := matrix_gibbs_variational (avgState_posSemidef hp mbStates) htr h0
  have hexp0 : (NormedSpace.exp ℂ (0 : CMat (Fin 2))).trace.re = 2 := by
    rw [NormedSpace.exp_zero, Matrix.trace_one]
    simp [Fintype.card_fin]
  rw [mul_zero, trace_zero, Complex.zero_re, add_zero, hexp0] at hgibbs
  exact hgibbs

theorem mbStates_uniform_entropy :
    let p : Fin 3 → ℝ := fun _ => 1 / 3
    let hp : ∀ i, 0 ≤ p i := fun _ => by norm_num
    vNEntropy (avgState_posSemidef hp mbStates).isHermitian = Real.log 2 := by
  intro p hp
  have hρ : avgState p mbStates = (1 : CMat (Fin 2)) * diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ)) * (1 : CMat (Fin 2))ᴴ := by
    have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [avgState, p, mbStates, Fin.sum_univ_three, Matrix.mul_apply, map_ofNat] <;>
      (ring_nf; try (rw [h3]; norm_num))
  rw [vNEntropy_eq_of_unitary_diag _ 1 (by simp) (by simp) (fun _ => 1 / 2) hρ]
  simp

/-- Deformed 3-state ensemble in `ℂ³` with all pairwise inner products `+5/8`:
`ϕᵢ` are the columns of `diag(√(9/4), √(3/8), √(3/8)) * equiU3ᴴ`. -/
def defStates : Fin 3 → Fin 3 → ℂ :=
  fun i k => ((Real.sqrt (equi3Eig 1 (5 / 8) k) : ℝ) : ℂ) * (equiU3 i k : ℂ)

theorem defStates_gram (i j : Fin 3) :
    ∑ k : Fin 3, star (defStates i k) * defStates j k = (equi3 1 (5 / 8) i j : ℂ) := by
  have hpos : ∀ k : Fin 3, 0 ≤ equi3Eig 1 (5 / 8) k := fun k => by
    fin_cases k <;> simp [equi3Eig] <;> norm_num
  have h1 : ∀ k : Fin 3, star (defStates i k) * defStates j k =
      ((equiU3 i k * equi3Eig 1 (5 / 8) k * equiU3 j k : ℝ) : ℂ) := fun k => by
    simp only [defStates, star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    have hsq : (Real.sqrt (equi3Eig 1 (5 / 8) k) : ℂ) * Real.sqrt (equi3Eig 1 (5 / 8) k) =
        (equi3Eig 1 (5 / 8) k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpos k)]
    calc ((Real.sqrt (equi3Eig 1 (5 / 8) k) : ℝ) : ℂ) * (equiU3 i k : ℂ) *
          (((Real.sqrt (equi3Eig 1 (5 / 8) k) : ℝ) : ℂ) * (equiU3 j k : ℂ))
        = (equiU3 i k : ℂ) * (Real.sqrt (equi3Eig 1 (5 / 8) k) * Real.sqrt (equi3Eig 1 (5 / 8) k)) *
          equiU3 j k := by ring
      _ = (equiU3 i k : ℂ) * equi3Eig 1 (5 / 8) k * equiU3 j k := by rw [hsq]
  simp_rw [h1, ← Complex.ofReal_sum]
  congr 1
  have hd := congrFun (congrFun (equi3_diag 1 (5 / 8)) i) j
  rw [hd, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, conjTranspose_apply, star_trivial]

theorem defStates_unit (i : Fin 3) : ∑ k : Fin 3, ‖defStates i k‖ ^ 2 = 1 := by
  have h := congrArg Complex.re (defStates_gram i i)
  have hre : (∑ k : Fin 3, star (defStates i k) * defStates i k).re = ∑ k : Fin 3, ‖defStates i k‖ ^ 2 := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hd : equi3 1 (5 / 8) i i = 1 := by fin_cases i <;> simp [equi3]
  rw [hre, hd, Complex.ofReal_one, Complex.one_re] at h
  exact h

theorem defStates_overlap {i j : Fin 3} (hij : i ≠ j) :
    ∑ k : Fin 3, star (defStates i k) * defStates j k = (5 / 8 : ℂ) := by
  rw [defStates_gram i j]
  have hd : equi3 1 (5 / 8) i j = 5 / 8 := by
    fin_cases i <;> fin_cases j <;> simp_all [equi3]
  rw [hd]; push_cast; rfl

/-- Uniform average state of `defStates` is diagonal with eigenvalues `(3/4, 1/8, 1/8)`. -/
theorem defStates_uniform_avgState :
    avgState (fun _ : Fin 3 => (1 / 3 : ℝ)) defStates =
      diagonal (fun k : Fin 3 => ((equi3Eig (1 / 3) (5 / 24) k : ℝ) : ℂ)) := by
  have hnn : ∀ k : Fin 3, 0 ≤ equi3Eig 1 (5 / 8) k := fun k => by
    fin_cases k <;> simp [equi3Eig] <;> norm_num
  ext a b
  simp only [avgState, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, defStates,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  have hfactor : ∀ i : Fin 3,
      ((1 / 3 : ℝ) : ℂ) * (((Real.sqrt (equi3Eig 1 (5 / 8) a) : ℝ) : ℂ) * (equiU3 i a : ℂ) *
        (((Real.sqrt (equi3Eig 1 (5 / 8) b) : ℝ) : ℂ) * (equiU3 i b : ℂ))) =
      ((1 / 3 : ℝ) : ℂ) * ((Real.sqrt (equi3Eig 1 (5 / 8) a) : ℝ) : ℂ) *
        ((Real.sqrt (equi3Eig 1 (5 / 8) b) : ℝ) : ℂ) *
        ((equiU3 i a * equiU3 i b : ℝ) : ℂ) := fun i => by push_cast; ring
  simp_rw [hfactor, ← mul_sum, ← Complex.ofReal_sum]
  have horth : ∑ i : Fin 3, equiU3 i a * equiU3 i b = (1 : RMat (Fin 3)) a b := by
    have h := congrFun (congrFun equiU3_orth_left a) b
    simpa [Matrix.mul_apply, conjTranspose_apply] using h
  rw [horth]
  by_cases hab : a = b
  · subst hab
    simp only [one_apply_eq, diagonal_apply_eq, Complex.ofReal_one, mul_one]
    have hsq : ((Real.sqrt (equi3Eig 1 (5 / 8) a) : ℝ) : ℂ) *
        ((Real.sqrt (equi3Eig 1 (5 / 8) a) : ℝ) : ℂ) = (equi3Eig 1 (5 / 8) a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn a)]
    rw [mul_assoc, hsq, ← Complex.ofReal_mul]
    congr 1
    fin_cases a <;> simp [equi3Eig] <;> norm_num
  · simp [one_apply_ne hab, hab]

/-- Every prior `p` on `defStates` achieves entropy at most `log 2 + (1/4) log(32/27)`,
attained at the uniform prior! Proved directly via `matrix_gibbs_variational` with
`T = log (avgState unif defStates)` (which is diagonal!). -/
theorem defStates_capacity_exact :
    let Cdef : ℝ := Real.log 2 + (1 / 4) * Real.log (32 / 27)
    (∀ (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i), ∑ i, p i = 1 →
      vNEntropy (avgState_posSemidef hp defStates).isHermitian ≤ Cdef) ∧
    vNEntropy (avgState_posSemidef (fun _ : Fin 3 => by norm_num : ∀ _ : Fin 3, (0 : ℝ) ≤ 1 / 3)
      defStates).isHermitian = Cdef := by
  intro Cdef
  have hlam : ∀ k : Fin 3, equi3Eig (1 / 3) (5 / 24) k = ![3 / 4, 1 / 8, 1 / 8] k := fun k => by
    fin_cases k <;> simp [equi3Eig] <;> norm_num
  have hCdef_eq : -(∑ k : Fin 3, equi3Eig (1 / 3) (5 / 24) k * Real.log (equi3Eig (1 / 3) (5 / 24) k)) =
      Cdef := by
    simp_rw [hlam]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have h1 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    have h2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast; ring
    have h3 : Real.log (32 / 27) = 5 * Real.log 2 - 3 * Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num,
        show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow, Real.log_pow]
      push_cast; ring
    dsimp only [Cdef]
    simp [h1, h2, h3]; ring
  constructor
  · intro p hp hp_sum
    -- Use Gibbs variational inequality with diagonal T = diag(log(3/4), log(1/8), log(1/8))
    let lam : Fin 3 → ℝ := ![3 / 4, 1 / 8, 1 / 8]
    let T : CMat (Fin 3) := diagonal (fun k => ((Real.log (lam k) : ℝ) : ℂ))
    have hT : T.IsHermitian := by
      ext a b
      by_cases h : a = b
      · subst h; simp [T]
      · simp [T, conjTranspose_apply, h, Ne.symm h]
    have htr_exp : (NormedSpace.exp ℂ T).trace.re = 1 := by
      -- T is already diagonal, so exp T has trace ∑ exp (log (lam k)) = ∑ lam k = 1
      have hspec := trace_exp_hermitian hT
      have hTdiag : T = (1 : CMat (Fin 3)) * diagonal (fun k => ((Real.log (lam k) : ℝ) : ℂ)) * (1 : CMat (Fin 3))ᴴ := by
        simp [T]
      -- Compute directly via exp_series_hasSum_exp' on diagonal T
      have hpow : ∀ m : ℕ, T ^ m = diagonal (fun k => ((Real.log (lam k) : ℝ) : ℂ) ^ m) := by
        intro m; induction m with
        | zero => ext a b; by_cases h : a = b <;> simp [h]
        | succ m ih => rw [pow_succ, ih, diagonal_mul_diagonal]; rfl
      have hhas : HasSum (fun m : ℕ => ((m.factorial : ℂ)⁻¹ • T ^ m).trace)
          (NormedSpace.exp ℂ T).trace := by
        have hc : Continuous (Matrix.trace : CMat (Fin 3) → ℂ) := by
          change Continuous (fun A : CMat (Fin 3) => ∑ i : Fin 3, A i i)
          exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
        let trHom : CMat (Fin 3) →+ ℂ :=
          { toFun := Matrix.trace, map_zero' := trace_zero (Fin 3) ℂ, map_add' := trace_add }
        exact (NormedSpace.exp_series_hasSum_exp' T (𝕂 := ℂ)).map trHom hc
      have hterm : ∀ m : ℕ, ((m.factorial : ℂ)⁻¹ • T ^ m).trace =
          ∑ k : Fin 3, (m.factorial : ℂ)⁻¹ * ((Real.log (lam k) : ℝ) : ℂ) ^ m := fun m => by
        rw [trace_smul, hpow m, trace_diagonal, smul_eq_mul, mul_sum]
      simp_rw [hterm] at hhas
      have hhas2 : HasSum (fun m : ℕ => ∑ k : Fin 3, (m.factorial : ℂ)⁻¹ * ((Real.log (lam k) : ℝ) : ℂ) ^ m)
          (∑ k : Fin 3, ((Real.exp (Real.log (lam k)) : ℝ) : ℂ)) := by
        refine hasSum_sum fun k _ => ?_
        have h1 := NormedSpace.exp_series_hasSum_exp' ((Real.log (lam k) : ℝ) : ℂ) (𝕂 := ℂ)
        rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at h1
        simpa [smul_eq_mul] using h1
      rw [hhas.unique hhas2, Complex.re_sum]
      simp only [Complex.ofReal_re]
      have hexp : ∀ k : Fin 3, Real.exp (Real.log (lam k)) = lam k := fun k => by
        refine Real.exp_log ?_
        fin_cases k <;> simp [lam]
      simp_rw [hexp]
      simp [Fin.sum_univ_three, lam]
      norm_num
    -- For EVERY state i ∈ Fin 3, ⟨defStates i | T | defStates i⟩.re = -Cdef!
    have hdiag_const : ∀ i : Fin 3,
        (Matrix.of (fun a b => defStates i a * star (defStates i b)) * T).trace.re = -Cdef := by
      intro i
      have h1 : (Matrix.of (fun a b => defStates i a * star (defStates i b)) * T).trace.re =
          ∑ k : Fin 3, ‖defStates i k‖ ^ 2 * Real.log (lam k) := by
        simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [show T = diagonal (fun k => ((Real.log (lam k) : ℝ) : ℂ)) from rfl,
          mul_diagonal, of_apply]
        have hsq : defStates i k * star (defStates i k) = ((‖defStates i k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hsq, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h1]
      have hnorm : ∀ k : Fin 3, ‖defStates i k‖ ^ 2 = equi3Eig 1 (5 / 8) k * (equiU3 i k) ^ 2 := by
        intro k
        have hnn : 0 ≤ equi3Eig 1 (5 / 8) k := by fin_cases k <;> simp [equi3Eig] <;> norm_num
        simp only [defStates, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          Real.sq_sqrt hnn]
      simp_rw [hnorm]
      have hinvsq : ∀ c : ℝ, 0 ≤ c → (Real.sqrt c)⁻¹ ^ 2 = c⁻¹ := fun c hc => by
        rw [inv_pow, Real.sq_sqrt hc]
      have hsum_val : ∑ k : Fin 3, equi3Eig 1 (5 / 8) k * (equiU3 i k) ^ 2 * Real.log (lam k) =
          (3 / 4) * Real.log (3 / 4) + 2 * ((1 / 8) * Real.log (1 / 8)) := by
        fin_cases i
        · simp [Fin.sum_univ_three, equi3Eig, equiU3, lam]; ring
        · simp [Fin.sum_univ_three, equi3Eig, equiU3, lam]; ring_nf
          rw [hinvsq 2 (by norm_num)]; ring
        · simp [Fin.sum_univ_three, equi3Eig, equiU3, lam]; ring_nf
          rw [hinvsq 6 (by norm_num)]; ring
      rw [hsum_val, ← hCdef_eq]
      simp_rw [hlam]
      simp [Fin.sum_univ_three]
      ring
    have htr_prod : (avgState p defStates * T).trace.re = -Cdef := by
      simp only [avgState, sum_mul, trace_sum, smul_mul_assoc, trace_smul, smul_eq_mul,
        Complex.re_sum]
      have hterm : ∀ i : Fin 3,
          ((p i : ℂ) * (Matrix.of (fun a b => defStates i a * star (defStates i b)) * T).trace).re =
          p i * (-Cdef) := fun i => by
        rw [Complex.re_ofReal_mul, hdiag_const i]
      simp_rw [hterm, ← sum_mul, hp_sum, one_mul]
    have hgibbs := matrix_gibbs_variational (avgState_posSemidef hp defStates)
      (avgState_trace hp_sum defStates_unit) hT
    rw [htr_prod, htr_exp, Real.log_one] at hgibbs
    linarith
  · have hunif : avgState (fun _ : Fin 3 => (1 / 3 : ℝ)) defStates =
        (1 : CMat (Fin 3)) * diagonal (fun k => ((equi3Eig (1 / 3) (5 / 24) k : ℝ) : ℂ)) * (1 : CMat (Fin 3))ᴴ := by
      simpa using defStates_uniform_avgState
    rw [vNEntropy_eq_of_unitary_diag _ 1 (by simp) (by simp) (equi3Eig (1 / 3) (5 / 24)) hunif]
    exact hCdef_eq

/-- **Strict Capacity Increase Theorem (Jozsa–Schlienz §5, p. 11)**:
Deforming `mbStates` (pairwise overlap magnitude `1/2`, exact classical capacity `log 2`)
to `defStates` (pairwise overlap magnitude `5/8 > 1/2`) strictly increases the Holevo capacity
by `(1/4) log (32/27) > 0` nats, even after optimizing over ALL input probability priors. -/
theorem jozsa_schlienz_capacity_increase :
    (∀ i j : Fin 3, i ≠ j →
      ‖∑ k : Fin 2, star (mbStates i k) * mbStates j k‖ <
      ‖∑ k : Fin 3, star (defStates i k) * defStates j k‖) ∧
    (∀ (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i), ∑ i, p i = 1 →
      vNEntropy (avgState_posSemidef hp mbStates).isHermitian ≤ Real.log 2) ∧
    Real.log 2 <
      vNEntropy (avgState_posSemidef (fun _ : Fin 3 => by norm_num : ∀ _ : Fin 3, (0 : ℝ) ≤ 1 / 3)
        defStates).isHermitian := by
  refine ⟨?_, fun p hp hsum => mbStates_capacity_le hp hsum, ?_⟩
  · intro i j hij
    rw [mbStates_overlap hij, defStates_overlap hij]
    norm_num
  · rw [defStates_capacity_exact.2]
    have hlog : 0 < Real.log (32 / 27) := Real.log_pos (by norm_num)
    linarith

end SignalInfo
