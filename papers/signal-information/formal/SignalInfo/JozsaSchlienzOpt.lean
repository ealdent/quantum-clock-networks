import SignalInfo.VonNeumann

/-!
# Exact Graph Holevo Optimization for Pure States (Jozsa & Schlienz 1999, §5)

Let `p : Fin n → ℝ` be a strictly positive prior (`p i > 0`, `∑ i, p i = 1`) and
`c : Fin n → Fin n → ℝ` be symmetric overlap lower bounds (`c i j = c j i`, `c i j < 1`
for `i ≠ j`). Define the feasible real Gram spectrahedron:
`Feasible p c = { G : RMat (Fin n) | G.PosSemidef ∧ (∀ i, G i i = p i) ∧ (∀ i ≠ j, √(p i * p j) * c i j ≤ G i j) }`.

We prove unconditionally (without assuming Golden–Thompson, Banach-manifold calculus, or Weyl's
eigenvalue continuity):
1. **Existence, Strict Positivity, Entrywise Nonnegativity, KKT Optimality & Uniqueness**:
   There exists a unique maximizer `G_* ∈ Feasible p c` of von Neumann entropy `S(G)`.
   It is strictly positive definite (`G_* ≻ 0`), entrywise nonnegative (`0 ≤ G_* i j` for all `i, j`),
   and its real symmetric matrix logarithm `K_* = log G_*` satisfies `(K_*) i j ≥ 0` off-diagonal
   and complementary slackness `(K_*) i j * (G_* i j - √(p i * p j) * c i j) = 0`.
2. **Exact Pure-State Holevo Supremum (`jozsa_schlienz_exact`)**:
   For ANY finite Hilbert-space dimension `d` and ANY pure-state ensemble `ψ : Fin n → Fin d → ℂ`
   with `‖ψ i‖ = 1` and pairwise overlap magnitudes `|⟨ψ i | ψ j⟩| ≥ c i j`:
   `S(∑ i, p i |ψ i⟩⟨ψ i|) ≤ S(G_*)`.
   Moreover, there exist `n` real unit vectors `ψ_* : Fin n → Fin n → ℂ` with
   `⟨ψ_* i | ψ_* j⟩ = (G_*) i j / √(p i * p j) ≥ c i j` attaining `S(∑ i, p i |ψ_* i⟩⟨ψ_* i|) = S(G_*)`.
-/

noncomputable section
open Matrix Finset Real NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator

namespace SignalInfo

/-! ### Feasible Spectrahedron and Power-Series Entropy Representation -/

/-- Weighted Gram feasibility spectrahedron for prior `p` and symmetric overlap lower bounds `c`. -/
def Feasible {n : ℕ} (p : Fin n → ℝ) (c : Fin n → Fin n → ℝ) : Set (RMat (Fin n)) :=
  { G | G.PosSemidef ∧ (∀ i, G i i = p i) ∧
        (∀ i j, i ≠ j → Real.sqrt (p i * p j) * c i j ≤ G i j) }

/-- Power-series formula for von Neumann entropy on trace-1 PSD matrices:
`seriesEntropy G = (n - 1) - ∑' m, Tr((1 - G)^(m+2)) / ((m+2)(m+1))`. -/
def seriesEntropy {n : ℕ} (G : RMat (Fin n)) : ℝ :=
  ((n : ℝ) - 1) - ∑' m : ℕ, ((1 - G) ^ (m + 2)).trace / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))

private theorem real_trace_one_sub_pow {n : ℕ} {G : RMat (Fin n)} (hG : G.IsHermitian) (k : ℕ) :
    ((1 - G) ^ k).trace = ∑ i : Fin n, (1 - hG.eigenvalues i) ^ k := by
  let U : RMat (Fin n) := hG.eigenvectorUnitary
  let lam : Fin n → ℝ := hG.eigenvalues
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.property)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.property)
  let D : RMat (Fin n) := diagonal (fun i => 1 - lam i)
  have h1G : 1 - G = U * D * Uᴴ := by
    have hspec : G = U * diagonal lam * Uᴴ := by
      simpa [U, lam, Matrix.star_eq_conjTranspose] using hG.spectral_theorem
    calc
      1 - G = U * 1 * Uᴴ - U * diagonal lam * Uᴴ := by rw [mul_one, hUr]; congr 1
      _ = U * (1 - diagonal lam) * Uᴴ := by rw [← sub_mul, ← mul_sub]
      _ = U * D * Uᴴ := by
        congr 2; ext a b
        by_cases h : a = b
        · subst h; simp [D]
        · simp [D, h]
  have hpow : ∀ m : ℕ, (1 - G) ^ m = U * D ^ m * Uᴴ := by
    intro m; induction m with
    | zero => rw [pow_zero, pow_zero, mul_one]; exact hUr.symm
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, h1G]
      calc (U * D ^ m * Uᴴ) * (U * D * Uᴴ)
          = U * D ^ m * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * Uᴴ := by rw [hUl, mul_one]; simp only [Matrix.mul_assoc]
  have hpowD : ∀ m : ℕ, D ^ m = diagonal (fun i => (1 - lam i) ^ m) := by
    intro m; induction m with
    | zero => ext a b; by_cases h : a = b <;> simp [h]
    | succ m ih => rw [pow_succ, ih, diagonal_mul_diagonal]; rfl
  rw [hpow k, trace_mul_cycle, hUl, one_mul, hpowD k, trace_diagonal]

theorem vNEntropy_toComplex_eq {n : ℕ} {G : RMat (Fin n)} (hG : G.IsHermitian) :
    vNEntropy (toComplex_isHermitian hG) = -(∑ i : Fin n, hG.eigenvalues i * Real.log (hG.eigenvalues i)) := by
  let U : RMat (Fin n) := hG.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.property)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.property)
  have hUc_l : (toComplex U)ᴴ * toComplex U = 1 := by
    have h1 : (toComplex U)ᴴ = toComplex Uᴴ := by ext i j; simp [toComplex, conjTranspose_apply]
    have h2 : toComplex (Uᴴ * U) = toComplex Uᴴ * toComplex U := by ext i j; simp [toComplex, Matrix.mul_apply]
    rw [h1, ← h2, hUl]; ext i j
    by_cases h : i = j
    · subst h; simp [toComplex]
    · simp [toComplex, Matrix.one_apply_ne h]
  have hUc_r : toComplex U * (toComplex U)ᴴ = 1 := mul_eq_one_comm.mp hUc_l
  have hdiag : toComplex G = toComplex U * diagonal (fun i => (hG.eigenvalues i : ℂ)) * (toComplex U)ᴴ := by
    have hspec : G = U * diagonal hG.eigenvalues * Uᴴ := by
      simpa [U, Matrix.star_eq_conjTranspose] using hG.spectral_theorem
    have h1 : (toComplex U)ᴴ = toComplex Uᴴ := by ext i j; simp [toComplex, conjTranspose_apply]
    have h2 : diagonal (fun i => (hG.eigenvalues i : ℂ)) = toComplex (diagonal hG.eigenvalues) := by
      ext i j; by_cases h : i = j <;> simp [toComplex, h]
    have hm : ∀ X Y : RMat (Fin n), toComplex (X * Y) = toComplex X * toComplex Y := fun X Y => by
      ext i j; simp [toComplex, Matrix.mul_apply]
    rw [h1, h2, ← hm, ← hm, ← hspec]
  exact vNEntropy_eq_of_unitary_diag (toComplex_isHermitian hG) (toComplex U) hUc_l hUc_r
    hG.eigenvalues hdiag

private theorem real_eig_mem_Icc {n : ℕ} {G : RMat (Fin n)} (hG : G.PosSemidef) (hTr : G.trace = 1)
    (i : Fin n) : 0 ≤ hG.isHermitian.eigenvalues i ∧ hG.isHermitian.eigenvalues i ≤ 1 := by
  have hnn := hG.eigenvalues_nonneg
  refine ⟨hnn i, ?_⟩
  have hsum : ∑ j : Fin n, hG.isHermitian.eigenvalues j = 1 := by
    have h1 := hG.isHermitian.trace_eq_sum_eigenvalues
    rw [hTr] at h1
    exact h1.symm
  rw [← hsum]
  exact single_le_sum (f := hG.isHermitian.eigenvalues) (fun j _ => hnn j) (mem_univ i)

theorem seriesEntropy_hasSum {n : ℕ} {G : RMat (Fin n)} (hG : G.PosSemidef) (hTr : G.trace = 1) :
    HasSum (fun m : ℕ => ((1 - G) ^ (m + 2)).trace / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)))
      (((n : ℝ) - 1) - vNEntropy (toComplex_posSemidef hG).isHermitian) := by
  have hterm : ∀ m : ℕ,
      ((1 - G) ^ (m + 2)).trace / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
      ∑ i : Fin n, (1 - hG.isHermitian.eigenvalues i) ^ (m + 2) /
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := fun m => by
    rw [real_trace_one_sub_pow hG.isHermitian (m + 2), sum_div]
  simp_rw [hterm]
  have hsum := hasSum_sum fun i (_ : i ∈ univ) =>
    neg_mul_log_hasSum (hG.isHermitian.eigenvalues i)
      (real_eig_mem_Icc hG hTr i).1 (real_eig_mem_Icc hG hTr i).2
  have htarget : ∑ i : Fin n, ((1 - hG.isHermitian.eigenvalues i) +
        hG.isHermitian.eigenvalues i * Real.log (hG.isHermitian.eigenvalues i)) =
      ((n : ℝ) - 1) - vNEntropy (toComplex_posSemidef hG).isHermitian := by
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    have htr_eq : ∑ i : Fin n, hG.isHermitian.eigenvalues i = 1 := by
      have h1 := hG.isHermitian.trace_eq_sum_eigenvalues
      rw [hTr] at h1; exact h1.symm
    rw [htr_eq, vNEntropy_toComplex_eq hG.isHermitian]
    ring
  rwa [htarget] at hsum

theorem seriesEntropy_eq_vNEntropy {n : ℕ} {G : RMat (Fin n)} (hG : G.PosSemidef) (hTr : G.trace = 1) :
    seriesEntropy G = vNEntropy (toComplex_posSemidef hG).isHermitian := by
  unfold seriesEntropy
  rw [(seriesEntropy_hasSum hG hTr).tsum_eq]
  ring

private theorem inv_succ_mul_hasSum_tail (N : ℕ) :
    HasSum (fun m : ℕ => (1 : ℝ) / (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ)))
      (1 / ((N + 1 : ℕ) : ℝ)) := by
  have hpart : ∀ K : ℕ,
      ∑ m ∈ range K, (1 : ℝ) / (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ)) =
      1 / ((N + 1 : ℕ) : ℝ) - 1 / ((K + N + 1 : ℕ) : ℝ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih]
      have h1 : (((K + N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have h2 : (((K + N + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      have h3 : (((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have hsplit : (1 : ℝ) / (((K + N + 2 : ℕ) : ℝ) * ((K + N + 1 : ℕ) : ℝ)) =
          1 / ((K + N + 1 : ℕ) : ℝ) - 1 / ((K + N + 2 : ℕ) : ℝ) := by
        field_simp [h1, h2]; push_cast; ring
      rw [hsplit, show K + 1 + N + 1 = K + N + 2 by omega]
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
  simp_rw [hpart]
  have htail : Filter.Tendsto (fun K : ℕ => (1 : ℝ) / ((K + N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ => by positivity) (fun K => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    push_cast; linarith
  simpa [sub_zero] using (tendsto_const_nhds (x := 1 / ((N + 1 : ℕ) : ℝ))).sub htail

/-! ### Step 1 & 2: Strictly Feasible Point, Compactness, and Continuity of `seriesEntropy` -/

private lemma diagonal_pow_zero {n : ℕ} (f : Fin n → ℝ) :
    diagonal (fun i => (f i) ^ 0) = (1 : RMat (Fin n)) := by
  ext a b
  by_cases h : a = b
  · subst h; simp
  · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]

theorem feasible_strict_point {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
    (hp_pos : ∀ i, 0 < p i)
    (hc_lt1 : ∀ i j, i ≠ j → c i j < 1) :
    ∃ G₀ ∈ Feasible p c, ∃ μ : ℝ, 0 < μ ∧
      ∀ x : Fin n → ℝ, μ * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ G₀.mulVec x := by
  -- Pick cmax < 1 upper-bounding all off-diagonal c i j
  let pairs : Finset (Fin n × Fin n) := univ.filter fun q => q.1 ≠ q.2
  have hcmax_ex : ∃ M : ℝ, M < 1 ∧ 0 ≤ M ∧ ∀ i j : Fin n, i ≠ j → c i j ≤ M := by
    by_cases hne : pairs.Nonempty
    · let M0 : ℝ := pairs.sup' hne fun q => c q.1 q.2
      refine ⟨max 0 M0, max_lt (by norm_num) ?_, le_max_left _ _, fun i j hij => ?_⟩
      · rw [Finset.sup'_lt_iff]
        intro q hq
        exact hc_lt1 q.1 q.2 (Finset.mem_filter.mp hq).2
      · exact (Finset.le_sup' (f := fun q : Fin n × Fin n => c q.1 q.2)
          (Finset.mem_filter.mpr ⟨mem_univ (i, j), hij⟩)).trans (le_max_right _ _)
    · refine ⟨0, by norm_num, le_refl _, fun i j hij => ?_⟩
      exact absurd ⟨(i, j), Finset.mem_filter.mpr ⟨mem_univ _, hij⟩⟩ hne
  obtain ⟨M, hM1, hM0, hM_ge⟩ := hcmax_ex
  let eps : ℝ := (1 - M) / 2
  have heps0 : 0 < eps := by dsimp only [eps]; linarith
  have heps1 : eps ≤ 1 / 2 := by dsimp only [eps]; linarith
  -- G₀ = (1 - eps) * v vᵀ + eps * diag(p) where v i = √(p i)
  let G₀ : RMat (Fin n) := Matrix.of fun i j =>
    (1 - eps) * Real.sqrt (p i * p j) + if i = j then eps * p i else 0
  have hG₀_sym : G₀.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, star_trivial, G₀, of_apply, mul_comm (p j) (p i)]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  have hquad : ∀ x : Fin n → ℝ,
      x ⬝ᵥ G₀.mulVec x =
      (1 - eps) * (∑ i : Fin n, Real.sqrt (p i) * x i) ^ 2 + eps * ∑ i : Fin n, p i * (x i) ^ 2 := by
    intro x
    simp only [dotProduct, mulVec, G₀, of_apply]
    have hsplit : ∀ i : Fin n,
        x i * (∑ j : Fin n, ((1 - eps) * Real.sqrt (p i * p j) + if i = j then eps * p i else 0) * x j) =
        (1 - eps) * (Real.sqrt (p i) * x i * ∑ j : Fin n, Real.sqrt (p j) * x j) +
        eps * (p i * (x i) ^ 2) := by
      intro i
      simp_rw [add_mul, sum_add_distrib]
      have h1 : ∑ j : Fin n, (1 - eps) * Real.sqrt (p i * p j) * x j =
          (1 - eps) * Real.sqrt (p i) * ∑ j : Fin n, Real.sqrt (p j) * x j := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [Real.sqrt_mul (hp_pos i).le]; ring
      have h2 : ∑ j : Fin n, (if i = j then eps * p i else 0) * x j = eps * p i * x i := by
        rw [sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · simp
      rw [h1, h2]; ring
    simp_rw [hsplit, sum_add_distrib, ← mul_sum, ← sum_mul, sq]
  -- Lower bound p_min > 0
  have hne_univ : (univ : Finset (Fin n)).Nonempty := univ_nonempty
  let pmin : ℝ := univ.inf' hne_univ p
  have hpmin_pos : 0 < pmin := by
    rw [Finset.lt_inf'_iff]; exact fun i _ => hp_pos i
  have hpmin_le : ∀ i, pmin ≤ p i := fun i => Finset.inf'_le p (mem_univ i)
  refine ⟨G₀, ⟨⟨hG₀_sym, fun x => ?_⟩, fun i => ?_, fun i j hij => ?_⟩, eps * pmin,
    mul_pos heps0 hpmin_pos, fun x => ?_⟩
  · rw [star_trivial, hquad x]
    have h1 : 0 ≤ (1 - eps) * (∑ i : Fin n, Real.sqrt (p i) * x i) ^ 2 := by
      refine mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ eps * ∑ i : Fin n, p i * (x i) ^ 2 :=
      mul_nonneg heps0.le (sum_nonneg fun i _ => mul_nonneg (hp_pos i).le (sq_nonneg _))
    linarith
  · simp only [G₀, of_apply, ↓reduceIte, Real.sqrt_mul_self (hp_pos i).le]; ring
  · simp only [G₀, of_apply, if_neg hij, add_zero]
    have h1 : c i j ≤ M := hM_ge i j hij
    have h2 : M ≤ 1 - eps := by dsimp only [eps]; linarith
    nlinarith [Real.sqrt_nonneg (p i * p j)]
  · rw [hquad x]
    have h1 : 0 ≤ (1 - eps) * (∑ i : Fin n, Real.sqrt (p i) * x i) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : eps * pmin * ∑ i : Fin n, (x i) ^ 2 ≤ eps * ∑ i : Fin n, p i * (x i) ^ 2 := by
      rw [mul_assoc, mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) heps0.le
      exact mul_le_mul_of_nonneg_right (hpmin_le i) (sq_nonneg _)
    linarith

/-- A single witness has both strict off-diagonal slack and a positive
spectral lower bound. Apply the feasible-point construction at higher floors. -/
theorem feasible_with_slack {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
    (hp : ∀ i, 0 < p i) (hc : ∀ i j, i ≠ j → c i j < 1) :
    ∃ G ∈ Feasible p c, (∀ i j, i ≠ j → Real.sqrt (p i * p j) * c i j < G i j) ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ x : Fin n → ℝ, μ * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ G.mulVec x := by
  let d (i j : Fin n) := (1 + c i j) / 2
  have hd (i j : Fin n) (h : i ≠ j) : d i j < 1 := by unfold d; linarith [hc i j h]
  obtain ⟨G,⟨ps,diag,floor⟩,gap⟩ := feasible_strict_point hp hd
  have slack (i j : Fin n) (h : i ≠ j) : Real.sqrt (p i * p j) * c i j < G i j := by
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))))
      (floor i j h)
    unfold d
    linarith [hc i j h]
  exact ⟨G,⟨ps,diag,fun i j h => (slack i j h).le⟩,slack,gap⟩

theorem feasible_isCompact {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) :
    IsCompact (Feasible p c) := by
  -- Feasible p c is a closed subset of the compact hypercube [-1, 1]^(n × n)
  let box : Set (RMat (Fin n)) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : Feasible p c ⊆ box := by
    intro G ⟨hG_psd, hdiag, _⟩ i _ j _
    -- From (e_i ± e_j)ᵀ G (e_i ± e_j) ≥ 0, |G i j| ≤ (p i + p j) / 2 ≤ 1
    have hsym : G j i = G i j := by
      have := congrFun (congrFun hG_psd.isHermitian.eq i) j
      simpa [conjTranspose_apply] using this
    have hquad_pm : ∀ s : ℝ, 0 ≤ G i i + s ^ 2 * G j j + 2 * s * G i j := by
      intro s
      let v : Fin n → ℝ := (Pi.single i (1 : ℝ) : Fin n → ℝ) + s • (Pi.single j (1 : ℝ) : Fin n → ℝ)
      have hv := hG_psd.2 v
      rw [star_trivial] at hv
      have hexp : v ⬝ᵥ G.mulVec v = G i i + s ^ 2 * G j j + 2 * s * G i j := by
        have he : ∀ a b : Fin n, (Pi.single a (1 : ℝ) : Fin n → ℝ) ⬝ᵥ G.mulVec (Pi.single b (1 : ℝ)) = G a b := by
          intro a b
          simp only [dotProduct, mulVec, Pi.single_apply]
          rw [sum_eq_single a]
          · simp only [↓reduceIte, one_mul]
            rw [sum_eq_single b]
            · simp
            · intro l _ hlb; simp [hlb]
            · simp
          · intro k _ hka; simp [hka]
          · simp
        simp only [v, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, he, hsym]
        ring
      linarith
    have hp_le1 : ∀ k, p k ≤ 1 := fun k => by
      rw [← hp_sum]
      exact single_le_sum (f := p) (fun l _ => (hp_pos l).le) (mem_univ k)
    have hplus := hquad_pm 1
    have hminus := hquad_pm (-1)
    rw [hdiag i, hdiag j] at hplus hminus
    constructor <;> linarith [hp_le1 i, hp_le1 j]
  have hclosed : IsClosed (Feasible p c) := by
    have h1 : IsClosed { G : RMat (Fin n) | G.IsHermitian } := by
      have : { G : RMat (Fin n) | G.IsHermitian } =
          ⋂ i : Fin n, ⋂ j : Fin n, { G : RMat (Fin n) | G j i = G i j } := by
        ext G
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro h i j; simpa [conjTranspose_apply] using congrFun (congrFun h.eq i) j
        · intro h; ext i j; simpa [conjTranspose_apply] using h i j
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_eq ((continuous_apply i).comp (continuous_apply j))
        ((continuous_apply j).comp (continuous_apply i))
    have h2 : IsClosed { G : RMat (Fin n) | ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ G.mulVec x } := by
      have : { G : RMat (Fin n) | ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ G.mulVec x } =
          ⋂ x : Fin n → ℝ, { G : RMat (Fin n) | 0 ≤ x ⬝ᵥ G.mulVec x } := by
        ext G; simp
      rw [this]
      refine isClosed_iInter fun x => isClosed_le continuous_const ?_
      simp only [dotProduct, mulVec]
      exact continuous_finset_sum _ fun i _ =>
        continuous_const.mul (continuous_finset_sum _ fun j _ =>
          ((continuous_apply j).comp (continuous_apply i)).mul continuous_const)
    have h3 : IsClosed { G : RMat (Fin n) | ∀ i : Fin n, G i i = p i } := by
      have : { G : RMat (Fin n) | ∀ i : Fin n, G i i = p i } =
          ⋂ i : Fin n, { G : RMat (Fin n) | G i i = p i } := by ext G; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_eq ((continuous_apply i).comp (continuous_apply i)) continuous_const
    have h4 : IsClosed { G : RMat (Fin n) | ∀ i j : Fin n, i ≠ j → Real.sqrt (p i * p j) * c i j ≤ G i j } := by
      have : { G : RMat (Fin n) | ∀ i j : Fin n, i ≠ j → Real.sqrt (p i * p j) * c i j ≤ G i j } =
          ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), { G : RMat (Fin n) | Real.sqrt (p i * p j) * c i j ≤ G i j } := by
        ext G; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    have hfeq : Feasible p c =
        ({ G | G.IsHermitian } ∩ { G | ∀ x, 0 ≤ x ⬝ᵥ G.mulVec x }) ∩
        ({ G | ∀ i, G i i = p i } ∩ { G | ∀ i j, i ≠ j → Real.sqrt (p i * p j) * c i j ≤ G i j }) := by
      ext G
      simp only [Feasible, Set.mem_setOf_eq, Set.mem_inter_iff, Matrix.PosSemidef, star_trivial]
    rw [hfeq]
    exact (h1.inter h2).inter (h3.inter h4)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Continuity of `seriesEntropy` on `Feasible p c`, proved via the explicit `n / (N + 1)` tail bound. -/
theorem seriesEntropy_continuousOn {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
    (hp_sum : ∑ i, p i = 1) :
    ContinuousOn (seriesEntropy (n := n)) (Feasible p c) := by
  rw [Metric.continuousOn_iff]
  intro G hG ε hε
  -- For any H ∈ Feasible p c, Tr((1 - H)^(m+2)) ∈ [0, n], so tail from N is ≤ n / (N + 1)
  have htail_bound : ∀ H ∈ Feasible p c, ∀ N : ℕ,
      |seriesEntropy H - (((n : ℝ) - 1) -
        ∑ m ∈ range N, ((1 - H) ^ (m + 2)).trace / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)))| ≤
      (n : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    intro H hH N
    have hHtr : H.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag]
      rw [sum_congr rfl fun i _ => hH.2.1 i, hp_sum]
    have hHs := seriesEntropy_hasSum hH.1 hHtr
    have hdiff : seriesEntropy H - (((n : ℝ) - 1) -
        ∑ m ∈ range N, ((1 - H) ^ (m + 2)).trace / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) =
        -(∑' m : ℕ, ((1 - H) ^ (m + N + 2)).trace /
          (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ))) := by
      unfold seriesEntropy
      have hsplit := hHs.summable.sum_add_tsum_nat_add N
      have hshift : (fun m : ℕ => ((1 - H) ^ (m + N + 2)).trace /
            (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ))) =
          (fun m : ℕ => ((1 - H) ^ (m + N + 2)).trace /
            (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ))) := rfl
      linarith
    rw [hdiff, abs_neg]
    have hterm_nn : ∀ m : ℕ, 0 ≤ ((1 - H) ^ (m + N + 2)).trace /
        (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ)) := fun m => by
      refine div_nonneg ?_ (by positivity)
      rw [real_trace_one_sub_pow hH.1.isHermitian]
      exact sum_nonneg fun i _ => pow_nonneg (sub_nonneg.mpr (real_eig_mem_Icc hH.1 hHtr i).2) _
    have hterm_le : ∀ m : ℕ, ((1 - H) ^ (m + N + 2)).trace /
        (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ)) ≤
        (n : ℝ) * (1 / (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ))) := fun m => by
      rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [real_trace_one_sub_pow hH.1.isHermitian]
      calc ∑ i : Fin n, (1 - hH.1.isHermitian.eigenvalues i) ^ (m + N + 2)
          ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ =>
            pow_le_one₀ (sub_nonneg.mpr (real_eig_mem_Icc hH.1 hHtr i).2)
              (by linarith [(real_eig_mem_Icc hH.1 hHtr i).1])
        _ = (n : ℝ) := by simp
    have hsum_tail := (inv_succ_mul_hasSum_tail N).mul_left (n : ℝ)
    have hsum_H : Summable (fun m : ℕ => ((1 - H) ^ (m + N + 2)).trace /
        (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ))) :=
      hHs.summable.comp_injective (add_left_injective N)
    have hnn_tsum : 0 ≤ ∑' m : ℕ, ((1 - H) ^ (m + N + 2)).trace /
        (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ)) :=
      tsum_nonneg hterm_nn
    rw [abs_of_nonneg hnn_tsum]
    calc ∑' m : ℕ, ((1 - H) ^ (m + N + 2)).trace / (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ))
        ≤ ∑' m : ℕ, (n : ℝ) * (1 / (((m + N + 2 : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ))) :=
          hsum_H.tsum_le_tsum hterm_le hsum_tail.summable
      _ = (n : ℝ) * (1 / ((N + 1 : ℕ) : ℝ)) := hsum_tail.tsum_eq
      _ = (n : ℝ) / ((N + 1 : ℕ) : ℝ) := by ring
  -- Pick N large enough that n / (N + 1) < ε / 3
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * (n : ℝ) / ε)
  have hN_bound : (n : ℝ) / ((N + 1 : ℕ) : ℝ) < ε / 3 := by
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
    have h1 : 3 * (n : ℝ) / ε < (N : ℝ) := hN
    rw [div_lt_iff₀ hε] at h1
    push_cast; nlinarith
  -- Partial sum F_N is a continuous polynomial in matrix entries
  let F : RMat (Fin n) → ℝ := fun H =>
    ((n : ℝ) - 1) - ∑ m ∈ range N, ((1 - H) ^ (m + 2)).trace / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))
  have hF_cont : Continuous F := by
    have htr_cont : Continuous (Matrix.trace : RMat (Fin n) → ℝ) := by
      change Continuous fun A : RMat (Fin n) => ∑ i : Fin n, A i i
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    refine continuous_const.sub (continuous_finset_sum _ fun m _ => ?_)
    exact (htr_cont.comp ((continuous_const.sub continuous_id).pow (m + 2))).div_const _
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuous_iff.mp hF_cont G (ε / 3) (by linarith)
  refine ⟨δ, hδ0, fun H hH hdist => ?_⟩
  have h1 := htail_bound G hG N
  have h2 := htail_bound H hH N
  have h3 : |F H - F G| < ε / 3 := by simpa [Real.dist_eq] using hδ H hdist
  rw [Real.dist_eq]
  have htri : |seriesEntropy H - seriesEntropy G| ≤
      |seriesEntropy H - F H| + |F H - F G| + |seriesEntropy G - F G| := by
    have : seriesEntropy H - seriesEntropy G =
        (seriesEntropy H - F H) + (F H - F G) - (seriesEntropy G - F G) := by ring
    rw [this]
    calc |(seriesEntropy H - F H) + (F H - F G) - (seriesEntropy G - F G)|
        ≤ |(seriesEntropy H - F H) + (F H - F G)| + |seriesEntropy G - F G| := abs_sub _ _
      _ ≤ |seriesEntropy H - F H| + |F H - F G| + |seriesEntropy G - F G| :=
          add_le_add_right (abs_add_le _ _) _
  linarith

/-! ### Step 3: Matrix Trace Convexity & Finite Polynomial Expansion -/

private theorem convexOn_pow_nonneg (k : ℕ) : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ k) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [Set.mem_Ici] at hx hy
  simp only [smul_eq_mul]
  induction k with
  | zero => simp [hab]
  | succ k ih =>
    have hxy : 0 ≤ (x - y) * (x ^ k - y ^ k) := by
      rcases le_total x y with h | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ hx h k))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hy h k))
    have h1 : (a * x + b * y) ^ (k + 1) ≤ (a * x + b * y) * (a * x ^ k + b * y ^ k) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih (by nlinarith)
    have h2 : a * x ^ (k + 1) + b * y ^ (k + 1) - (a * x + b * y) * (a * x ^ k + b * y ^ k) =
        a * b * ((x - y) * (x ^ k - y ^ k)) := by
      have ha' : a = 1 - b := by linarith
      rw [pow_succ', pow_succ', ha']; ring
    have h3 : 0 ≤ a * b * ((x - y) * (x ^ k - y ^ k)) := mul_nonneg (mul_nonneg ha hb) hxy
    linarith

/-- For real symmetric PSD matrices `A, B`, `t ∈ [0, 1]`, and any `k : ℕ`,
`Tr(((1 - t) A + t B)^k) ≤ (1 - t) Tr(A^k) + t Tr(B^k)`. -/
theorem trace_pow_convex {n : ℕ} {A B : RMat (Fin n)} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    (((1 - t) • A + t • B) ^ k).trace ≤ (1 - t) * (A ^ k).trace + t * (B ^ k).trace := by
  let M : RMat (Fin n) := (1 - t) • A + t • B
  have hM_psd : M.PosSemidef := (hA.smul (sub_nonneg.mpr ht1)).add (hB.smul ht0)
  have hM_herm : M.IsHermitian := hM_psd.isHermitian
  let W : RMat (Fin n) := hM_herm.eigenvectorUnitary
  have hWl : Wᴴ * W = 1 := by
    simpa [W, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hM_herm.eigenvectorUnitary.property)
  have hWr : W * Wᴴ = 1 := by
    simpa [W, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hM_herm.eigenvectorUnitary.property)
  -- Helper: for any PSD X and unit vector w, (wᵀ X w)^k ≤ wᵀ X^k w
  have hjensen : ∀ {X : RMat (Fin n)} (hX : X.PosSemidef) (w : Fin n → ℝ),
      (∑ i, (w i) ^ 2 = 1) →
      (w ⬝ᵥ X.mulVec w) ^ k ≤ w ⬝ᵥ (X ^ k).mulVec w := by
    intro X hX w hw
    let U : RMat (Fin n) := hX.isHermitian.eigenvectorUnitary
    let a : Fin n → ℝ := hX.isHermitian.eigenvalues
    have hUl : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hX.isHermitian.eigenvectorUnitary.property)
    have hUr : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hX.isHermitian.eigenvectorUnitary.property)
    have hspec : X = U * diagonal a * Uᴴ := by
      simpa [U, a, Matrix.star_eq_conjTranspose] using hX.isHermitian.spectral_theorem
    have hpow : ∀ m : ℕ, X ^ m = U * diagonal (fun r => (a r) ^ m) * Uᴴ := by
      intro m; induction m with
      | zero => rw [pow_zero, diagonal_pow_zero, mul_one]; exact hUr.symm
      | succ m ih =>
        rw [pow_succ, ih]
        conv_lhs => rw [hspec]
        calc (U * diagonal (fun r => a r ^ m) * Uᴴ) * (U * diagonal a * Uᴴ)
            = U * (diagonal (fun r => a r ^ m) * (Uᴴ * U) * diagonal a) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U * diagonal (fun r => a r ^ (m + 1)) * Uᴴ := by
              rw [hUl, mul_one, diagonal_mul_diagonal]; rfl
    let u : Fin n → ℝ := Uᴴ.mulVec w
    have hu_norm : ∑ r : Fin n, (u r) ^ 2 = 1 := by
      have h1 : u ⬝ᵥ u = w ⬝ᵥ w := by
        calc u ⬝ᵥ u = (w ᵥ* U) ⬝ᵥ (Uᴴ.mulVec w) := by
              congr 1; ext r; simp only [u, mulVec, vecMul, dotProduct, conjTranspose_apply, star_trivial]
              exact sum_congr rfl fun i _ => mul_comm _ _
          _ = w ⬝ᵥ ((U * Uᴴ).mulVec w) := by rw [← dotProduct_mulVec, mulVec_mulVec]
          _ = w ⬝ᵥ w := by rw [hUr, one_mulVec]
      simpa [dotProduct, sq] using h1.trans (by simpa [dotProduct, sq] using hw)
    have hquad_pow : ∀ m : ℕ, w ⬝ᵥ (X ^ m).mulVec w = ∑ r : Fin n, (u r) ^ 2 * (a r) ^ m := by
      intro m
      rw [hpow m]
      have h1 : (U * diagonal (fun r => a r ^ m) * Uᴴ).mulVec w =
          U.mulVec ((diagonal (fun r => a r ^ m)).mulVec u) := by
        simp [u, mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, dotProduct_mulVec]
      have h2 : w ᵥ* U = u := by
        ext r; simp only [u, mulVec, vecMul, dotProduct, conjTranspose_apply, star_trivial]
        exact sum_congr rfl fun i _ => mul_comm _ _
      rw [h2]; simp only [dotProduct, mulVec_diagonal]
      exact sum_congr rfl fun r _ => by ring
    have hq1 : w ⬝ᵥ X.mulVec w = ∑ r : Fin n, (u r) ^ 2 * a r := by
      simpa [pow_one] using hquad_pow 1
    rw [hq1, hquad_pow k]
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ k) := convexOn_pow_nonneg k
    have hmap := hconv.map_sum_le (t := univ) (w := fun r => (u r) ^ 2) (p := a)
      (fun r _ => sq_nonneg _) hu_norm (fun r _ => hX.eigenvalues_nonneg r)
    simpa [smul_eq_mul] using hmap
  -- Express Tr(X) = ∑ j, w_jᵀ X w_j for columns w_j of W
  let w : Fin n → Fin n → ℝ := fun j i => W i j
  have hw_unit : ∀ j : Fin n, ∑ i : Fin n, (w j i) ^ 2 = 1 := fun j => by
    have h := congrFun (congrFun hWl j) j
    simpa [w, Matrix.mul_apply, conjTranspose_apply, sq] using h
  have htr_basis : ∀ X : RMat (Fin n), X.trace = ∑ j : Fin n, w j ⬝ᵥ X.mulVec (w j) := fun X => by
    calc X.trace = (Wᴴ * X * W).trace := by rw [trace_mul_cycle, hWr, one_mul]
      _ = ∑ j : Fin n, w j ⬝ᵥ X.mulVec (w j) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, star_trivial,
          dotProduct, mulVec, w]
        refine sum_congr rfl fun j _ => ?_
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun l _ => by ring
  -- Eigenvalues of M are w_jᵀ M w_j
  let lamM : Fin n → ℝ := hM_herm.eigenvalues
  have hMeig : ∀ j : Fin n, lamM j = w j ⬝ᵥ M.mulVec (w j) := fun j => by
    have hspec : M = W * diagonal lamM * Wᴴ := by
      simpa [W, lamM, Matrix.star_eq_conjTranspose] using hM_herm.spectral_theorem
    have h1 : Wᴴ * M * W = diagonal lamM := by
      rw [hspec]
      calc Wᴴ * (W * diagonal lamM * Wᴴ) * W
          = (Wᴴ * W) * diagonal lamM * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
        _ = diagonal lamM := by rw [hWl, one_mul, mul_one]
    have hjj := congrFun (congrFun h1 j) j
    simp only [diagonal_apply_eq] at hjj
    rw [← hjj]
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, dotProduct, mulVec, w]
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun l _ => by ring
  have hMpow_tr : (M ^ k).trace = ∑ j : Fin n, (lamM j) ^ k := by
    have hspec : M = W * diagonal lamM * Wᴴ := by
      simpa [W, lamM, Matrix.star_eq_conjTranspose] using hM_herm.spectral_theorem
    have hpow : ∀ m : ℕ, M ^ m = W * diagonal (fun j => (lamM j) ^ m) * Wᴴ := by
      intro m; induction m with
      | zero => rw [pow_zero, diagonal_pow_zero, mul_one]; exact hWr.symm
      | succ m ih =>
        rw [pow_succ, ih]
        conv_lhs => rw [hspec]
        calc (W * diagonal (fun j => lamM j ^ m) * Wᴴ) *
              (W * diagonal lamM * Wᴴ)
            = W * (diagonal (fun j => lamM j ^ m) * (Wᴴ * W) *
              diagonal lamM) * Wᴴ := by simp only [Matrix.mul_assoc]
          _ = W * diagonal (fun j => lamM j ^ (m + 1)) * Wᴴ := by
              rw [hWl, mul_one, diagonal_mul_diagonal]; rfl
    rw [hpow k, trace_mul_cycle, hWl, one_mul, trace_diagonal]
  rw [hMpow_tr, htr_basis (A ^ k), htr_basis (B ^ k), mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [hMeig j]
  have hsplit : w j ⬝ᵥ M.mulVec (w j) = (1 - t) * (w j ⬝ᵥ A.mulVec (w j)) + t * (w j ⬝ᵥ B.mulVec (w j)) := by
    simp only [M, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hsplit]
  have hAw : 0 ≤ w j ⬝ᵥ A.mulVec (w j) := by simpa [star_trivial] using hA.2 (w j)
  have hBw : 0 ≤ w j ⬝ᵥ B.mulVec (w j) := by simpa [star_trivial] using hB.2 (w j)
  have hconv : ((1 - t) * (w j ⬝ᵥ A.mulVec (w j)) + t * (w j ⬝ᵥ B.mulVec (w j))) ^ k ≤
      (1 - t) * (w j ⬝ᵥ A.mulVec (w j)) ^ k + t * (w j ⬝ᵥ B.mulVec (w j)) ^ k := by
    have h := (convexOn_pow_nonneg k).2 hAw hBw (sub_nonneg.mpr ht1) ht0 (by ring)
    simpa [smul_eq_mul] using h
  have hJA := hjensen hA (w j) (hw_unit j)
  have hJB := hjensen hB (w j) (hw_unit j)
  nlinarith

/-- Quantitative second-order matrix power expansion:
`‖(A + t • B)^k - A^k - t • ∑ j < k, A^j * B * A^(k-1-j)‖ ≤ k² * t² * ‖B‖² * (‖A‖ + |t| ‖B‖)^(k-2)`
(for `k ≥ 2`). -/
private theorem mat_pow_taylor2 {n : ℕ} (A B : RMat (Fin n)) (t : ℝ) :
    ∀ k : ℕ, 2 ≤ k →
      ‖(A + t • B) ^ k - A ^ k -
        t • (∑ j ∈ range k, A ^ j * B * A ^ (k - 1 - j))‖ ≤
      ((k : ℝ) ^ 2) * t ^ 2 * ‖B‖ ^ 2 * (‖A‖ + |t| * ‖B‖) ^ (k - 2) := by
  -- First-order remainder bound: ‖(A + t B)^m - A^m‖ ≤ m * |t| * ‖B‖ * (‖A‖ + |t| ‖B‖)^(m - 1)
  have h1 : ∀ m : ℕ,
      ‖(A + t • B) ^ m - A ^ m‖ ≤
      (m : ℝ) * |t| * ‖B‖ * (‖A‖ + |t| * ‖B‖) ^ (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      have hdecomp : (A + t • B) ^ m * (A + t • B) - A ^ m * A =
          ((A + t • B) ^ m - A ^ m) * A + (A + t • B) ^ m * (t • B) := by
        noncomm_ring
      rw [hdecomp]
      have hM : ‖A + t • B‖ ≤ ‖A‖ + |t| * ‖B‖ := by
        calc ‖A + t • B‖ ≤ ‖A‖ + ‖t • B‖ := norm_add_le _ _
          _ = ‖A‖ + |t| * ‖B‖ := by rw [norm_smul, Real.norm_eq_abs]
      have hR_nn : 0 ≤ ‖A‖ + |t| * ‖B‖ := by positivity
      have hA_le : ‖A‖ ≤ ‖A‖ + |t| * ‖B‖ := by linarith [mul_nonneg (abs_nonneg t) (norm_nonneg B)]
      have hpow_M : ‖(A + t • B) ^ m‖ ≤ (‖A‖ + |t| * ‖B‖) ^ m := by
        cases m with
        | zero =>
          rw [pow_zero, pow_zero, Matrix.linfty_opNorm_def]
          rw [← NNReal.coe_one, NNReal.coe_le_coe]
          refine Finset.sup_le fun i _ => ?_
          rw [sum_eq_single i]
          · simp
          · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
          · simp
        | succ m' =>
          calc ‖(A + t • B) ^ (m' + 1)‖ ≤ ‖A + t • B‖ ^ (m' + 1) := norm_pow_le' _ (by omega)
            _ ≤ (‖A‖ + |t| * ‖B‖) ^ (m' + 1) := pow_le_pow_left₀ (norm_nonneg _) hM _
      have hterm1 : ‖((A + t • B) ^ m - A ^ m) * A‖ ≤
          (m : ℝ) * |t| * ‖B‖ * (‖A‖ + |t| * ‖B‖) ^ m := by
        cases m with
        | zero => simp
        | succ m' =>
          calc ‖((A + t • B) ^ (m' + 1) - A ^ (m' + 1)) * A‖
              ≤ ‖(A + t • B) ^ (m' + 1) - A ^ (m' + 1)‖ * ‖A‖ := norm_mul_le _ _
            _ ≤ ((m' + 1 : ℕ) : ℝ) * |t| * ‖B‖ * (‖A‖ + |t| * ‖B‖) ^ m' * (‖A‖ + |t| * ‖B‖) := by
                refine mul_le_mul (by simpa using ih) hA_le (norm_nonneg _) (by positivity)
            _ = ((m' + 1 : ℕ) : ℝ) * |t| * ‖B‖ * (‖A‖ + |t| * ‖B‖) ^ (m' + 1) := by
                rw [pow_succ]; ring
      have hterm2 : ‖(A + t • B) ^ m * (t • B)‖ ≤
          |t| * ‖B‖ * (‖A‖ + |t| * ‖B‖) ^ m := by
        calc ‖(A + t • B) ^ m * (t • B)‖
            ≤ ‖(A + t • B) ^ m‖ * ‖t • B‖ := norm_mul_le _ _
          _ ≤ (‖A‖ + |t| * ‖B‖) ^ m * (|t| * ‖B‖) := by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right hpow_M (by positivity)
          _ = |t| * ‖B‖ * (‖A‖ + |t| * ‖B‖) ^ m := by ring
      calc ‖((A + t • B) ^ m - A ^ m) * A + (A + t • B) ^ m * (t • B)‖
          ≤ ‖((A + t • B) ^ m - A ^ m) * A‖ + ‖(A + t • B) ^ m * (t • B)‖ := norm_add_le _ _
        _ ≤ (m : ℝ) * |t| * ‖B‖ * (‖A‖ + |t| * ‖B‖) ^ m + |t| * ‖B‖ * (‖A‖ + |t| * ‖B‖) ^ m :=
            add_le_add hterm1 hterm2
        _ = ((m + 1 : ℕ) : ℝ) * |t| * ‖B‖ * (‖A‖ + |t| * ‖B‖) ^ ((m + 1) - 1) := by
            simp only [Nat.add_sub_cancel]; push_cast; ring
  -- Now prove the second-order bound by induction on k ≥ 2
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      simp only [show 1 + 1 = 2 by rfl, Nat.sub_self, pow_zero, mul_one, sum_range_succ,
        range_zero, sum_empty, zero_add, Nat.cast_ofNat, show 2 - 1 - 0 = 1 by rfl, pow_one, one_mul]
      have hsimp : (A + t • B) ^ 2 - A ^ 2 - t • (B * A + A * B) =
          (t ^ 2) • (B * B) := by
        rw [sq, sq]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, sq]
        abel
      rw [hsimp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
      calc t ^ 2 * ‖B * B‖ ≤ t ^ 2 * (‖B‖ * ‖B‖) := mul_le_mul_of_nonneg_left (norm_mul_le B B) (sq_nonneg t)
        _ = t ^ 2 * ‖B‖ ^ 2 := by rw [← sq ‖B‖]
        _ ≤ 2 ^ 2 * t ^ 2 * ‖B‖ ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg ‖B‖]
    · have hk_ge2 : 2 ≤ k := by omega
      let L : ℕ → RMat (Fin n) := fun m => ∑ j ∈ range m, A ^ j * B * A ^ (m - 1 - j)
      have hL_succ : L (k + 1) = L k * A + A ^ k * B := by
        simp only [L, sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, sum_mul]
        congr 1
        refine sum_congr rfl fun j hj => ?_
        have hjlt : j < k := Finset.mem_range.mp hj
        rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ, ← Matrix.mul_assoc]
      have hdecomp : (A + t • B) ^ (k + 1) - A ^ (k + 1) - t • L (k + 1) =
          ((A + t • B) ^ k - A ^ k - t • L k) * A +
          ((A + t • B) ^ k - A ^ k) * (t • B) := by
        rw [pow_succ, pow_succ, hL_succ]
        simp only [mul_add, sub_mul, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm]
        abel
      rw [show (∑ j ∈ range (k + 1), A ^ j * B * A ^ (k + 1 - 1 - j)) = L (k + 1) from rfl, hdecomp]
      have hA_le : ‖A‖ ≤ ‖A‖ + |t| * ‖B‖ := by linarith [mul_nonneg (abs_nonneg t) (norm_nonneg B)]
      have hR_nn : 0 ≤ ‖A‖ + |t| * ‖B‖ := by positivity
      have hterm1 : ‖((A + t • B) ^ k - A ^ k - t • L k) * A‖ ≤
          ((k : ℝ) ^ 2) * t ^ 2 * ‖B‖ ^ 2 * (‖A‖ + |t| * ‖B‖) ^ (k - 1) := by
        calc ‖((A + t • B) ^ k - A ^ k - t • L k) * A‖
            ≤ ‖(A + t • B) ^ k - A ^ k - t • L k‖ * ‖A‖ := norm_mul_le _ _
          _ ≤ ((k : ℝ) ^ 2) * t ^ 2 * ‖B‖ ^ 2 * (‖A‖ + |t| * ‖B‖) ^ (k - 2) * (‖A‖ + |t| * ‖B‖) := by
              refine mul_le_mul (ih hk_ge2) hA_le (norm_nonneg _) (by positivity)
          _ = ((k : ℝ) ^ 2) * t ^ 2 * ‖B‖ ^ 2 * ((‖A‖ + |t| * ‖B‖) ^ (k - 2) * (‖A‖ + |t| * ‖B‖)) := by ring
          _ = ((k : ℝ) ^ 2) * t ^ 2 * ‖B‖ ^ 2 * (‖A‖ + |t| * ‖B‖) ^ (k - 1) := by
              rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
      have hterm2 : ‖((A + t • B) ^ k - A ^ k) * (t • B)‖ ≤
          (k : ℝ) * t ^ 2 * ‖B‖ ^ 2 * (‖A‖ + |t| * ‖B‖) ^ (k - 1) := by
        calc ‖((A + t • B) ^ k - A ^ k) * (t • B)‖
            ≤ ‖(A + t • B) ^ k - A ^ k‖ * ‖t • B‖ := norm_mul_le _ _
          _ ≤ ((k : ℝ) * |t| * ‖B‖ * (‖A‖ + |t| * ‖B‖) ^ (k - 1)) * (|t| * ‖B‖) := by
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (h1 k) (by positivity)
          _ = (k : ℝ) * t ^ 2 * ‖B‖ ^ 2 * (‖A‖ + |t| * ‖B‖) ^ (k - 1) := by
              have habs : |t| * |t| = t ^ 2 := by rw [← sq, sq_abs]
              calc (k : ℝ) * |t| * ‖B‖ * (‖A‖ + |t| * ‖B‖) ^ (k - 1) * (|t| * ‖B‖)
                  = (k : ℝ) * (|t| * |t|) * (‖B‖ * ‖B‖) * (‖A‖ + |t| * ‖B‖) ^ (k - 1) := by ring
                _ = (k : ℝ) * t ^ 2 * ‖B‖ ^ 2 * (‖A‖ + |t| * ‖B‖) ^ (k - 1) := by rw [habs, ← sq ‖B‖]
      calc ‖((A + t • B) ^ k - A ^ k - t • L k) * A + ((A + t • B) ^ k - A ^ k) * (t • B)‖
          ≤ ‖((A + t • B) ^ k - A ^ k - t • L k) * A‖ + ‖((A + t • B) ^ k - A ^ k) * (t • B)‖ :=
            norm_add_le _ _
        _ ≤ ((k : ℝ) ^ 2) * t ^ 2 * ‖B‖ ^ 2 * (‖A‖ + |t| * ‖B‖) ^ (k - 1) +
            (k : ℝ) * t ^ 2 * ‖B‖ ^ 2 * (‖A‖ + |t| * ‖B‖) ^ (k - 1) := add_le_add hterm1 hterm2
        _ ≤ (((k + 1 : ℕ) : ℝ) ^ 2) * t ^ 2 * ‖B‖ ^ 2 * (‖A‖ + |t| * ‖B‖) ^ (k + 1 - 2) := by
            rw [show k + 1 - 2 = k - 1 by omega]
            push_cast
            have hnn : 0 ≤ t ^ 2 * ‖B‖ ^ 2 * (‖A‖ + |t| * ‖B‖) ^ (k - 1) := by positivity
            nlinarith

/-- Bound `|A.trace| ≤ n * ‖A‖` for `A : RMat (Fin n)` in the operator norm. -/
private theorem abs_trace_le_mul_norm {n : ℕ} (A : RMat (Fin n)) :
    |A.trace| ≤ (n : ℝ) * ‖A‖ := by
  simp only [Matrix.trace, Matrix.diag]
  calc |∑ i : Fin n, A i i|
      ≤ ∑ i : Fin n, |A i i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖A‖ := sum_le_sum fun i _ => ?_
    _ = (n : ℝ) * ‖A‖ := by simp
  -- |A i i| ≤ ‖A‖ via testing on standard basis vector e_i (norm ≤ 1 in L∞ / operator norm)
  have h1 : |A i i| ≤ ‖A.mulVec (Pi.single i 1)‖ := by
    have hrow : A.mulVec (Pi.single i 1) i = A i i := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [← hrow]
    exact norm_le_pi_norm (A.mulVec (Pi.single i 1)) i
  have h2 : ‖A.mulVec (Pi.single i 1)‖ ≤ ‖A‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ :=
    Matrix.linfty_opNorm_mulVec A (Pi.single i 1)
  have h3 : ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    by_cases hj : j = i <;> simp [Pi.single_apply, hj]
  calc |A i i| ≤ ‖A‖ * ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ := h1.trans h2
    _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left h3 (norm_nonneg A)
    _ = ‖A‖ := mul_one _

/-- Trace of the first-order power term: `Tr(∑_{j < k} A^j * B * A^(k-1-j)) = k * Tr(A^(k-1) * B)`. -/
private theorem trace_pow_linear {n : ℕ} (A B : RMat (Fin n)) (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ range k, A ^ j * B * A ^ (k - 1 - j)).trace = (k : ℝ) * (A ^ (k - 1) * B).trace := by
  rw [trace_sum]
  have hterm : ∀ j ∈ range k, (A ^ j * B * A ^ (k - 1 - j)).trace = (A ^ (k - 1) * B).trace := by
    intro j hj
    have hjlt : j < k := Finset.mem_range.mp hj
    rw [trace_mul_cycle, ← pow_add, show k - 1 - j + j = k - 1 by omega]
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]

/-- Harmonic sum divergence: `∑_{m < 2^r} 1 / (m + 1) ≥ 1 + r / 2`. -/
private theorem harmonic_ge (r : ℕ) :
    1 + (r : ℝ) / 2 ≤ ∑ m ∈ range (2 ^ r), (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_two, sum_range_add]
    have hblock : (1 / 2 : ℝ) ≤ ∑ x ∈ range (2 ^ r), (1 : ℝ) / (((2 ^ r + x + 1 : ℕ) : ℝ)) := by
      calc (1 / 2 : ℝ) = ∑ _x ∈ range (2 ^ r), (1 : ℝ) / ((2 * 2 ^ r : ℕ) : ℝ) := by
            rw [sum_const, card_range, nsmul_eq_mul]
            push_cast
            have hpos : (2 : ℝ) ^ r ≠ 0 := by positivity
            field_simp [hpos]
        _ ≤ ∑ x ∈ range (2 ^ r), (1 : ℝ) / (((2 ^ r + x + 1 : ℕ) : ℝ)) := by
            refine sum_le_sum fun x hx => ?_
            have hxlt : x < 2 ^ r := Finset.mem_range.mp hx
            refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
            exact_mod_cast (show 2 ^ r + x + 1 ≤ 2 * 2 ^ r by omega)
    push_cast at ih hblock ⊢
    linarith

/-! ### Step 4: Full Rank (`G_* ≻ 0`), Matrix Logarithm KKT Conditions, and Exact Theorem -/

private lemma trace_pow_head_term_ge {n : ℕ} (X₀ Δ : RMat (Fin n)) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) (m : ℕ) :
    t * ((X₀ ^ (m + 1) * (-Δ)).trace / ((m + 1 : ℕ) : ℝ)) -
      ((m + 2 : ℕ) : ℝ) * (n : ℝ) * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m * t ^ 2 ≤
    ((X₀ ^ (m + 2)).trace - ((X₀ + t • Δ) ^ (m + 2)).trace) /
      (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
  have hrem := mat_pow_taylor2 X₀ Δ t (m + 2) (by omega)
  have htr_rem := (abs_trace_le_mul_norm _).trans (mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg n))
  rw [trace_sub, trace_sub, trace_smul, smul_eq_mul,
    trace_pow_linear X₀ Δ (m + 2) (by omega)] at htr_rem
  have hlin : (X₀ ^ (m + 1) * (-Δ)).trace = -((X₀ ^ (m + 1) * Δ).trace) := by
    rw [mul_neg, trace_neg]
  have hpow_le : (‖X₀‖ + |t| * ‖Δ‖) ^ m ≤ (‖X₀‖ + ‖Δ‖) ^ m := by
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [abs_of_pos ht0]
    nlinarith [norm_nonneg Δ]
  have htr_le : ((X₀ + t • Δ) ^ (m + 2)).trace - (X₀ ^ (m + 2)).trace -
      t * (((m + 2 : ℕ) : ℝ) * (X₀ ^ (m + 1) * Δ).trace) ≤
      (n : ℝ) * (((m + 2 : ℕ) : ℝ) ^ 2 * t ^ 2 * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m) := by
    have h1 := (le_abs_self _).trans htr_rem
    have h2 : (n : ℝ) * (((m + 2 : ℕ) : ℝ) ^ 2 * t ^ 2 * ‖Δ‖ ^ 2 * (‖X₀‖ + |t| * ‖Δ‖) ^ m) ≤
        (n : ℝ) * (((m + 2 : ℕ) : ℝ) ^ 2 * t ^ 2 * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
    simpa only [Nat.add_sub_cancel] using h1.trans h2
  have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right htr_le (mul_pos hpos2 hpos1).le
  have hsimpL : ((X₀ ^ (m + 2)).trace - ((X₀ + t • Δ) ^ (m + 2)).trace) /
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
      t * ((X₀ ^ (m + 1) * (-Δ)).trace / ((m + 1 : ℕ) : ℝ)) -
      (((X₀ + t • Δ) ^ (m + 2)).trace - (X₀ ^ (m + 2)).trace -
        t * (((m + 2 : ℕ) : ℝ) * (X₀ ^ (m + 1) * Δ).trace)) /
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    rw [hlin]
    have hc : t * (((m + 2 : ℕ) : ℝ) * (X₀ ^ (m + 1) * Δ).trace) /
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
        t * ((X₀ ^ (m + 1) * Δ).trace / ((m + 1 : ℕ) : ℝ)) := by
      field_simp [hpos1.ne', hpos2.ne']
    rw [sub_div, sub_div, hc]; ring
  have hsimpR : (n : ℝ) * (((m + 2 : ℕ) : ℝ) ^ 2 * t ^ 2 * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m) /
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤
      ((m + 2 : ℕ) : ℝ) * (n : ℝ) * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m * t ^ 2 := by
    have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    rw [div_le_iff₀ (mul_pos hpos2 hpos1)]
    have hnn : 0 ≤ ((m + 2 : ℕ) : ℝ) * (n : ℝ) * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m * t ^ 2 * ((m + 2 : ℕ) : ℝ) := by
      positivity
    calc (n : ℝ) * (((m + 2 : ℕ) : ℝ) ^ 2 * t ^ 2 * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m)
        = ((m + 2 : ℕ) : ℝ) * (n : ℝ) * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m * t ^ 2 * ((m + 2 : ℕ) : ℝ) * 1 := by ring
      _ ≤ ((m + 2 : ℕ) : ℝ) * (n : ℝ) * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m * t ^ 2 * ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hge1 hnn
      _ = ((m + 2 : ℕ) : ℝ) * (n : ℝ) * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m * t ^ 2 * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
          ring
  rw [hsimpL]
  linarith

private lemma one_sub_posSemidef {n : ℕ} {G : RMat (Fin n)} (hG : G.PosSemidef) (htr : G.trace = 1) :
    (1 - G).PosSemidef := by
  refine ⟨(isHermitian_one (n := Fin n) (α := ℝ)).sub hG.isHermitian, fun v => ?_⟩
  let U : RMat (Fin n) := hG.isHermitian.eigenvectorUnitary
  have hspec : G = U * diagonal hG.isHermitian.eigenvalues * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose] using hG.isHermitian.spectral_theorem
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hG.isHermitian.eigenvectorUnitary.property)
  let u : Fin n → ℝ := Uᴴ.mulVec v
  have hX : (1 : RMat (Fin n)) - G = U * diagonal (fun i => 1 - hG.isHermitian.eigenvalues i) * Uᴴ := by
    calc (1 : RMat (Fin n)) - G
        = U * 1 * Uᴴ - U * diagonal hG.isHermitian.eigenvalues * Uᴴ := by rw [mul_one, hUr, ← hspec]
      _ = U * (1 - diagonal hG.isHermitian.eigenvalues) * Uᴴ := by rw [← sub_mul, ← mul_sub]
      _ = U * diagonal (fun i => 1 - hG.isHermitian.eigenvalues i) * Uᴴ := by
          congr 2; ext a b
          by_cases h : a = b
          · subst h; simp
          · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
  have hq : v ⬝ᵥ ((1 : RMat (Fin n)) - G).mulVec v =
      ∑ i : Fin n, (1 - hG.isHermitian.eigenvalues i) * (u i) ^ 2 := by
    rw [hX]
    have h1 : (U * diagonal (fun i => 1 - hG.isHermitian.eigenvalues i) * Uᴴ).mulVec v =
        U.mulVec ((diagonal (fun i => 1 - hG.isHermitian.eigenvalues i)).mulVec u) := by
      simp [u, mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, dotProduct_mulVec]
    have h2 : v ᵥ* U = u := by
      ext i; simp only [u, mulVec, vecMul, dotProduct, conjTranspose_apply, star_trivial]
      exact sum_congr rfl fun j _ => mul_comm _ _
    rw [h2]; simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun i _ => by ring
  rw [star_trivial, hq]
  exact sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (real_eig_mem_Icc hG htr i).2) (sq_nonneg _)

/-- Any maximizer `G_*` of `seriesEntropy` on `Feasible p c` has ALL strictly positive eigenvalues. -/
theorem maximizer_pos_eigenvalues {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (hc_lt1 : ∀ i j, i ≠ j → c i j < 1)
    {G : RMat (Fin n)} (hG : G ∈ Feasible p c)
    (hmax : ∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) :
    ∀ i : Fin n, 0 < hG.1.isHermitian.eigenvalues i := by
  have hGtr : G.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag]; rw [sum_congr rfl fun i _ => hG.2.1 i, hp_sum]
  obtain ⟨G₀, hG₀, μ, hμ_pos, hG₀_pd⟩ := feasible_strict_point hp_pos hc_lt1
  have hG₀tr : G₀.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag]; rw [sum_congr rfl fun i _ => hG₀.2.1 i, hp_sum]
  intro i₀
  by_contra hle
  have hzero : hG.1.isHermitian.eigenvalues i₀ = 0 :=
    le_antisymm (not_lt.mp hle) (hG.1.eigenvalues_nonneg i₀)
  -- Pick K = 2^r large enough that μ * (1 + r/2) > 2n + 1
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * (2 * (n : ℝ) + 1) / μ)
  let K : ℕ := 2 ^ r
  have hH_large : 2 * (n : ℝ) + 1 < μ * ∑ m ∈ range K, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    have h1 := harmonic_ge r
    have h2 : 2 * (2 * (n : ℝ) + 1) < (r : ℝ) * μ := (div_lt_iff₀ hμ_pos).mp hr
    nlinarith
  let X₀ : RMat (Fin n) := 1 - G
  let X₁ : RMat (Fin n) := 1 - G₀
  let Δ : RMat (Fin n) := X₁ - X₀
  -- Lower bound the linear drift L_K := ∑_{m < K} Tr(X₀^(m+1) * (G₀ - G)) / (m + 1) > n + 1
  have hdrift : (n : ℝ) + 1 < ∑ m ∈ range K, (X₀ ^ (m + 1) * (-Δ)).trace / ((m + 1 : ℕ) : ℝ) := by
    let U : RMat (Fin n) := hG.1.isHermitian.eigenvectorUnitary
    let lam : Fin n → ℝ := hG.1.isHermitian.eigenvalues
    have hUl : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hG.1.isHermitian.eigenvectorUnitary.property)
    have hUr : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hG.1.isHermitian.eigenvectorUnitary.property)
    have hspec : G = U * diagonal lam * Uᴴ := by
      simpa [U, lam, Matrix.star_eq_conjTranspose] using hG.1.isHermitian.spectral_theorem
    have hX₀_pow : ∀ k : ℕ, X₀ ^ k = U * diagonal (fun i => (1 - lam i) ^ k) * Uᴴ := by
      intro k
      have h1G : X₀ = U * diagonal (fun i => 1 - lam i) * Uᴴ := by
        calc X₀ = U * 1 * Uᴴ - U * diagonal lam * Uᴴ := by dsimp [X₀]; rw [mul_one, hUr]; congr 1
          _ = U * (1 - diagonal lam) * Uᴴ := by rw [← sub_mul, ← mul_sub]
          _ = U * diagonal (fun i => 1 - lam i) * Uᴴ := by
            congr 2; ext a b
            by_cases h : a = b
            · subst h; simp
            · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
      induction k with
      | zero => rw [pow_zero, diagonal_pow_zero, mul_one]; exact hUr.symm
      | succ k ih =>
        rw [pow_succ, ih]
        conv_lhs => rw [h1G]
        calc (U * diagonal (fun i => (1 - lam i) ^ k) * Uᴴ) * (U * diagonal (fun i => 1 - lam i) * Uᴴ)
            = U * (diagonal (fun i => (1 - lam i) ^ k) * (Uᴴ * U) * diagonal (fun i => 1 - lam i)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U * diagonal (fun i => (1 - lam i) ^ (k + 1)) * Uᴴ := by
              rw [hUl, mul_one, diagonal_mul_diagonal]; rfl
    -- Column i of U has norm² 1, so α i = u_iᵀ G₀ u_i ≥ μ
    let α : Fin n → ℝ := fun i => (Uᴴ * G₀ * U) i i
    have hα_ge : ∀ i : Fin n, μ ≤ α i := fun i => by
      let u : Fin n → ℝ := fun a => U a i
      have hu_norm : ∑ a : Fin n, (u a) ^ 2 = 1 := by
        have h := congrFun (congrFun hUl i) i
        simpa [u, Matrix.mul_apply, conjTranspose_apply, sq] using h
      have hα_eq : α i = u ⬝ᵥ G₀.mulVec u := by
        simp only [α, Matrix.mul_apply, conjTranspose_apply, star_trivial, dotProduct, mulVec, u]
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun b _ => by ring
      rw [hα_eq]
      simpa [hu_norm] using hG₀_pd u
    have hnegΔ : -Δ = G₀ - G := by dsimp [Δ, X₀, X₁]; abel
    have htr_m : ∀ m : ℕ, (X₀ ^ (m + 1) * (-Δ)).trace =
        ∑ i : Fin n, (1 - lam i) ^ (m + 1) * (α i - lam i) := fun m => by
      rw [hnegΔ, hX₀_pow (m + 1)]
      calc (U * diagonal (fun i => (1 - lam i) ^ (m + 1)) * Uᴴ * (G₀ - G)).trace
          = (diagonal (fun i => (1 - lam i) ^ (m + 1)) * (Uᴴ * (G₀ - G) * U)).trace := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm U]
            simp only [Matrix.mul_assoc]
        _ = ∑ i : Fin n, (1 - lam i) ^ (m + 1) * (Uᴴ * (G₀ - G) * U) i i := by
            simp [Matrix.trace, Matrix.diag, diagonal_mul]
        _ = ∑ i : Fin n, (1 - lam i) ^ (m + 1) * (α i - lam i) := by
            refine sum_congr rfl fun i _ => ?_
            congr 1
            have hUG : Uᴴ * G * U = diagonal lam := by
              rw [hspec]
              calc Uᴴ * (U * diagonal lam * Uᴴ) * U
                  = (Uᴴ * U) * diagonal lam * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
                _ = diagonal lam := by rw [hUl, one_mul, mul_one]
            have hsub : Uᴴ * (G₀ - G) * U = Uᴴ * G₀ * U - Uᴴ * G * U := by
              rw [mul_sub, sub_mul]
            rw [hsub, sub_apply, hUG, diagonal_apply_eq]
    simp_rw [htr_m, sum_div]
    rw [sum_comm]
    -- Split each i ∈ Fin n: i = i₀ gives ≥ μ H_K; every i ≠ i₀ gives ≥ -1!
    have hterm_i : ∀ i : Fin n,
        (if i = i₀ then μ * ∑ m ∈ range K, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else -(1 : ℝ)) ≤
        ∑ m ∈ range K, (1 - lam i) ^ (m + 1) * (α i - lam i) / ((m + 1 : ℕ) : ℝ) := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hzero' : lam i = 0 := hzero
        simp only [↓reduceIte, hzero', sub_zero, one_pow, one_mul, mul_sum]
        refine sum_le_sum fun m _ => ?_
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right (hα_ge i) (by positivity)
      · rw [if_neg hi]
        have hli0 : 0 ≤ lam i := (real_eig_mem_Icc hG.1 hGtr i).1
        have hli1 : lam i ≤ 1 := (real_eig_mem_Icc hG.1 hGtr i).2
        have hαi0 : 0 ≤ α i := hμ_pos.le.trans (hα_ge i)
        rcases hli0.eq_or_lt with h0 | hpos
        · have : 0 ≤ ∑ m ∈ range K, (1 - lam i) ^ (m + 1) * (α i - lam i) / ((m + 1 : ℕ) : ℝ) := by
            rw [← h0]
            refine sum_nonneg fun m _ => ?_
            simp only [sub_zero, one_pow, one_mul]
            exact div_nonneg hαi0 (by positivity)
          linarith
        · -- For λ_i > 0: (1 - λ_i)^(m+1) * (α_i - λ_i) / (m+1) ≥ -λ_i * (1 - λ_i)^(m+1)
          have h1 : -(∑ m ∈ range K, lam i * (1 - lam i) ^ (m + 1)) ≤
              ∑ m ∈ range K, (1 - lam i) ^ (m + 1) * (α i - lam i) / ((m + 1 : ℕ) : ℝ) := by
            rw [← sum_neg_distrib]
            refine sum_le_sum fun m _ => ?_
            have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
            have hpow_nn : 0 ≤ (1 - lam i) ^ (m + 1) := pow_nonneg (sub_nonneg.mpr hli1) _
            have hdiv : lam i * (1 - lam i) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤
                lam i * (1 - lam i) ^ (m + 1) := div_le_self (mul_nonneg hpos.le hpow_nn) hge1
            have hnum : -(lam i * (1 - lam i) ^ (m + 1)) ≤ (1 - lam i) ^ (m + 1) * (α i - lam i) := by
              nlinarith
            have h2 := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
            rw [neg_div] at h2
            linarith
          have hgeom : ∑ m ∈ range K, lam i * (1 - lam i) ^ (m + 1) ≤ 1 := by
            have htele : ∀ N : ℕ, ∑ m ∈ range N, lam i * (1 - lam i) ^ (m + 1) =
                (1 - lam i) - (1 - lam i) ^ (N + 1) := by
              intro N; induction N with
              | zero => simp
              | succ N ih => rw [sum_range_succ, ih, pow_succ]; ring
            rw [htele K]
            have hnn : 0 ≤ (1 - lam i) ^ (K + 1) := pow_nonneg (sub_nonneg.mpr hli1) _
            linarith
          linarith
    have hsum_low : ∑ i : Fin n, (if i = i₀ then μ * ∑ m ∈ range K, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else -(1 : ℝ)) ≤
        ∑ i : Fin n, ∑ m ∈ range K, (1 - lam i) ^ (m + 1) * (α i - lam i) / ((m + 1 : ℕ) : ℝ) :=
      sum_le_sum fun i _ => hterm_i i
    have hsum_eval : ∑ i : Fin n, (if i = i₀ then μ * ∑ m ∈ range K, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else -(1 : ℝ)) =
        μ * ∑ m ∈ range K, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) - ((n : ℝ) - 1) := by
      have hsplit : ∀ i : Fin n,
          (if i = i₀ then μ * ∑ m ∈ range K, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else -(1 : ℝ)) =
          (if i = i₀ then μ * ∑ m ∈ range K, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 else 0) + (-(1 : ℝ)) := by
        intro i; split_ifs <;> ring
      simp_rw [hsplit, sum_add_distrib]
      rw [sum_eq_single i₀]
      · simp; ring
      · intro i _ hi; simp [hi]
      · simp
    linarith
  -- Now test G_t = (1 - t) • G + t • G₀ ∈ Feasible p c for small t ∈ (0, 1)
  let C : ℝ := ∑ m ∈ range K, ((m + 2 : ℕ) : ℝ) * (n : ℝ) * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m
  have hC_nn : 0 ≤ C := sum_nonneg fun m _ => by positivity
  let t : ℝ := min (1 / 2) (1 / (2 * (C + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hCt : C * t ≤ 1 / 2 := by
    have ht_le : t ≤ 1 / (2 * (C + 1)) := min_le_right _ _
    have hpos : (0 : ℝ) < 2 * (C + 1) := by linarith
    have h1 : C * t ≤ C * (1 / (2 * (C + 1))) := mul_le_mul_of_nonneg_left ht_le hC_nn
    have h2 : C * (1 / (2 * (C + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]; linarith
    linarith
  let Gt : RMat (Fin n) := (1 - t) • G + t • G₀
  have hGt_feas : Gt ∈ Feasible p c := by
    refine ⟨(hG.1.smul (sub_nonneg.mpr ht1)).add (hG₀.1.smul ht0.le), fun i => ?_, fun i j hij => ?_⟩
    · simp only [Gt, add_apply, smul_apply, smul_eq_mul, hG.2.1 i, hG₀.2.1 i]; ring
    · simp only [Gt, add_apply, smul_apply, smul_eq_mul]
      have h1 := hG.2.2 i j hij
      have h2 := hG₀.2.2 i j hij
      nlinarith
  have hGt_tr : Gt.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag]; rw [sum_congr rfl fun i _ => hGt_feas.2.1 i, hp_sum]
  let Xt : RMat (Fin n) := 1 - Gt
  have hXt_eq : Xt = (1 - t) • X₀ + t • X₁ := by
    ext i j; simp [Xt, Gt, X₀, X₁]; ring
  have hXt_eq2 : Xt = X₀ + t • Δ := by
    ext i j; simp [Xt, Gt, X₀, X₁, Δ]; ring
  have hX₀_psd : X₀.PosSemidef := one_sub_posSemidef hG.1 hGtr
  have hX₁_psd : X₁.PosSemidef := one_sub_posSemidef hG₀.1 hG₀tr
  -- Split seriesEntropy Gt - seriesEntropy G into head (m < K) and tail (m ≥ K)
  have hSG := seriesEntropy_hasSum hG.1 hGtr
  have hSGt := seriesEntropy_hasSum hGt_feas.1 hGt_tr
  have hdiff_split : seriesEntropy Gt - seriesEntropy G =
      (∑ m ∈ range K, ((X₀ ^ (m + 2)).trace - (Xt ^ (m + 2)).trace) /
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) +
      (∑' m : ℕ, ((X₀ ^ (m + K + 2)).trace - (Xt ^ (m + K + 2)).trace) /
        (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ))) := by
    unfold seriesEntropy
    have hspG := hSG.summable.sum_add_tsum_nat_add K
    have hspGt := hSGt.summable.sum_add_tsum_nat_add K
    have htail_sub : (∑' m : ℕ, (X₀ ^ (m + K + 2)).trace / (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ))) -
        (∑' m : ℕ, (Xt ^ (m + K + 2)).trace / (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ))) =
        ∑' m : ℕ, ((X₀ ^ (m + K + 2)).trace - (Xt ^ (m + K + 2)).trace) /
          (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ)) := by
      have s1 : Summable (fun m : ℕ => (X₀ ^ (m + K + 2)).trace / (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ))) :=
        hSG.summable.comp_injective (add_left_injective K)
      have s2 : Summable (fun m : ℕ => (Xt ^ (m + K + 2)).trace / (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ))) :=
        hSGt.summable.comp_injective (add_left_injective K)
      rw [← s1.tsum_sub s2]
      refine tsum_congr fun m => by ring
    have hhead_sub : (∑ m ∈ range K, (X₀ ^ (m + 2)).trace / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) -
        (∑ m ∈ range K, (Xt ^ (m + 2)).trace / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) =
        ∑ m ∈ range K, ((X₀ ^ (m + 2)).trace - (Xt ^ (m + 2)).trace) /
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun m _ => by ring
    linarith
  -- Tail lower bound ≥ -t * n
  have htail_ge : -(t * (n : ℝ)) ≤
      ∑' m : ℕ, ((X₀ ^ (m + K + 2)).trace - (Xt ^ (m + K + 2)).trace) /
        (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ)) := by
    have hsum_maj := (inv_succ_mul_hasSum_tail K).mul_left (-(t * (n : ℝ)))
    have hsum_diff : Summable (fun m : ℕ => ((X₀ ^ (m + K + 2)).trace - (Xt ^ (m + K + 2)).trace) /
        (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ))) := by
      have s1 : Summable (fun m : ℕ => (X₀ ^ (m + K + 2)).trace / (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ))) :=
        hSG.summable.comp_injective (add_left_injective K)
      have s2 : Summable (fun m : ℕ => (Xt ^ (m + K + 2)).trace / (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ))) :=
        hSGt.summable.comp_injective (add_left_injective K)
      have h3 := s1.sub s2
      refine h3.congr fun m => by ring
    calc -(t * (n : ℝ))
        ≤ -(t * (n : ℝ)) * (1 / ((K + 1 : ℕ) : ℝ)) := by
          have h1 : 1 / ((K + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le K)) (by positivity)
          have htn : 0 ≤ t * (n : ℝ) := mul_nonneg ht0.le (Nat.cast_nonneg n)
          nlinarith
      _ = ∑' m : ℕ, -(t * (n : ℝ)) * (1 / (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ))) := hsum_maj.tsum_eq.symm
      _ ≤ ∑' m : ℕ, ((X₀ ^ (m + K + 2)).trace - (Xt ^ (m + K + 2)).trace) /
            (((m + K + 2 : ℕ) : ℝ) * ((m + K + 1 : ℕ) : ℝ)) := by
          refine hsum_maj.summable.tsum_le_tsum (fun m => ?_) hsum_diff
          rw [mul_one_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hconv := trace_pow_convex hX₀_psd hX₁_psd ht0.le ht1 (m + K + 2)
          rw [← hXt_eq] at hconv
          have hX₀_nn : 0 ≤ (X₀ ^ (m + K + 2)).trace := by
            rw [real_trace_one_sub_pow hG.1.isHermitian]
            exact sum_nonneg fun i _ => pow_nonneg (sub_nonneg.mpr (real_eig_mem_Icc hG.1 hGtr i).2) _
          have hX₁_le : (X₁ ^ (m + K + 2)).trace ≤ (n : ℝ) := by
            rw [real_trace_one_sub_pow hG₀.1.isHermitian]
            calc ∑ i : Fin n, (1 - hG₀.1.isHermitian.eigenvalues i) ^ (m + K + 2)
                ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ =>
                  pow_le_one₀ (sub_nonneg.mpr (real_eig_mem_Icc hG₀.1 hG₀tr i).2)
                    (by linarith [(real_eig_mem_Icc hG₀.1 hG₀tr i).1])
              _ = (n : ℝ) := by simp
          nlinarith [ht0.le, ht1]
  -- Head lower bound ≥ t * (n + 1) - C * t^2
  have hhead_ge : t * ((n : ℝ) + 1) - C * t ^ 2 ≤
      ∑ m ∈ range K, ((X₀ ^ (m + 2)).trace - (Xt ^ (m + 2)).trace) /
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    have hterm : ∀ m ∈ range K,
        t * ((X₀ ^ (m + 1) * (-Δ)).trace / ((m + 1 : ℕ) : ℝ)) -
        ((m + 2 : ℕ) : ℝ) * (n : ℝ) * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m * t ^ 2 ≤
        ((X₀ ^ (m + 2)).trace - (Xt ^ (m + 2)).trace) /
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := fun m _ => by
      rw [hXt_eq2]; exact trace_pow_head_term_ge X₀ Δ ht0 ht1 m
    have hsum := sum_le_sum hterm
    rw [sum_sub_distrib, ← mul_sum, ← sum_mul] at hsum
    have hdrift_mul : t * ((n : ℝ) + 1) ≤ t * ∑ m ∈ range K, (X₀ ^ (m + 1) * (-Δ)).trace / ((m + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdrift.le ht0.le
    have hC_eq : (∑ m ∈ range K, ((m + 2 : ℕ) : ℝ) * (n : ℝ) * ‖Δ‖ ^ 2 * (‖X₀‖ + ‖Δ‖) ^ m) = C := rfl
    rw [hC_eq] at hsum
    linarith only [hsum, hdrift_mul]
  have hstrict : seriesEntropy G < seriesEntropy Gt := by
    have hpos_term : 0 < t * (1 - C * t) := mul_pos ht0 (by linarith only [hCt])
    have hcomb : t * (1 - C * t) ≤ seriesEntropy Gt - seriesEntropy G := by
      have : t * (1 - C * t) = (t * ((n : ℝ) + 1) - C * t ^ 2) + -(t * (n : ℝ)) := by ring
      linarith only [this, hdiff_split, hhead_ge, htail_ge]
    linarith only [hpos_term, hcomb]
  exact absurd (hmax Gt hGt_feas) (not_le.mpr hstrict)

/-- Real symmetric matrix logarithm `matLog G := U * diag(log λ) * Uᴴ` for `G.IsHermitian`. -/
def matLog {n : ℕ} {G : RMat (Fin n)} (hG : G.IsHermitian) : RMat (Fin n) :=
  (hG.eigenvectorUnitary : RMat (Fin n)) *
    diagonal (fun i => Real.log (hG.eigenvalues i)) *
    (hG.eigenvectorUnitary : RMat (Fin n))ᴴ

theorem matLog_isHermitian {n : ℕ} {G : RMat (Fin n)} (hG : G.IsHermitian) :
    (matLog hG).IsHermitian := by
  let U : RMat (Fin n) := hG.eigenvectorUnitary
  change (U * diagonal (fun i => Real.log (hG.eigenvalues i)) * Uᴴ)ᴴ =
    U * diagonal (fun i => Real.log (hG.eigenvalues i)) * Uᴴ
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

theorem exp_matLog {n : ℕ} {G : RMat (Fin n)} (hG : G.IsHermitian)
    (hpos : ∀ i, 0 < hG.eigenvalues i) :
    NormedSpace.exp ℝ (matLog hG) = G := by
  let U : RMat (Fin n) := hG.eigenvectorUnitary
  let lam : Fin n → ℝ := hG.eigenvalues
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.property)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.property)
  have hspec : G = U * diagonal lam * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hG.spectral_theorem
  let K := matLog hG
  have hpow : ∀ m : ℕ, K ^ m = U * diagonal (fun i => (Real.log (lam i)) ^ m) * Uᴴ := by
    intro m; induction m with
    | zero => rw [pow_zero, diagonal_pow_zero, mul_one]; exact hUr.symm
    | succ m ih =>
      rw [pow_succ, ih]
      change (U * diagonal (fun i => Real.log (lam i) ^ m) * Uᴴ) *
        (U * diagonal (fun i => Real.log (lam i)) * Uᴴ) = _
      calc (U * diagonal (fun i => Real.log (lam i) ^ m) * Uᴴ) *
            (U * diagonal (fun i => Real.log (lam i)) * Uᴴ)
          = U * (diagonal (fun i => Real.log (lam i) ^ m) * (Uᴴ * U) *
              diagonal (fun i => Real.log (lam i))) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => Real.log (lam i) ^ (m + 1)) * Uᴴ := by
            rw [hUl, mul_one, diagonal_mul_diagonal]; rfl
  -- Entrywise HasSum gives (exp ℝ K) a b = G a b
  ext a b
  have h1 : HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * (K ^ m) a b) ((NormedSpace.exp ℝ K) a b) := by
    have hc : Continuous (fun A : RMat (Fin n) => A a b) :=
      (continuous_apply b).comp (continuous_apply a)
    let fHom : RMat (Fin n) →+ ℝ := { toFun := fun A => A a b, map_zero' := rfl, map_add' := fun _ _ => rfl }
    simpa [fHom, smul_eq_mul] using (NormedSpace.exp_series_hasSum_exp' K (𝕂 := ℝ)).map fHom hc
  have hterm : ∀ m : ℕ, (m.factorial : ℝ)⁻¹ * (K ^ m) a b =
      ∑ i : Fin n, U a i * U b i * ((m.factorial : ℝ)⁻¹ * (Real.log (lam i)) ^ m) := fun m => by
    rw [hpow m, Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_diagonal, conjTranspose_apply, star_trivial]; ring
  simp_rw [hterm] at h1
  have h2 : HasSum (fun m : ℕ => ∑ i : Fin n, U a i * U b i * ((m.factorial : ℝ)⁻¹ * (Real.log (lam i)) ^ m))
      (∑ i : Fin n, U a i * U b i * lam i) := by
    refine hasSum_sum fun i _ => ?_
    have hs := (NormedSpace.exp_series_hasSum_exp' (Real.log (lam i)) (𝕂 := ℝ)).mul_left (U a i * U b i)
    rw [← Real.exp_eq_exp_ℝ, Real.exp_log (hpos i)] at hs
    simpa [smul_eq_mul] using hs
  rw [h1.unique h2, hspec, Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_diagonal, conjTranspose_apply, star_trivial]; ring

/-- Directional derivative of `seriesEntropy` at a strictly positive-definite trace-1 matrix `G`
along any trace-zero symmetric direction `Δ` is `-Tr((matLog G) * Δ)`. -/
private theorem directional_deriv_entropy {n : ℕ} {G Δ : RMat (Fin n)}
    (hG : G.PosSemidef) (hGtr : G.trace = 1) (hpos : ∀ i, 0 < hG.isHermitian.eigenvalues i)
    (hΔ_sym : Δ.IsHermitian) (hΔ_tr : Δ.trace = 0)
    (hfeas : ∃ t₀ > 0, ∀ t ∈ Set.Icc (0 : ℝ) t₀, (G + t • Δ).PosSemidef ∧
      seriesEntropy (G + t • Δ) ≤ seriesEntropy G) :
    0 ≤ (matLog hG.isHermitian * Δ).trace := by
  obtain ⟨t₀, ht₀, hft⟩ := hfeas
  let X₀ : RMat (Fin n) := 1 - G
  let U : RMat (Fin n) := hG.isHermitian.eigenvectorUnitary
  let lam : Fin n → ℝ := hG.isHermitian.eigenvalues
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hG.isHermitian.eigenvectorUnitary.property)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hG.isHermitian.eigenvectorUnitary.property)
  have hspec : G = U * diagonal lam * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hG.isHermitian.spectral_theorem
  have hX₀_pow : ∀ k : ℕ, X₀ ^ k = U * diagonal (fun i => (1 - lam i) ^ k) * Uᴴ := by
    intro k
    have h1G : X₀ = U * diagonal (fun i => 1 - lam i) * Uᴴ := by
      calc X₀ = U * 1 * Uᴴ - U * diagonal lam * Uᴴ := by dsimp [X₀]; rw [mul_one, hUr]; congr 1
        _ = U * (1 - diagonal lam) * Uᴴ := by rw [← sub_mul, ← mul_sub]
        _ = U * diagonal (fun i => 1 - lam i) * Uᴴ := by
          congr 2; ext a b
          by_cases h : a = b
          · subst h; simp
          · simp [Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
    induction k with
    | zero => rw [pow_zero, diagonal_pow_zero, mul_one]; exact hUr.symm
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs => rw [h1G]
      calc (U * diagonal (fun i => (1 - lam i) ^ k) * Uᴴ) * (U * diagonal (fun i => 1 - lam i) * Uᴴ)
          = U * (diagonal (fun i => (1 - lam i) ^ k) * (Uᴴ * U) * diagonal (fun i => 1 - lam i)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => (1 - lam i) ^ (k + 1)) * Uᴴ := by
            rw [hUl, mul_one, diagonal_mul_diagonal]; rfl
  -- Exact identity: HasSum (fun m => Tr(X₀^(m+1) * Δ) / (m+1)) (-Tr((matLog hG) * Δ))
  have hlin_sum : HasSum (fun m : ℕ => (X₀ ^ (m + 1) * Δ).trace / ((m + 1 : ℕ) : ℝ))
      (-((matLog hG.isHermitian * Δ).trace)) := by
    have hterm : ∀ m : ℕ, (X₀ ^ (m + 1) * Δ).trace / ((m + 1 : ℕ) : ℝ) =
        ∑ i : Fin n, (Uᴴ * Δ * U) i i * ((1 - lam i) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := fun m => by
      rw [hX₀_pow (m + 1)]
      have h1 : (U * diagonal (fun i => (1 - lam i) ^ (m + 1)) * Uᴴ * Δ).trace =
          (diagonal (fun i => (1 - lam i) ^ (m + 1)) * (Uᴴ * Δ * U)).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm U]; simp only [Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag, diagonal_mul, sum_div]
      refine sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    have hsum : HasSum (fun m : ℕ => ∑ i : Fin n, (Uᴴ * Δ * U) i i * ((1 - lam i) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)))
        (∑ i : Fin n, (Uᴴ * Δ * U) i i * (-Real.log (lam i))) := by
      refine hasSum_sum fun i _ => ?_
      have hli0 := hpos i
      have hli1 := (real_eig_mem_Icc hG hGtr i).2
      have hs := (Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - lam i) (by
        rw [abs_of_nonneg (sub_nonneg.mpr hli1)]; linarith)).mul_left ((Uᴴ * Δ * U) i i)
      simpa [sub_sub_cancel] using hs
    have htarget : ∑ i : Fin n, (Uᴴ * Δ * U) i i * (-Real.log (lam i)) =
        -((matLog hG.isHermitian * Δ).trace) := by
      unfold matLog
      have h1 : (U * diagonal (fun i => Real.log (lam i)) * Uᴴ * Δ).trace =
          (diagonal (fun i => Real.log (lam i)) * (Uᴴ * Δ * U)).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm U]; simp only [Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag, diagonal_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => by ring
    rwa [htarget] at hsum
  -- Spectral radius r < 1 of X₀; instead of operator norm (which may exceed r in L∞),
  -- conjugate to diagonal form or bound ‖X₀^m‖ ≤ C_n * r^m!
  -- Wait: for ANY A : RMat (Fin n), ‖U * D * Uᴴ‖ ≤ ‖U‖ * ‖Uᴴ‖ * max_i |D_i|!
  -- Even simpler: use finite-truncation + trace_pow_convex? No, we need upper bound on Tr(X_t^k) for k ≥ K!
  -- Wait: since X₀ = U * diag(1 - λ) * Uᴴ with 0 ≤ 1 - λ_i ≤ r < 1, for ANY k ≥ 0:
  -- ‖X₀^k‖ ≤ ‖U‖ * ‖Uᴴ‖ * r^k, AND EVEN BETTER: conjugate EVERY matrix by U!
  -- Wait: Tr((X₀ - t Δ)^k) = Tr((D₀ - t Δ̃)^k) where D₀ = diag(1 - λ) and Δ̃ = Uᴴ Δ U!
  -- And the L∞ operator norm of a DIAGONAL matrix D₀ is EXACTLY max_i |1 - λ_i| = r < 1!!
  -- MIND BLOWN!! ‖diagonal (1 - λ)‖_∞ = max_i |1 - λ_i| ≤ r < 1!!
  let D₀ : RMat (Fin n) := diagonal (fun i => 1 - lam i)
  let Δ' : RMat (Fin n) := Uᴴ * Δ * U
  have htr_conj : ∀ (t : ℝ) (k : ℕ), ((1 - (G + t • Δ)) ^ k).trace = ((D₀ + (-t) • Δ') ^ k).trace := by
    intro t k
    have h1 : 1 - (G + t • Δ) = U * (D₀ + (-t) • Δ') * Uᴴ := by
      have hX : 1 - G = U * D₀ * Uᴴ := by
        calc 1 - G = U * 1 * Uᴴ - U * diagonal lam * Uᴴ := by rw [mul_one, hUr]; congr 1
          _ = U * (1 - diagonal lam) * Uᴴ := by rw [← sub_mul, ← mul_sub]
          _ = U * D₀ * Uᴴ := by
            congr 2; ext a b
            by_cases h : a = b
            · subst h; simp [D₀]
            · simp [D₀, Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
      have hΔ' : U * Δ' * Uᴴ = Δ := by
        calc U * (Uᴴ * Δ * U) * Uᴴ = (U * Uᴴ) * Δ * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
          _ = Δ := by rw [hUr, one_mul, mul_one]
      calc 1 - (G + t • Δ) = (1 - G) + (-t) • Δ := by rw [sub_add_eq_sub_sub, sub_eq_add_neg, ← neg_smul]
        _ = U * D₀ * Uᴴ + (-t) • (U * Δ' * Uᴴ) := by rw [hX, hΔ']
        _ = U * (D₀ + (-t) • Δ') * Uᴴ := by
          rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    have hpow : ∀ m : ℕ, (1 - (G + t • Δ)) ^ m = U * (D₀ + (-t) • Δ') ^ m * Uᴴ := by
      intro m; induction m with
      | zero => rw [pow_zero, pow_zero, mul_one]; exact hUr.symm
      | succ m ih =>
        rw [pow_succ, pow_succ, ih]
        conv_lhs => rw [h1]
        calc (U * (D₀ + (-t) • Δ') ^ m * Uᴴ) * (U * (D₀ + (-t) • Δ') * Uᴴ)
            = U * ((D₀ + (-t) • Δ') ^ m * (Uᴴ * U) * (D₀ + (-t) • Δ')) * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * ((D₀ + (-t) • Δ') ^ m * (D₀ + (-t) • Δ')) * Uᴴ := by rw [hUl, mul_one]
    rw [hpow k, trace_mul_cycle, hUl, one_mul]
  -- Bound ‖D₀‖ < 1!
  have hD₀_lt1 : ‖D₀‖ < 1 := by
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : D₀ = 0 := by ext i; exact Fin.elim0 i
      rw [h0, norm_zero]; norm_num
    · have hne : (univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, mem_univ _⟩
      let r : ℝ := univ.sup' hne fun i => 1 - lam i
      have hr_lt1 : r < 1 := by
        rw [Finset.sup'_lt_iff]; intro i _; linarith [hpos i]
      have hr_nn : 0 ≤ r := by
        obtain ⟨i₀, hi₀⟩ := hne
        exact (sub_nonneg.mpr (real_eig_mem_Icc hG hGtr i₀).2).trans
          (Finset.le_sup' (f := fun i : Fin n => 1 - lam i) hi₀)
      have hnorm_le : ‖D₀‖ ≤ r := by
        rw [Matrix.linfty_opNorm_def, ← Real.coe_toNNReal r hr_nn, NNReal.coe_le_coe]
        refine Finset.sup_le fun i _ => ?_
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr_nn, NNReal.coe_sum]
        have hrow : ∑ j : Fin n, (‖D₀ i j‖₊ : ℝ) = 1 - lam i := by
          rw [sum_eq_single i]
          · simp only [coe_nnnorm, D₀, diagonal_apply_eq]
            rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (real_eig_mem_Icc hG hGtr i).2)]
          · intro j _ hji; simp [D₀, diagonal_apply_ne _ (Ne.symm hji)]
          · simp
        rw [hrow]
        exact Finset.le_sup' (f := fun i : Fin n => 1 - lam i) (mem_univ i)
      exact lt_of_le_of_lt hnorm_le hr_lt1
  let ρ : ℝ := (‖D₀‖ + 1) / 2
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; linarith [norm_nonneg D₀]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
  let t₁ : ℝ := min t₀ ((1 - ‖D₀‖) / (2 * (‖Δ'‖ + 1)))
  have ht₁_pos : 0 < t₁ := lt_min ht₀ (div_pos (by linarith) (by positivity))
  -- For every t ∈ (0, t₁], seriesEntropy (G + t Δ) - seriesEntropy G ≥ -t Tr((matLog G) Δ) - C₂ t²
  let C₂ : ℝ := 2 * (n : ℝ) * ‖Δ'‖ ^ 2 / (1 - ρ)
  have hC₂_nn : 0 ≤ C₂ := div_nonneg (by positivity) (by linarith)
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) t₁,
      -(t * (matLog hG.isHermitian * Δ).trace) - C₂ * t ^ 2 ≤ 0 := by
    intro t ⟨ht_pos, ht_le⟩
    have ht_feas := hft t ⟨ht_pos.le, ht_le.trans (min_le_left _ _)⟩
    have hGt_tr : (G + t • Δ).trace = 1 := by
      rw [trace_add, trace_smul, smul_eq_mul, hGtr, hΔ_tr, mul_zero, add_zero]
    have hSG := seriesEntropy_hasSum hG hGtr
    have hSGt := seriesEntropy_hasSum ht_feas.1 hGt_tr
    have hρ_ge : ‖D₀‖ + |-t| * ‖Δ'‖ ≤ ρ := by
      rw [abs_neg, abs_of_pos ht_pos]
      have ht_b : t ≤ (1 - ‖D₀‖) / (2 * (‖Δ'‖ + 1)) := ht_le.trans (min_le_right _ _)
      have h1 : t * ‖Δ'‖ ≤ (1 - ‖D₀‖) / 2 := by
        calc t * ‖Δ'‖ ≤ (1 - ‖D₀‖) / (2 * (‖Δ'‖ + 1)) * ‖Δ'‖ :=
              mul_le_mul_of_nonneg_right ht_b (norm_nonneg _)
          _ ≤ (1 - ‖D₀‖) / 2 := by
              rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
              nlinarith [norm_nonneg Δ']
      dsimp only [ρ]; linarith
    -- Termwise upper bound on Tr((1 - (G + t Δ))^(m+2)) - Tr(X₀^(m+2))
    have hterm_le : ∀ m : ℕ,
        (((1 - (G + t • Δ)) ^ (m + 2)).trace - (X₀ ^ (m + 2)).trace) /
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤
        -(t * ((X₀ ^ (m + 1) * Δ).trace / ((m + 1 : ℕ) : ℝ))) +
        (2 * (n : ℝ) * ‖Δ'‖ ^ 2 * t ^ 2) * ρ ^ m := by
      intro m
      let k := m + 2
      have hrem := mat_pow_taylor2 D₀ Δ' (-t) k (by omega)
      have htr_rem := (abs_trace_le_mul_norm _).trans (mul_le_mul_of_nonneg_left hrem (Nat.cast_nonneg n))
      rw [trace_sub, trace_sub, trace_smul, smul_eq_mul, trace_pow_linear D₀ Δ' k (by omega)] at htr_rem
      have hD₀_tr : (D₀ ^ k).trace = (X₀ ^ k).trace := by
        have := htr_conj 0 k
        simpa [X₀] using this.symm
      have hDΔ_tr : (D₀ ^ (m + 1) * Δ').trace = (X₀ ^ (m + 1) * Δ).trace := by
        rw [hX₀_pow (m + 1)]
        have h1 : (U * diagonal (fun i => (1 - lam i) ^ (m + 1)) * Uᴴ * Δ).trace =
            (diagonal (fun i => (1 - lam i) ^ (m + 1)) * Δ').trace := by
          dsimp [Δ']; rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm U]; simp only [Matrix.mul_assoc]
        have hDpow : ∀ s : ℕ, D₀ ^ s = diagonal (fun i => (1 - lam i) ^ s) := by
          intro s; induction s with
          | zero => rw [pow_zero, diagonal_pow_zero]
          | succ s ih => rw [pow_succ, ih, diagonal_mul_diagonal]; rfl
        rw [h1, hDpow (m + 1)]
      rw [← htr_conj t k, hD₀_tr, show k - 1 = m + 1 by omega, hDΔ_tr, neg_sq] at htr_rem
      have h1 := (le_abs_self _).trans htr_rem
      have hpow_ρ : (‖D₀‖ + |-t| * ‖Δ'‖) ^ m ≤ ρ ^ m := pow_le_pow_left₀ (by positivity) hρ_ge m
      have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have h2 : ((1 - (G + t • Δ)) ^ k).trace - (X₀ ^ k).trace ≤
          -(t * ((k : ℝ) * (X₀ ^ (m + 1) * Δ).trace)) +
          (n : ℝ) * ((k : ℝ) ^ 2 * t ^ 2 * ‖Δ'‖ ^ 2 * ρ ^ m) := by
        have hm1 : (n : ℝ) * ((k : ℝ) ^ 2 * t ^ 2 * ‖Δ'‖ ^ 2 * (‖D₀‖ + |-t| * ‖Δ'‖) ^ m) ≤
            (n : ℝ) * ((k : ℝ) ^ 2 * t ^ 2 * ‖Δ'‖ ^ 2 * ρ ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_ρ (by positivity)) (by positivity)
        have h1' : ((1 - (G + t • Δ)) ^ k).trace - (X₀ ^ k).trace -
            (-t) * ((k : ℝ) * (X₀ ^ (m + 1) * Δ).trace) ≤
            (n : ℝ) * ((k : ℝ) ^ 2 * t ^ 2 * ‖Δ'‖ ^ 2 * ρ ^ m) := by
          simpa [k] using h1.trans hm1
        linarith
      have hdiv := div_le_div_of_nonneg_right h2 (mul_pos hpos2 hpos1).le
      have hle_ratio : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hpos1]; push_cast; linarith
      have hsplit : (-(t * ((k : ℝ) * (X₀ ^ (m + 1) * Δ).trace)) +
            (n : ℝ) * ((k : ℝ) ^ 2 * t ^ 2 * ‖Δ'‖ ^ 2 * ρ ^ m)) /
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
          -(t * ((X₀ ^ (m + 1) * Δ).trace / ((m + 1 : ℕ) : ℝ))) +
          (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((n : ℝ) * ‖Δ'‖ ^ 2 * t ^ 2 * ρ ^ m) := by
        dsimp only [k]; field_simp [hpos1.ne', hpos2.ne']
      have hnn_rhs : 0 ≤ (n : ℝ) * ‖Δ'‖ ^ 2 * t ^ 2 * ρ ^ m := by positivity
      have hbound_r : (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * ((n : ℝ) * ‖Δ'‖ ^ 2 * t ^ 2 * ρ ^ m) ≤
          2 * ((n : ℝ) * ‖Δ'‖ ^ 2 * t ^ 2 * ρ ^ m) :=
        mul_le_mul_of_nonneg_right hle_ratio hnn_rhs
      have hsimp : (-(t * ((k : ℝ) * (X₀ ^ (m + 1) * Δ).trace)) +
            (n : ℝ) * ((k : ℝ) ^ 2 * t ^ 2 * ‖Δ'‖ ^ 2 * ρ ^ m)) /
            (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤
          -(t * ((X₀ ^ (m + 1) * Δ).trace / ((m + 1 : ℕ) : ℝ))) +
            (2 * (n : ℝ) * ‖Δ'‖ ^ 2 * t ^ 2) * ρ ^ m := by
        rw [hsplit]; linarith
      exact hdiv.trans hsimp
    -- Sum hterm_le over m : ℕ
    have hLHS_has : HasSum (fun m : ℕ => (((1 - (G + t • Δ)) ^ (m + 2)).trace - (X₀ ^ (m + 2)).trace) /
        (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)))
        (seriesEntropy G - seriesEntropy (G + t • Δ)) := by
      have hs := hSGt.sub hSG
      have hval : (((n : ℝ) - 1) - vNEntropy (toComplex_posSemidef ht_feas.1).isHermitian) -
          (((n : ℝ) - 1) - vNEntropy (toComplex_posSemidef hG).isHermitian) =
          seriesEntropy G - seriesEntropy (G + t • Δ) := by
        rw [← seriesEntropy_eq_vNEntropy ht_feas.1 hGt_tr, ← seriesEntropy_eq_vNEntropy hG hGtr]; ring
      rw [hval] at hs
      refine hs.congr_fun fun m => by dsimp [X₀]; ring
    have hRHS_has : HasSum (fun m : ℕ => -(t * ((X₀ ^ (m + 1) * Δ).trace / ((m + 1 : ℕ) : ℝ))) +
        (2 * (n : ℝ) * ‖Δ'‖ ^ 2 * t ^ 2) * ρ ^ m)
        (t * (matLog hG.isHermitian * Δ).trace + C₂ * t ^ 2) := by
      have h1 := (hlin_sum.mul_left t).neg
      have h2 := (hasSum_geometric_of_lt_one hρ_nn hρ_lt1).mul_left (2 * (n : ℝ) * ‖Δ'‖ ^ 2 * t ^ 2)
      have h3 := h1.add h2
      have hval : -(t * -((matLog hG.isHermitian * Δ).trace)) +
          (2 * (n : ℝ) * ‖Δ'‖ ^ 2 * t ^ 2) * (1 - ρ)⁻¹ =
          t * (matLog hG.isHermitian * Δ).trace + C₂ * t ^ 2 := by
        dsimp only [C₂]; rw [div_eq_mul_inv]; ring
      rwa [hval] at h3
    have hsum_le := hasSum_le hterm_le hLHS_has hRHS_has
    have hnonneg : 0 ≤ seriesEntropy G - seriesEntropy (G + t • Δ) := sub_nonneg.mpr ht_feas.2
    linarith
  -- Divide by t > 0 and let t → 0⁺
  by_contra hneg
  push_neg at hneg
  let t : ℝ := min t₁ (-(matLog hG.isHermitian * Δ).trace / (2 * (C₂ + 1)))
  have ht_pos : 0 < t := lt_min ht₁_pos (div_pos (by linarith) (by positivity))
  have hb := hbound t ⟨ht_pos, min_le_left _ _⟩
  have ht_le2 : t ≤ -(matLog hG.isHermitian * Δ).trace / (2 * (C₂ + 1)) := min_le_right _ _
  have h1 : C₂ * t ≤ -(matLog hG.isHermitian * Δ).trace / 2 := by
    calc C₂ * t ≤ C₂ * (-(matLog hG.isHermitian * Δ).trace / (2 * (C₂ + 1))) :=
          mul_le_mul_of_nonneg_left ht_le2 hC₂_nn
      _ ≤ -(matLog hG.isHermitian * Δ).trace / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          nlinarith
  nlinarith

/-- Symmetric off-diagonal elementary basis matrix `E_{ij} + E_{ji}` for `i ≠ j`. -/
private def symOffDiag {n : ℕ} (i j : Fin n) : RMat (Fin n) :=
  Matrix.of fun a b => (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0)

private theorem symOffDiag_isHermitian {n : ℕ} (i j : Fin n) :
    (symOffDiag i j).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, star_trivial, symOffDiag, of_apply]
  have h1 : (b = i ∧ a = j) ↔ (a = j ∧ b = i) := and_comm
  have h2 : (b = j ∧ a = i) ↔ (a = i ∧ b = j) := and_comm
  simp only [h1, h2]
  ring

private theorem isHermitian_smul_real {n : ℕ} {A : RMat (Fin n)} (hA : A.IsHermitian) (t : ℝ) :
    (t • A).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, smul_apply, smul_eq_mul, star_trivial]
  have := congrFun (congrFun hA.eq a) b
  simpa [conjTranspose_apply] using congrArg (t * ·) this

private theorem symOffDiag_trace {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (symOffDiag i j).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, symOffDiag, of_apply]
  refine sum_eq_zero fun a _ => ?_
  have h1 : ¬ (a = i ∧ a = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
  have h2 : ¬ (a = j ∧ a = i) := fun ⟨h1, h2⟩ => hij (h2.symm.trans h1)
  simp [h1, h2]

private theorem trace_mul_symOffDiag {n : ℕ} {K : RMat (Fin n)} (hK : K.IsHermitian)
    (i j : Fin n) :
    (K * symOffDiag i j).trace = 2 * K i j := by
  have hKji : K j i = K i j := by
    have := congrFun (congrFun hK.eq i) j
    simpa [conjTranspose_apply] using this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, symOffDiag, of_apply, mul_add,
    sum_add_distrib]
  have hA : ∑ a : Fin n, ∑ b : Fin n, K a b * (if b = i ∧ a = j then (1 : ℝ) else 0) = K j i := by
    rw [sum_eq_single j]
    · rw [sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · simp
    · intro a _ haj; refine sum_eq_zero fun b _ => by simp [haj]
    · simp
  have hB : ∑ a : Fin n, ∑ b : Fin n, K a b * (if b = j ∧ a = i then (1 : ℝ) else 0) = K i j := by
    rw [sum_eq_single i]
    · rw [sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · simp
    · intro a _ hai; refine sum_eq_zero fun b _ => by simp [hai]
    · simp
  rw [hA, hB, hKji]; ring

/-- **KKT Optimality & Entrywise Nonnegativity** of any maximizer `G_* ∈ Feasible p c`. -/
theorem maximizer_kkt {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (hc_sym : ∀ i j, c i j = c j i) (hc_lt1 : ∀ i j, i ≠ j → c i j < 1)
    {G : RMat (Fin n)} (hG : G ∈ Feasible p c)
    (hmax : ∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) :
    let K := matLog hG.1.isHermitian
    (∀ i, 0 < hG.1.isHermitian.eigenvalues i) ∧
    (∀ i j, i ≠ j → 0 ≤ K i j) ∧
    (∀ i j, i ≠ j → K i j * (G i j - Real.sqrt (p i * p j) * c i j) = 0) ∧
    (∀ i j, 0 ≤ G i j) := by
  intro K
  have hGtr : G.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag]; rw [sum_congr rfl fun i _ => hG.2.1 i, hp_sum]
  have hpos := maximizer_pos_eigenvalues hp_pos hp_sum hc_lt1 hG hmax
  -- Minimum eigenvalue μ_min > 0
  have hne : (univ : Finset (Fin n)).Nonempty := univ_nonempty
  let μmin : ℝ := univ.inf' hne hG.1.isHermitian.eigenvalues
  have hμmin : 0 < μmin := by rw [Finset.lt_inf'_iff]; exact fun i _ => hpos i
  have hG_lb : ∀ x : Fin n → ℝ, μmin * (∑ a, (x a) ^ 2) ≤ x ⬝ᵥ G.mulVec x := by
    intro x
    let U : RMat (Fin n) := hG.1.isHermitian.eigenvectorUnitary
    let lamG : Fin n → ℝ := hG.1.isHermitian.eigenvalues
    have hUr : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hG.1.isHermitian.eigenvectorUnitary.property)
    have hspec : G = U * diagonal lamG * Uᴴ := by
      simpa [U, lamG, Matrix.star_eq_conjTranspose] using hG.1.isHermitian.spectral_theorem
    let u : Fin n → ℝ := Uᴴ.mulVec x
    have hu_norm : ∑ a, (u a) ^ 2 = ∑ a, (x a) ^ 2 := by
      have h1 : u ⬝ᵥ u = x ⬝ᵥ x := by
        calc u ⬝ᵥ u = (x ᵥ* U) ⬝ᵥ (Uᴴ.mulVec x) := by
              congr 1; ext r; simp only [u, mulVec, vecMul, dotProduct, conjTranspose_apply, star_trivial]
              exact sum_congr rfl fun a _ => mul_comm _ _
          _ = x ⬝ᵥ ((U * Uᴴ).mulVec x) := by rw [← dotProduct_mulVec, mulVec_mulVec]
          _ = x ⬝ᵥ x := by rw [hUr, one_mulVec]
      simpa [dotProduct, sq] using h1
    have hq : x ⬝ᵥ G.mulVec x = ∑ a, lamG a * (u a) ^ 2 := by
      rw [hspec]
      have h1 : (U * diagonal lamG * Uᴴ).mulVec x =
          U.mulVec ((diagonal lamG).mulVec u) := by
        simp [u, mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, dotProduct_mulVec]
      have h2 : x ᵥ* U = u := by
        ext r; simp only [u, mulVec, vecMul, dotProduct, conjTranspose_apply, star_trivial]
        exact sum_congr rfl fun a _ => mul_comm _ _
      rw [h2]; simp only [dotProduct, mulVec_diagonal]
      exact sum_congr rfl fun a _ => by ring
    rw [hq, ← hu_norm, mul_sum]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (Finset.inf'_le _ (mem_univ a)) (sq_nonneg _)
  -- Quadratic form of symOffDiag i j is bounded by 2 * ∑ x²
  have hsym_quad : ∀ (i j : Fin n) (x : Fin n → ℝ),
      |x ⬝ᵥ (symOffDiag i j).mulVec x| ≤ 2 * ∑ a : Fin n, (x a) ^ 2 := by
    intro i j x
    have heq : x ⬝ᵥ (symOffDiag i j).mulVec x = 2 * x i * x j := by
      simp only [dotProduct, mulVec, symOffDiag, of_apply, add_mul, mul_add, sum_add_distrib]
      have hA : ∑ a : Fin n, ∑ b : Fin n, x a * ((if a = i ∧ b = j then (1 : ℝ) else 0) * x b) = x i * x j := by
        rw [sum_eq_single i]
        · rw [sum_eq_single j]
          · simp
          · intro b _ hbj; simp [hbj]
          · simp
        · intro a _ hai; refine sum_eq_zero fun b _ => by simp [hai]
        · simp
      have hB : ∑ a : Fin n, ∑ b : Fin n, x a * ((if a = j ∧ b = i then (1 : ℝ) else 0) * x b) = x j * x i := by
        rw [sum_eq_single j]
        · rw [sum_eq_single i]
          · simp
          · intro b _ hbi; simp [hbi]
          · simp
        · intro a _ haj; refine sum_eq_zero fun b _ => by simp [haj]
        · simp
      simp_rw [mul_sum]
      rw [hA, hB]; ring
    rw [heq]
    have h1 : |2 * x i * x j| ≤ (x i) ^ 2 + (x j) ^ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
    have hxi : (x i) ^ 2 ≤ ∑ a : Fin n, (x a) ^ 2 := single_le_sum (f := fun a => (x a) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    have hxj : (x j) ^ 2 ≤ ∑ a : Fin n, (x a) ^ 2 := single_le_sum (f := fun a => (x a) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    linarith
  -- Step A: K i j ≥ 0 for all i ≠ j
  have hK_off : ∀ i j : Fin n, i ≠ j → 0 ≤ K i j := by
    intro i j hij
    let Δ := symOffDiag i j
    have hderiv := directional_deriv_entropy hG.1 hGtr hpos (symOffDiag_isHermitian i j)
      (symOffDiag_trace hij) ⟨μmin / 2, by linarith, fun t ⟨ht0, ht1⟩ => ?_⟩
    · rw [trace_mul_symOffDiag (matLog_isHermitian hG.1.isHermitian) i j] at hderiv
      linarith
    · have hpsd : (G + t • Δ).PosSemidef := by
        refine ⟨hG.1.isHermitian.add (isHermitian_smul_real (symOffDiag_isHermitian i j) t), fun x => ?_⟩
        rw [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have h1 := hG_lb x
        have h2 := (abs_le.mp (hsym_quad i j x)).1
        have h3 : 0 ≤ ∑ a : Fin n, (x a) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hfeas : G + t • Δ ∈ Feasible p c := by
        refine ⟨hpsd, fun a => ?_, fun a b hab => ?_⟩
        · have h1 : ¬ (a = i ∧ a = j) := fun ⟨ha1, ha2⟩ => hij (ha1.symm.trans ha2)
          have h2 : ¬ (a = j ∧ a = i) := fun ⟨ha1, ha2⟩ => hij (ha2.symm.trans ha1)
          simp [Δ, symOffDiag, h1, h2, hG.2.1 a]
        · have hΔ_nn : 0 ≤ Δ a b := by dsimp [Δ, symOffDiag]; split_ifs <;> norm_num
          have h1 := hG.2.2 a b hab
          simp only [add_apply, smul_apply, smul_eq_mul]
          nlinarith
      exact ⟨hpsd, hmax _ hfeas⟩
  -- Step B: Complementary slackness K i j * (G i j - b i j) = 0
  have hK_slack : ∀ i j : Fin n, i ≠ j → K i j * (G i j - Real.sqrt (p i * p j) * c i j) = 0 := by
    intro i j hij
    have hge := hG.2.2 i j hij
    rcases hge.eq_or_lt with heq | hstrict
    · rw [← heq, sub_self, mul_zero]
    · -- Slack edge: both +Δ and -Δ are feasible for small t > 0!
      have hji_strict : Real.sqrt (p j * p i) * c j i < G j i := by
        have hGsym : G j i = G i j := by
          have := congrFun (congrFun hG.1.isHermitian.eq i) j
          simpa [conjTranspose_apply] using this
        rw [hGsym, mul_comm (p j) (p i), hc_sym j i]; exact hstrict
      let slack := G i j - Real.sqrt (p i * p j) * c i j
      have hslack : 0 < slack := sub_pos.mpr hstrict
      let Δ := -symOffDiag i j
      have hΔ_sym : Δ.IsHermitian := (symOffDiag_isHermitian i j).neg
      have hΔ_tr : Δ.trace = 0 := by rw [trace_neg, symOffDiag_trace hij, neg_zero]
      have hderiv := directional_deriv_entropy hG.1 hGtr hpos hΔ_sym hΔ_tr
        ⟨min (μmin / 2) slack, lt_min (by linarith) hslack, fun t ⟨ht0, ht1⟩ => ?_⟩
      · have htr : (K * Δ).trace = -(2 * K i j) := by
          dsimp [Δ]; rw [mul_neg, trace_neg, trace_mul_symOffDiag (matLog_isHermitian hG.1.isHermitian) i j]
        rw [htr] at hderiv
        have hK0 : K i j = 0 := le_antisymm (by linarith) (hK_off i j hij)
        rw [hK0, zero_mul]
      · have ht_μ : t ≤ μmin / 2 := ht1.trans (min_le_left _ _)
        have ht_sl : t ≤ slack := ht1.trans (min_le_right _ _)
        have hpsd : (G + t • Δ).PosSemidef := by
          refine ⟨hG.1.isHermitian.add (isHermitian_smul_real hΔ_sym t), fun x => ?_⟩
          rw [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
          have h1 := hG_lb x
          have h2 : x ⬝ᵥ Δ.mulVec x = -(x ⬝ᵥ (symOffDiag i j).mulVec x) := by
            dsimp [Δ]; simp [neg_mulVec, dotProduct_neg]
          have h3 := (abs_le.mp (hsym_quad i j x)).2
          have h4 : 0 ≤ ∑ a : Fin n, (x a) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
          rw [h2]; nlinarith
        have hfeas : G + t • Δ ∈ Feasible p c := by
          refine ⟨hpsd, fun a => ?_, fun a b hab => ?_⟩
          · have h1 : ¬ (a = i ∧ a = j) := fun ⟨ha1, ha2⟩ => hij (ha1.symm.trans ha2)
            have h2 : ¬ (a = j ∧ a = i) := fun ⟨ha1, ha2⟩ => hij (ha2.symm.trans ha1)
            simp [Δ, symOffDiag, h1, h2, hG.2.1 a]
          · simp only [add_apply, smul_apply, smul_eq_mul, Δ, neg_apply, symOffDiag, of_apply]
            by_cases h1 : a = i ∧ b = j
            · rcases h1 with ⟨ha, hb⟩
              rw [ha, hb]
              have h2 : ¬ (i = j ∧ j = i) := fun ⟨h, _⟩ => hij h
              simp only [true_and, h2, ↓reduceIte, add_zero]
              dsimp only [slack] at ht_sl; linarith
            · by_cases h2 : a = j ∧ b = i
              · rcases h2 with ⟨ha, hb⟩
                rw [ha, hb]
                have h1' : ¬ (j = i ∧ i = j) := fun ⟨h, _⟩ => hij h.symm
                simp only [h1', true_and, ↓reduceIte, zero_add]
                have hGsym : G j i = G i j := by
                  have := congrFun (congrFun hG.1.isHermitian.eq i) j
                  simpa [conjTranspose_apply] using this
                rw [hGsym, mul_comm (p j) (p i), hc_sym j i]
                dsimp only [slack] at ht_sl; linarith
              · simp only [h1, h2, ↓reduceIte, add_zero, neg_zero, mul_zero, add_zero]
                exact hG.2.2 a b hab
        exact ⟨hpsd, hmax _ hfeas⟩
  -- Step C: Entrywise nonnegativity of G = exp ℝ K (shifted by a • 1 with K + a • 1 ≥ 0 entrywise)
  have hG_nn : ∀ i j : Fin n, 0 ≤ G i j := by
    let a : ℝ := ∑ k : Fin n, |K k k|
    have ha_ge : ∀ k, 0 ≤ K k k + a := fun k => by
      have h1 : |K k k| ≤ a := single_le_sum (f := fun l => |K l l|) (fun _ _ => abs_nonneg _) (mem_univ k)
      linarith [neg_abs_le (K k k)]
    let Ks : RMat (Fin n) := K + a • 1
    have hKs_nn : ∀ i j, 0 ≤ Ks i j := by
      intro i j
      by_cases h : i = j
      · subst h; simp only [Ks, add_apply, smul_apply, one_apply_eq, smul_eq_mul, mul_one]; exact ha_ge i
      · simp only [Ks, add_apply, smul_apply, one_apply_ne h, smul_eq_mul, mul_zero, add_zero]; exact hK_off i j h
    have hpow_nn : ∀ m : ℕ, ∀ i j : Fin n, 0 ≤ (Ks ^ m) i j := by
      intro m; induction m with
      | zero => intro i j; by_cases h : i = j <;> simp [h]
      | succ m ih =>
        intro i j; rw [pow_succ, Matrix.mul_apply]
        exact sum_nonneg fun l _ => mul_nonneg (ih i l) (hKs_nn l j)
    have hexp_nn : ∀ i j : Fin n, 0 ≤ (NormedSpace.exp ℝ Ks) i j := by
      intro i j
      have hhas : HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ * (Ks ^ m) i j) ((NormedSpace.exp ℝ Ks) i j) := by
        have hc : Continuous (fun A : RMat (Fin n) => A i j) := (continuous_apply j).comp (continuous_apply i)
        let fHom : RMat (Fin n) →+ ℝ := { toFun := fun A => A i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
        simpa [fHom, smul_eq_mul] using (NormedSpace.exp_series_hasSum_exp' Ks (𝕂 := ℝ)).map fHom hc
      exact hhas.nonneg fun m => mul_nonneg (by positivity) (hpow_nn m i j)
    have hcomm : Commute K (a • (1 : RMat (Fin n))) := by
      simp [Commute, SemiconjBy]
    have hexp_shift : NormedSpace.exp ℝ Ks = (Real.exp a) • G := by
      rw [NormedSpace.exp_add_of_commute (𝕂 := ℝ) hcomm]
      have hsmul : NormedSpace.exp ℝ (a • (1 : RMat (Fin n))) = (Real.exp a) • (1 : RMat (Fin n)) := by
        have h1 := NormedSpace.exp_series_hasSum_exp' (a • (1 : RMat (Fin n))) (𝕂 := ℝ)
        have h2 := NormedSpace.exp_series_hasSum_exp' a (𝕂 := ℝ)
        have hc : Continuous (fun x : ℝ => x • (1 : RMat (Fin n))) := continuous_id.smul continuous_const
        let sHom : ℝ →+ RMat (Fin n) := { toFun := fun x => x • 1, map_zero' := zero_smul _ _, map_add' := fun x y => add_smul x y _ }
        have h3 := h2.map sHom hc
        have heq : (fun m : ℕ => (m.factorial : ℝ)⁻¹ • (a • (1 : RMat (Fin n))) ^ m) =
            (fun m : ℕ => ((m.factorial : ℝ)⁻¹ • a ^ m) • (1 : RMat (Fin n))) := by
          funext m; rw [smul_pow, one_pow, smul_smul, smul_eq_mul]
        rw [heq] at h1
        rw [h1.unique h3, ← Real.exp_eq_exp_ℝ]; rfl
      rw [hsmul, mul_smul_comm, mul_one, exp_matLog hG.1.isHermitian hpos]
    intro i j
    have h1 := hexp_nn i j
    rw [hexp_shift, smul_apply, smul_eq_mul] at h1
    exact nonneg_of_mul_nonneg_right h1 (Real.exp_pos a)
  exact ⟨hpos, hK_off, hK_slack, hG_nn⟩

/-- **Exact Graph Holevo Optimization Theorem (Jozsa & Schlienz 1999, §5, p. 11)**:
For any finite alphabet `Fin n` (`n ≥ 1`), strictly positive prior `p` (`∑ pᵢ = 1`), and
symmetric overlap lower bounds `cᵢⱼ = cⱼᵢ < 1` (`i ≠ j`), there exists a strictly
positive-definite, entrywise nonnegative real Gram maximizer `G_* ∈ Feasible p c` such that:
1. **Universal Upper Bound (arbitrary dimension `d`)**: For ANY `d : ℕ` and ANY pure states
   `ψ : Fin n → Fin d → ℂ` with `‖ψ i‖ = 1` and `|⟨ψ i | ψ j⟩| ≥ c i j` (`i ≠ j`),
   `vNEntropy (∑ i, p i |ψ i⟩⟨ψ i|) ≤ vNEntropy G_*`.
2. **Exact Pure-State Realization (dimension `n`)**: There exist `n` explicit real unit vectors
   `ψ_* : Fin n → Fin n → ℂ` with `|⟨ψ_* i | ψ_* j⟩| ≥ c i j` (`i ≠ j`) attaining
   `vNEntropy (∑ i, p i |ψ_* i⟩⟨ψ_* i|) = vNEntropy G_*`.
3. **Uniqueness**: `G_*` is the unique maximizer of `vNEntropy` in `Feasible p c`. -/
theorem jozsa_schlienz_exact {n : ℕ} [NeZero n] {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (hc_sym : ∀ i j, c i j = c j i) (hc_lt1 : ∀ i j, i ≠ j → c i j < 1) :
    ∃ Gstar : RMat (Fin n), ∃ hGstar : Gstar ∈ Feasible p c,
      (∀ i, 0 < hGstar.1.isHermitian.eigenvalues i) ∧
      (∀ i j, 0 ≤ Gstar i j) ∧
      (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy Gstar) ∧
      -- (1) Universal upper bound over ALL pure ensembles in ANY finite dimension d
      (∀ (d : ℕ) (ψ : Fin n → Fin d → ℂ),
        (∀ i, ∑ k, ‖ψ i k‖ ^ 2 = 1) →
        (∀ i j, i ≠ j → c i j ≤ ‖∑ k, star (ψ i k) * ψ j k‖) →
        ∀ hρ : (∑ i : Fin n, (p i : ℂ) • Matrix.of (fun a b => ψ i a * star (ψ i b))).IsHermitian,
          vNEntropy hρ ≤ vNEntropy (toComplex_posSemidef hGstar.1).isHermitian) ∧
      -- (2) Attainment by n real unit vectors in ℂ^n
      (∃ ψstar : Fin n → Fin n → ℂ,
        (∀ i k, (ψstar i k).im = 0) ∧
        (∀ i j, ∑ k, star (ψstar i k) * ψstar j k =
          ((Gstar i j / Real.sqrt (p i * p j) : ℝ) : ℂ)) ∧
        (∀ i, ∑ k, ‖ψstar i k‖ ^ 2 = 1) ∧
        (∀ i j, i ≠ j → c i j ≤ ‖∑ k, star (ψstar i k) * ψstar j k‖) ∧
        ∃ hρ : (∑ i : Fin n, (p i : ℂ) • Matrix.of (fun a b => ψstar i a * star (ψstar i b))).IsHermitian,
          vNEntropy hρ = vNEntropy (toComplex_posSemidef hGstar.1).isHermitian) ∧
      -- (3) Uniqueness of Gstar in Feasible p c
      (∀ H : RMat (Fin n), ∀ hH : H ∈ Feasible p c,
        vNEntropy (toComplex_posSemidef hH.1).isHermitian =
          vNEntropy (toComplex_posSemidef hGstar.1).isHermitian → H = Gstar) := by
  -- Step 1: Compactness + continuity yields maximizer Gstar
  have hcomp := feasible_isCompact (c := c) hp_pos hp_sum
  obtain ⟨G₀, hG₀, _, _, _⟩ := feasible_strict_point hp_pos hc_lt1
  have hcont := seriesEntropy_continuousOn (c := c) hp_sum
  obtain ⟨Gstar, hGstar, hmax⟩ := hcomp.exists_isMaxOn ⟨G₀, hG₀⟩ hcont
  have hmax' : ∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy Gstar :=
    fun H hH => hmax hH
  have hGstar_tr : Gstar.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag]; rw [sum_congr rfl fun i _ => hGstar.2.1 i, hp_sum]
  obtain ⟨hpos, hK_off, hK_slack, hGstar_nn⟩ :=
    maximizer_kkt hp_pos hp_sum hc_sym hc_lt1 hGstar hmax'
  let Kstar : RMat (Fin n) := matLog hGstar.1.isHermitian
  have hKstar_sym : Kstar.IsHermitian := matLog_isHermitian hGstar.1.isHermitian
  have hexpK : NormedSpace.exp ℝ Kstar = Gstar := exp_matLog hGstar.1.isHermitian hpos
  -- Compute S(Gstar) = -∑ i, p i * Kstar i i - ∑_{i ≠ j} Kstar i j * b i j
  have hdual_val : Real.log (NormedSpace.exp ℝ Kstar).trace -
      (∑ i, p i * Kstar i i) -
      (∑ i, ∑ j, if i ≠ j then Kstar i j * (Real.sqrt (p i * p j) * c i j) else 0) =
      vNEntropy (toComplex_posSemidef hGstar.1).isHermitian := by
    rw [hexpK, hGstar_tr, Real.log_one, zero_sub]
    have hK_eq_G : ∀ i j : Fin n, i ≠ j →
        Kstar i j * (Real.sqrt (p i * p j) * c i j) = Kstar i j * Gstar i j := by
      intro i j hij
      have hs := hK_slack i j hij
      linarith
    have htr_GK : (Gstar * Kstar).trace =
        (∑ i, p i * Kstar i i) + ∑ i, ∑ j, if i ≠ j then Kstar i j * Gstar i j else 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have hsplit : ∀ i : Fin n,
          ∑ j : Fin n, Gstar i j * Kstar j i =
          p i * Kstar i i + ∑ j : Fin n, if i ≠ j then Kstar i j * Gstar i j else 0 := by
        intro i
        have hKji : ∀ j, Kstar j i = Kstar i j := fun j => by
          have := congrFun (congrFun hKstar_sym.eq i) j; simpa [conjTranspose_apply] using this
        have h1 : ∀ j : Fin n, Gstar i j * Kstar j i =
            (if j = i then p i * Kstar i i else 0) + (if i ≠ j then Kstar i j * Gstar i j else 0) := by
          intro j
          by_cases h : j = i
          · subst h; simp [hGstar.2.1 j]
          · have hne : i ≠ j := Ne.symm h
            rw [if_neg h, if_pos hne, zero_add, hKji j]; ring
        simp_rw [h1, sum_add_distrib]
        congr 1
        rw [sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · simp
      simp_rw [hsplit, sum_add_distrib]
    have htr_spec : (Gstar * Kstar).trace =
        ∑ i : Fin n, hGstar.1.isHermitian.eigenvalues i * Real.log (hGstar.1.isHermitian.eigenvalues i) := by
      let U : RMat (Fin n) := hGstar.1.isHermitian.eigenvectorUnitary
      have hUl : Uᴴ * U = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff'.mp hGstar.1.isHermitian.eigenvectorUnitary.property)
      have hspec : Gstar = U * diagonal hGstar.1.isHermitian.eigenvalues * Uᴴ := by
        simpa [U, Matrix.star_eq_conjTranspose] using hGstar.1.isHermitian.spectral_theorem
      have hmul : Gstar * Kstar =
          U * diagonal (fun i => hGstar.1.isHermitian.eigenvalues i * Real.log (hGstar.1.isHermitian.eigenvalues i)) * Uᴴ := by
        conv_lhs => rw [hspec]
        change (U * diagonal hGstar.1.isHermitian.eigenvalues * Uᴴ) *
            (U * diagonal (fun i => Real.log (hGstar.1.isHermitian.eigenvalues i)) * Uᴴ) = _
        calc (U * diagonal hGstar.1.isHermitian.eigenvalues * Uᴴ) *
              (U * diagonal (fun i => Real.log (hGstar.1.isHermitian.eigenvalues i)) * Uᴴ)
            = U * (diagonal hGstar.1.isHermitian.eigenvalues * (Uᴴ * U) *
                diagonal (fun i => Real.log (hGstar.1.isHermitian.eigenvalues i))) * Uᴴ := by
                simp only [Matrix.mul_assoc]
          _ = U * diagonal (fun i => hGstar.1.isHermitian.eigenvalues i * Real.log (hGstar.1.isHermitian.eigenvalues i)) * Uᴴ := by
                rw [hUl, mul_one, diagonal_mul_diagonal]
      rw [hmul, trace_mul_cycle, hUl, one_mul, trace_diagonal]
    have hsum_eq : (∑ i, ∑ j, if i ≠ j then Kstar i j * (Real.sqrt (p i * p j) * c i j) else 0) =
        ∑ i, ∑ j, if i ≠ j then Kstar i j * Gstar i j else 0 := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hij : i ≠ j
      · rw [if_pos hij, if_pos hij, hK_eq_G i j hij]
      · rw [if_neg hij, if_neg hij]
    rw [hsum_eq, vNEntropy_toComplex_eq hGstar.1.isHermitian]
    linarith
  refine ⟨Gstar, hGstar, hpos, hGstar_nn, hmax', ?_, ?_, ?_⟩
  · -- (1) Universal upper bound over ALL pure ensembles in ANY finite dimension d
    intro d ψ hunit hoverlap hρ
    let M : Matrix (Fin d) (Fin n) ℂ := Matrix.of fun a i => ((Real.sqrt (p i) : ℝ) : ℂ) * ψ i a
    have hρ_eq : (∑ i : Fin n, (p i : ℂ) • Matrix.of (fun a b => ψ i a * star (ψ i b))) = M * Mᴴ := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Matrix.mul_apply,
        conjTranspose_apply, M, star_mul', Complex.star_def, Complex.conj_ofReal]
      refine sum_congr rfl fun i _ => ?_
      have hsq : ((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p i) : ℝ) : ℂ) = (p i : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_pos i).le]
      calc (p i : ℂ) * (ψ i a * (starRingEnd ℂ) (ψ i b))
          = (((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p i) : ℝ) : ℂ)) *
            (ψ i a * (starRingEnd ℂ) (ψ i b)) := by rw [hsq]
        _ = ((Real.sqrt (p i) : ℝ) : ℂ) * ψ i a *
            (((Real.sqrt (p i) : ℝ) : ℂ) * (starRingEnd ℂ) (ψ i b)) := by ring
    let Γ : CMat (Fin n) := Mᴴ * M
    have hΓ_psd : Γ.PosSemidef := posSemidef_conjTranspose_mul_self M
    have hΓ_entry : ∀ i j : Fin n, Γ i j = ((Real.sqrt (p i * p j) : ℝ) : ℂ) * ∑ k : Fin d, star (ψ i k) * ψ j k := by
      intro i j
      simp only [Γ, Matrix.mul_apply, conjTranspose_apply, M, of_apply, star_mul', Complex.star_def,
        Complex.conj_ofReal, Real.sqrt_mul (hp_pos i).le, Complex.ofReal_mul, mul_sum]
      refine sum_congr rfl fun k _ => by ring
    have hΓ_diag : ∀ i : Fin n, Γ i i = (p i : ℂ) := fun i => by
      rw [hΓ_entry i i, Real.sqrt_mul_self (hp_pos i).le]
      have hsum1 : ∑ k : Fin d, star (ψ i k) * ψ i k = 1 := by
        have hsq : ∀ k : Fin d, star (ψ i k) * ψ i k = ((‖ψ i k‖ ^ 2 : ℝ) : ℂ) := fun k => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        simp_rw [hsq, ← Complex.ofReal_sum, hunit i, Complex.ofReal_one]
      rw [hsum1, mul_one]
    have hΓ_tr : Γ.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, hΓ_diag, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
    have hΓ_off : ∀ i j : Fin n, i ≠ j → Real.sqrt (p i * p j) * c i j ≤ ‖Γ i j‖ := by
      intro i j hij
      rw [hΓ_entry i j, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hoverlap i j hij) (Real.sqrt_nonneg _)
    have hcert := dual_certificate hΓ_psd hΓ_tr Kstar hKstar_sym hK_off
      (fun i j => Real.sqrt (p i * p j) * c i j) hΓ_off
    have hdiag_re : ∑ i : Fin n, (Γ i i).re * Kstar i i = ∑ i : Fin n, p i * Kstar i i :=
      sum_congr rfl fun i _ => by rw [hΓ_diag i, Complex.ofReal_re]
    rw [hdiag_re, hdual_val] at hcert
    have hcongr : ∀ {A B : CMat (Fin d)} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian),
        vNEntropy hA = vNEntropy hB := fun hAB _ _ => by subst hAB; rfl
    calc vNEntropy hρ
        = vNEntropy (posSemidef_mul_conjTranspose_self' M).isHermitian := hcongr hρ_eq _ _
      _ = vNEntropy hΓ_psd.isHermitian := vNEntropy_mul_conjTranspose_eq M
      _ ≤ vNEntropy (toComplex_posSemidef hGstar.1).isHermitian := hcert
  · -- (2) Explicit pure-state realization in ℂ^n from Gstar^(1/2)
    let U : RMat (Fin n) := hGstar.1.isHermitian.eigenvectorUnitary
    let lam : Fin n → ℝ := hGstar.1.isHermitian.eigenvalues
    have hspec : Gstar = U * diagonal lam * Uᴴ := by
      simpa [U, lam, Matrix.star_eq_conjTranspose] using hGstar.1.isHermitian.spectral_theorem
    let R : CMat (Fin n) := Matrix.of fun k i => ((Real.sqrt (lam k) * U i k : ℝ) : ℂ)
    let ψstar : Fin n → Fin n → ℂ := fun i k => ((1 / Real.sqrt (p i) : ℝ) : ℂ) * R k i
    have hRtR : Rᴴ * R = toComplex Gstar := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, R, of_apply, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, toComplex, Matrix.map_apply]
      congr 1
      have hd := congrFun (congrFun hspec i) j
      rw [hd, Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_diagonal, conjTranspose_apply, star_trivial]
      have hsq : Real.sqrt (lam k) * Real.sqrt (lam k) = lam k := Real.mul_self_sqrt (hpos k).le
      calc Real.sqrt (lam k) * U i k * (Real.sqrt (lam k) * U j k)
          = U i k * (Real.sqrt (lam k) * Real.sqrt (lam k)) * U j k := by ring
        _ = U i k * lam k * U j k := by rw [hsq]
    have hgram : ∀ i j : Fin n, ∑ k : Fin n, star (ψstar i k) * ψstar j k =
        ((Gstar i j / Real.sqrt (p i * p j) : ℝ) : ℂ) := by
      intro i j
      have hij := congrFun (congrFun hRtR i) j
      simp only [Matrix.mul_apply, conjTranspose_apply, toComplex, Matrix.map_apply] at hij
      have h1 : ∀ k : Fin n, star (ψstar i k) * ψstar j k =
          ((1 / Real.sqrt (p i * p j) : ℝ) : ℂ) * (star (R k i) * R k j) := fun k => by
        simp only [ψstar, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hmul : ((1 / Real.sqrt (p i) : ℝ) : ℂ) * ((1 / Real.sqrt (p j) : ℝ) : ℂ) =
            ((1 / Real.sqrt (p i * p j) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, one_div_mul_one_div, ← Real.sqrt_mul (hp_pos i).le]
        rw [← hmul]; ring
      simp_rw [h1, ← mul_sum, hij, ← Complex.ofReal_mul, one_div_mul_eq_div]
    refine ⟨ψstar, ?_, hgram, ?_, ?_, ?_⟩
    · intro i k
      simp [ψstar, R]
    · intro i
      have h := congrArg Complex.re (hgram i i)
      have hre : (∑ k : Fin n, star (ψstar i k) * ψstar i k).re = ∑ k : Fin n, ‖ψstar i k‖ ^ 2 := by
        rw [Complex.re_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre, Complex.ofReal_re, hGstar.2.1 i, Real.sqrt_mul_self (hp_pos i).le,
        div_self (hp_pos i).ne'] at h
      exact h
    · intro i j hij
      rw [hgram i j, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (hGstar_nn i j) (Real.sqrt_nonneg _)),
        le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos (hp_pos i) (hp_pos j))), mul_comm]
      exact hGstar.2.2 i j hij
    · have hρ_eq : (∑ i : Fin n, (p i : ℂ) • Matrix.of (fun a b => ψstar i a * star (ψstar i b))) =
          R * Rᴴ := by
        ext a b
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Matrix.mul_apply,
          conjTranspose_apply, ψstar, star_mul', Complex.star_def, Complex.conj_ofReal]
        refine sum_congr rfl fun i _ => ?_
        have hsq : ((1 / Real.sqrt (p i) : ℝ) : ℂ) * ((1 / Real.sqrt (p i) : ℝ) : ℂ) * (p i : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, one_div_mul_one_div,
            Real.mul_self_sqrt (hp_pos i).le, one_div_mul_cancel (hp_pos i).ne', Complex.ofReal_one]
        calc (p i : ℂ) * (((1 / Real.sqrt (p i) : ℝ) : ℂ) * R a i *
              (((1 / Real.sqrt (p i) : ℝ) : ℂ) * (starRingEnd ℂ) (R b i)))
            = (((1 / Real.sqrt (p i) : ℝ) : ℂ) * ((1 / Real.sqrt (p i) : ℝ) : ℂ) * (p i : ℂ)) *
              (R a i * (starRingEnd ℂ) (R b i)) := by ring
          _ = R a i * (starRingEnd ℂ) (R b i) := by rw [hsq, one_mul]
      refine ⟨hρ_eq ▸ (posSemidef_mul_conjTranspose_self' R).isHermitian, ?_⟩
      have hcongr : ∀ {A B : CMat (Fin n)} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian),
          vNEntropy hA = vNEntropy hB := fun hAB _ _ => by subst hAB; rfl
      calc vNEntropy (hρ_eq ▸ (posSemidef_mul_conjTranspose_self' R).isHermitian)
          = vNEntropy (posSemidef_mul_conjTranspose_self' R).isHermitian := hcongr hρ_eq _ _
        _ = vNEntropy (posSemidef_conjTranspose_mul_self R).isHermitian := vNEntropy_mul_conjTranspose_eq R
        _ = vNEntropy (toComplex_posSemidef hGstar.1).isHermitian := hcongr hRtR _ _
  · -- (3) Uniqueness of Gstar: strict equality in scalar_tangent forces H = Gstar!
    intro H hH hHent
    have hHtr : H.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag]; rw [sum_congr rfl fun i _ => hH.2.1 i, hp_sum]
    -- Compare Tr(H * Kstar) ≥ Tr(Gstar * Kstar) = -S(Gstar)
    have htr_ge : (Gstar * Kstar).trace ≤ (H * Kstar).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hKji : Kstar j i = Kstar i j := by
        have := congrFun (congrFun hKstar_sym.eq i) j; simpa [conjTranspose_apply] using this
      rw [hKji]
      by_cases hij : i = j
      · subst hij; rw [hGstar.2.1 i, hH.2.1 i]
      · have hsl : Kstar i j * Gstar i j = Kstar i j * (Real.sqrt (p i * p j) * c i j) := by
          have := hK_slack i j hij; linarith
        have h1 : Kstar i j * (Real.sqrt (p i * p j) * c i j) ≤ Kstar i j * H i j :=
          mul_le_mul_of_nonneg_left (hH.2.2 i j hij) (hK_off i j hij)
        linarith
    -- Spectral overlap W = U_Hᴴ * U_* forces lam_H i = lam_* j whenever W i j ≠ 0!
    let UH : RMat (Fin n) := hH.1.isHermitian.eigenvectorUnitary
    let UG : RMat (Fin n) := hGstar.1.isHermitian.eigenvectorUnitary
    let q : Fin n → ℝ := hH.1.isHermitian.eigenvalues
    let r : Fin n → ℝ := hGstar.1.isHermitian.eigenvalues
    have hUHl : UHᴴ * UH = 1 := by
      simpa [UH, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hH.1.isHermitian.eigenvectorUnitary.property)
    have hUHr : UH * UHᴴ = 1 := by
      simpa [UH, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hH.1.isHermitian.eigenvectorUnitary.property)
    have hUGl : UGᴴ * UG = 1 := by
      simpa [UG, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hGstar.1.isHermitian.eigenvectorUnitary.property)
    have hUGr : UG * UGᴴ = 1 := by
      simpa [UG, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hGstar.1.isHermitian.eigenvectorUnitary.property)
    let W : RMat (Fin n) := UHᴴ * UG
    have hWl : Wᴴ * W = 1 := by
      calc Wᴴ * W = (UGᴴ * UH) * (UHᴴ * UG) := by simp [W]
        _ = UGᴴ * (UH * UHᴴ) * UG := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUHr, mul_one, hUGl]
    have hWr : W * Wᴴ = 1 := mul_eq_one_comm.mp hWl
    have hw_rows : ∀ i, ∑ j, (W i j) ^ 2 = 1 := fun i => by
      have h := congrFun (congrFun hWr i) i
      simpa [Matrix.mul_apply, conjTranspose_apply, sq] using h
    have hw_cols : ∀ j, ∑ i, (W i j) ^ 2 = 1 := fun j => by
      have h := congrFun (congrFun hWl j) j
      simpa [Matrix.mul_apply, conjTranspose_apply, sq] using h
    have hq_sum : ∑ i, q i = 1 := by
      have h1 := hH.1.isHermitian.trace_eq_sum_eigenvalues; rw [hHtr] at h1; exact h1.symm
    have hr_sum : ∑ j, r j = 1 := by
      have h1 := hGstar.1.isHermitian.trace_eq_sum_eigenvalues; rw [hGstar_tr] at h1; exact h1.symm
    have htr_HK : (H * Kstar).trace = ∑ i, ∑ j, (W i j) ^ 2 * (q i * Real.log (r j)) := by
      have hspecH : H = UH * diagonal q * UHᴴ := by
        simpa [UH, q, Matrix.star_eq_conjTranspose] using hH.1.isHermitian.spectral_theorem
      have h1 : (H * Kstar).trace = (diagonal q * W * diagonal (fun j => Real.log (r j)) * Wᴴ).trace := by
        rw [hspecH]
        change (UH * diagonal q * UHᴴ * (UG * diagonal (fun j => Real.log (r j)) * UGᴴ)).trace = _
        have h2 : UH * diagonal q * UHᴴ * (UG * diagonal (fun j => Real.log (r j)) * UGᴴ) =
            UH * (diagonal q * W * diagonal (fun j => Real.log (r j)) * UGᴴ) := by
          simp only [W, Matrix.mul_assoc]
        rw [h2, trace_mul_comm]
        congr 1
        simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_diagonal, diagonal_mul, conjTranspose_apply, star_trivial]; ring
    have htr_GK : (Gstar * Kstar).trace = ∑ j, r j * Real.log (r j) := by
      have hspecG : Gstar = UG * diagonal r * UGᴴ := by
        simpa [UG, r, Matrix.star_eq_conjTranspose] using hGstar.1.isHermitian.spectral_theorem
      have h1 : Gstar * Kstar = UG * diagonal (fun j => r j * Real.log (r j)) * UGᴴ := by
        rw [hspecG]
        change (UG * diagonal r * UGᴴ) * (UG * diagonal (fun j => Real.log (r j)) * UGᴴ) = _
        calc (UG * diagonal r * UGᴴ) * (UG * diagonal (fun j => Real.log (r j)) * UGᴴ)
            = UG * (diagonal r * (UGᴴ * UG) * diagonal (fun j => Real.log (r j))) * UGᴴ := by
                simp only [Matrix.mul_assoc]
          _ = UG * diagonal (fun j => r j * Real.log (r j)) * UGᴴ := by
                rw [hUGl, mul_one, diagonal_mul_diagonal]
      rw [h1, trace_mul_cycle, hUGl, one_mul, trace_diagonal]
    -- Every term d i j := (r j - q i) - q i * (log (r j) - log (q i)) ≥ 0, with total sum ≤ 0!
    let d : Fin n → Fin n → ℝ := fun i j => (r j - q i) - q i * (Real.log (r j) - Real.log (q i))
    have hd_nn : ∀ i j, 0 ≤ d i j := fun i j => by
      have h := scalar_tangent (q i) (Real.log (r j)) (hH.1.eigenvalues_nonneg i)
      rw [Real.exp_log (hpos j)] at h
      dsimp only [d]; linarith
    have hsum_d : ∑ i, ∑ j, (W i j) ^ 2 * d i j ≤ 0 := by
      have h1 : ∑ i, ∑ j, (W i j) ^ 2 * d i j =
          (∑ j, r j) - (∑ i, q i) - (H * Kstar).trace + ∑ i, q i * Real.log (q i) := by
        rw [htr_HK]
        have hexp : ∀ i j, (W i j) ^ 2 * d i j =
            (W i j) ^ 2 * r j - (W i j) ^ 2 * q i - (W i j) ^ 2 * (q i * Real.log (r j)) +
            (W i j) ^ 2 * (q i * Real.log (q i)) := fun i j => by dsimp [d]; ring
        simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
        have hA : ∑ i, ∑ j, (W i j) ^ 2 * r j = ∑ j, r j := by
          rw [sum_comm]; simp_rw [← sum_mul, hw_cols, one_mul]
        have hB : ∑ i, ∑ j, (W i j) ^ 2 * q i = ∑ i, q i := by
          simp_rw [← sum_mul, hw_rows, one_mul]
        have hC : ∑ i, ∑ j, (W i j) ^ 2 * (q i * Real.log (q i)) = ∑ i, q i * Real.log (q i) := by
          simp_rw [← sum_mul, hw_rows, one_mul]
        rw [hA, hB, hC]
      rw [h1, hq_sum, hr_sum, sub_self, zero_sub]
      rw [vNEntropy_toComplex_eq hH.1.isHermitian, vNEntropy_toComplex_eq hGstar.1.isHermitian] at hHent
      rw [htr_GK] at htr_ge
      linarith
    -- Hence (W i j)^2 * d i j = 0 for all i, j, so W i j ≠ 0 → q i = r j!
    have hdiag_comm : diagonal q * W = W * diagonal r := by
      ext i j
      rw [diagonal_mul, mul_diagonal]
      by_cases hW0 : W i j = 0
      · simp [hW0]
      · -- Since d i j ≥ 0 and ∑ (W i j)^2 d i j ≤ 0, d i j = 0!
        have hterm0 : (W i j) ^ 2 * d i j = 0 := by
          have hle1 : (W i j) ^ 2 * d i j ≤ ∑ j', (W i j') ^ 2 * d i j' :=
            single_le_sum (f := fun j' => (W i j') ^ 2 * d i j') (fun j' _ => mul_nonneg (sq_nonneg _) (hd_nn i j')) (mem_univ j)
          have hle2 : ∑ j', (W i j') ^ 2 * d i j' ≤ ∑ i', ∑ j', (W i' j') ^ 2 * d i' j' :=
            single_le_sum (f := fun i' => ∑ j', (W i' j') ^ 2 * d i' j')
              (fun i' _ => sum_nonneg fun j' _ => mul_nonneg (sq_nonneg _) (hd_nn i' j')) (mem_univ i)
          exact le_antisymm (hle1.trans (hle2.trans hsum_d)) (mul_nonneg (sq_nonneg _) (hd_nn i j))
        have hd0 : d i j = 0 := (mul_eq_zero.mp hterm0).resolve_left (pow_ne_zero 2 hW0)
        -- Strict equality in log x ≤ x - 1 forces q i = r j!
        have hqr : q i = r j := by
          have hq_nn : 0 ≤ q i := hH.1.eigenvalues_nonneg i
          have hr_pos : 0 < r j := hpos j
          rcases hq_nn.eq_or_lt with hq0 | hqpos
          · dsimp only [d] at hd0; rw [← hq0] at hd0; linarith [hr_pos]
          · by_contra hne
            have hne1 : r j / q i ≠ 1 := fun h => hne ((div_eq_one_iff_eq hqpos.ne').mp h).symm
            have hlt := Real.log_lt_sub_one_of_pos (div_pos hr_pos hqpos) hne1
            rw [Real.log_div hr_pos.ne' hqpos.ne'] at hlt
            have hmul := mul_lt_mul_of_pos_left hlt hqpos
            rw [mul_sub, mul_sub, mul_div_cancel₀ _ hqpos.ne', mul_one] at hmul
            dsimp only [d] at hd0
            linarith
        rw [hqr, mul_comm]
    -- Finally H = UH * diag(q) * UHᴴ = UH * diag(q) * W * UGᴴ = UH * W * diag(r) * UGᴴ = UG * diag(r) * UGᴴ = Gstar!
    have hspecH : H = UH * diagonal q * UHᴴ := by
      simpa [UH, q, Matrix.star_eq_conjTranspose] using hH.1.isHermitian.spectral_theorem
    have hspecG : Gstar = UG * diagonal r * UGᴴ := by
      simpa [UG, r, Matrix.star_eq_conjTranspose] using hGstar.1.isHermitian.spectral_theorem
    calc H = UH * diagonal q * UHᴴ * (UG * UGᴴ) := by rw [hspecH, hUGr, mul_one]
      _ = UH * (diagonal q * W) * UGᴴ := by simp only [W, Matrix.mul_assoc]
      _ = UH * (W * diagonal r) * UGᴴ := by rw [hdiag_comm]
      _ = (UH * UHᴴ) * UG * diagonal r * UGᴴ := by simp only [W, Matrix.mul_assoc]
      _ = Gstar := by rw [hUHr, one_mul, hspecG]

end SignalInfo
