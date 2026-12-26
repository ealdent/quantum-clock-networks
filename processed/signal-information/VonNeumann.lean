import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Von Neumann Entropy, Spectral Gibbs Inequality, Semigroup Domination & Dual Certificate

Core matrix-analysis infrastructure for formalizing:
1. Jozsa & Schlienz (1999, quant-ph/9911009) §5 exact graph Holevo optimization & p. 10 refutation
2. Fannes, de Melo, Roga & Życzkowski (2012, arXiv:1104.2271) Conjecture 1 four-state counterexample
3. General negative-off-diagonal entropy minimum theorem via closed-walk power series.
-/

noncomputable section
open Matrix Finset Real NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.Operator

namespace SignalInfo

abbrev CMat (n : Type*) := Matrix n n ℂ
abbrev RMat (n : Type*) := Matrix n n ℝ

/-- Matrix von Neumann entropy `S(A) = -∑ λᵢ log λᵢ` for Hermitian `A` (with `0 log 0 = 0`). -/
def vNEntropy {n : Type*} [Fintype n] [DecidableEq n] {A : CMat n} (hA : A.IsHermitian) : ℝ :=
  -(∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i))

/-- Real symmetric matrix von Neumann entropy via complexification. -/
def toComplex {n : Type*} (G : RMat n) : CMat n :=
  G.map Complex.ofReal

theorem toComplex_isHermitian {n : Type*} {G : RMat n} (hG : G.IsHermitian) :
    (toComplex G).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, toComplex, Matrix.map_apply, Complex.star_def,
    Complex.conj_ofReal]
  have h := congrFun (congrFun hG.eq i) j
  simpa [conjTranspose_apply] using h

theorem toComplex_posSemidef {n : Type*} [Fintype n] [DecidableEq n] {G : RMat n}
    (hG : G.PosSemidef) : (toComplex G).PosSemidef := by
  refine ⟨toComplex_isHermitian hG.isHermitian, fun v => ?_⟩
  let vr : n → ℝ := fun i => (v i).re
  let vi : n → ℝ := fun i => (v i).im
  have hre : (star v ⬝ᵥ (toComplex G).mulVec v).re =
      vr ⬝ᵥ G.mulVec vr + vi ⬝ᵥ G.mulVec vi := by
    simp only [dotProduct, mulVec, toComplex, Matrix.map_apply, Pi.star_apply, Complex.star_def,
      Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, vr, vi]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, zero_mul, add_zero, neg_mul, sub_neg_eq_add]
  have him : (star v ⬝ᵥ (toComplex G).mulVec v).im = 0 := by
    have hH := toComplex_isHermitian hG.isHermitian
    have hconj : star (star v ⬝ᵥ (toComplex G).mulVec v) = star v ⬝ᵥ (toComplex G).mulVec v :=
      calc
        star (star v ⬝ᵥ (toComplex G).mulVec v)
          = star ((toComplex G).mulVec v) ⬝ᵥ v := (star_dotProduct ((toComplex G).mulVec v) v).symm
        _ = (star v ᵥ* (toComplex G)ᴴ) ⬝ᵥ v := by rw [star_mulVec]
        _ = star v ⬝ᵥ (toComplex G)ᴴ.mulVec v := (dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ (toComplex G).mulVec v := by rw [hH.eq]
    have h1 := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  rw [Complex.nonneg_iff]
  exact ⟨hre ▸ add_nonneg (hG.2 vr) (hG.2 vi), him.symm⟩

/-! ### Spectral Characterization of `vNEntropy` and `M * Mᴴ` vs `Mᴴ * M` -/

private lemma finrank_ker_sub_eq_card_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : CMat n} (V : CMat n) (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1) (ν : n → ℝ)
    (hAV : A = V * diagonal (fun i => (ν i : ℂ)) * Vᴴ) (lam : ℝ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (A - (lam : ℂ) • 1))) =
      (univ.filter fun i => ν i = lam).card := by
  let D : CMat n := diagonal (fun i => ((ν i - lam : ℝ) : ℂ))
  have hsub : A - (lam : ℂ) • 1 = V * D * Vᴴ := by
    calc
      A - (lam : ℂ) • 1
        = V * diagonal (fun i => (ν i : ℂ)) * Vᴴ - V * ((lam : ℂ) • 1) * Vᴴ := by
          rw [hAV, mul_smul_comm, smul_mul_assoc, mul_one, hVr]
      _ = V * (diagonal (fun i => (ν i : ℂ)) - (lam : ℂ) • 1) * Vᴴ := by
          rw [← sub_mul, ← mul_sub]
      _ = V * D * Vᴴ := by
          congr 2; ext a b
          by_cases h : a = b
          · subst h; simp [D]
          · simp [D, h]
  let f1 : LinearMap.ker (Matrix.toLin' (A - (lam : ℂ) • 1)) →ₗ[ℂ]
      LinearMap.ker (Matrix.toLin' D) :=
    { toFun := fun ⟨v, hv⟩ => ⟨Vᴴ.mulVec v, by
        simp only [LinearMap.mem_ker, Matrix.toLin'_apply, hsub] at hv ⊢
        have h1 : Vᴴ.mulVec ((V * D * Vᴴ).mulVec v) = 0 := by rw [hv, mulVec_zero]
        rw [mulVec_mulVec, ← mul_assoc Vᴴ, ← mul_assoc Vᴴ, hVl, one_mul] at h1
        rwa [mulVec_mulVec]⟩
      map_add' := fun _ _ => Subtype.ext (mulVec_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (mulVec_smul _ _ _) }
  let f2 : LinearMap.ker (Matrix.toLin' D) →ₗ[ℂ]
      LinearMap.ker (Matrix.toLin' (A - (lam : ℂ) • 1)) :=
    { toFun := fun ⟨w, hw⟩ => ⟨V.mulVec w, by
        simp only [LinearMap.mem_ker, Matrix.toLin'_apply, hsub] at hw ⊢
        calc
          (V * D * Vᴴ).mulVec (V.mulVec w) = (V * D * (Vᴴ * V)).mulVec w := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = V.mulVec (D.mulVec w) := by rw [hVl, mul_one, ← mulVec_mulVec]
          _ = 0 := by rw [hw, mulVec_zero]⟩
      map_add' := fun _ _ => Subtype.ext (mulVec_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (mulVec_smul _ _ _) }
  have e : LinearMap.ker (Matrix.toLin' (A - (lam : ℂ) • 1)) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.toLin' D) :=
    LinearEquiv.ofLinear f1 f2
      (LinearMap.ext fun ⟨w, _⟩ => Subtype.ext (by
        change Vᴴ.mulVec (V.mulVec w) = w
        rw [mulVec_mulVec, hVl, one_mulVec]))
      (LinearMap.ext fun ⟨v, _⟩ => Subtype.ext (by
        change V.mulVec (Vᴴ.mulVec v) = v
        rw [mulVec_mulVec, hVr, one_mulVec]))
  rw [e.finrank_eq]
  let S : Finset n := univ.filter fun i => ν i = lam
  have hDker : LinearMap.ker (Matrix.toLin' D) =
      Submodule.span ℂ (Set.range fun i : S => (Pi.single i.1 (1 : ℂ) : n → ℂ)) := by
    ext v
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
    constructor
    · intro hv
      have hv0 : ∀ i : n, ν i ≠ lam → v i = 0 := by
        intro i hi
        have hvi := congrFun hv i
        simp only [D, mulVec_diagonal, Pi.zero_apply] at hvi
        have hne : ((ν i - lam : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast sub_ne_zero.mpr hi
        exact (mul_eq_zero.mp hvi).resolve_left hne
      have hsum : v = ∑ i : S, v i.1 • (Pi.single i.1 (1 : ℂ) : n → ℂ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hj : j ∈ S
        · rw [sum_eq_single ⟨j, hj⟩]
          · simp
          · intro k _ hkj
            have : j ≠ k.1 := fun h => hkj (Subtype.ext h.symm)
            simp [this]
          · simp
        · have hne : ν j ≠ lam := by simpa [S] using hj
          rw [hv0 j hne]
          symm
          refine sum_eq_zero fun k _ => ?_
          have : j ≠ k.1 := fun h => hj (h ▸ k.2)
          simp [this]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨⟨i, hi⟩, rfl⟩
        ext j
        simp only [D, mulVec_diagonal, Pi.zero_apply, Pi.single_apply]
        by_cases hji : j = i
        · subst hji
          have hν : ν j = lam := (Finset.mem_filter.mp hi).2
          simp [hν]
        · simp [hji]
      · simp
      · intro x y _ _ hx hy; rw [mulVec_add, hx, hy, add_zero]
      · intro c x _ hx; rw [mulVec_smul, hx, smul_zero]
  rw [hDker]
  have hli : LinearIndependent ℂ (fun i : S => (Pi.single i.1 (1 : ℂ) : n → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨i, hi⟩
    have hgi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Pi.zero_apply] at hgi
    rw [sum_eq_single ⟨i, hi⟩] at hgi
    · simpa using hgi
    · intro k _ hki
      have : i ≠ k.1 := fun h => hki (Subtype.ext h.symm)
      simp [this]
    · simp
  rw [finrank_span_eq_card hli, Fintype.card_coe]

/-- If Hermitian `A` is unitarily diagonalized as `A = U * diag(μ) * Uᴴ`, then
`vNEntropy hA = -∑ i, μ i * log (μ i)`. -/
theorem vNEntropy_eq_of_unitary_diag {n : Type*} [Fintype n] [DecidableEq n]
    {A : CMat n} (hA : A.IsHermitian) (U : CMat n) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (μ : n → ℝ) (hdiag : A = U * diagonal (fun i => (μ i : ℂ)) * Uᴴ) :
    vNEntropy hA = -(∑ i, μ i * Real.log (μ i)) := by
  have hcount : ∀ lam : ℝ,
      (univ.filter fun i => hA.eigenvalues i = lam).card =
      (univ.filter fun i => μ i = lam).card := by
    intro lam
    have hV1 : (hA.eigenvectorUnitary : CMat n)ᴴ * (hA.eigenvectorUnitary : CMat n) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property)
    have hV2 : (hA.eigenvectorUnitary : CMat n) * (hA.eigenvectorUnitary : CMat n)ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property)
    have h1 := finrank_ker_sub_eq_card_diag _ hV1 hV2 hA.eigenvalues (by
      simpa [Matrix.star_eq_conjTranspose] using hA.spectral_theorem) lam
    have h2 := finrank_ker_sub_eq_card_diag U hUl hUr μ hdiag lam
    omega
  let vals : Finset ℝ := (univ.image hA.eigenvalues) ∪ (univ.image μ)
  have hsum : ∀ f : n → ℝ, (∀ i, f i ∈ vals) →
      ∑ i : n, f i * Real.log (f i) =
      ∑ lam ∈ vals, ((univ.filter fun i => f i = lam).card : ℝ) * (lam * Real.log lam) := by
    intro f hf
    rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun i _ => hf i)]
    refine sum_congr rfl fun lam _ => ?_
    have hcongr : ∑ i ∈ univ.filter fun i => f i = lam, f i * Real.log (f i) =
        ∑ _i ∈ univ.filter fun i => f i = lam, lam * Real.log lam :=
      sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, sum_const, nsmul_eq_mul]
  unfold vNEntropy
  congr 1
  rw [hsum hA.eigenvalues (fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
      hsum μ (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i)))]
  refine sum_congr rfl fun lam _ => by rw [hcount lam]

theorem posSemidef_mul_conjTranspose_self' {d n : Type*} [Fintype d] [Fintype n]
    (M : Matrix d n ℂ) : (M * Mᴴ).PosSemidef := by
  simpa [conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self Mᴴ

private lemma finrank_ker_sub_eq_card_eig {k : Type*} [Fintype k] [DecidableEq k]
    {X : CMat k} (hX : X.IsHermitian) (lam : ℝ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (X - (lam : ℂ) • 1))) =
      (univ.filter fun i => hX.eigenvalues i = lam).card :=
  finrank_ker_sub_eq_card_diag _
    (by simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.property))
    (by simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.property))
    hX.eigenvalues
    (by simpa [Matrix.star_eq_conjTranspose] using hX.spectral_theorem) lam

private lemma sum_mul_log_fiberwise {k : Type*} [Fintype k] (vals : Finset ℝ)
    (f : k → ℝ) (hf : ∀ i, f i ∈ vals) :
    ∑ i : k, f i * Real.log (f i) =
    ∑ lam ∈ vals, ((univ.filter fun i => f i = lam).card : ℝ) * (lam * Real.log lam) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun i _ => hf i)]
  refine sum_congr rfl fun lam _ => ?_
  have hcongr : ∑ i ∈ univ.filter fun i => f i = lam, f i * Real.log (f i) =
      ∑ _i ∈ univ.filter fun i => f i = lam, lam * Real.log lam :=
    sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [hcongr, sum_const, nsmul_eq_mul]

/-- Nonzero-eigenvalue correspondence between `M * Mᴴ` and `Mᴴ * M`: they have identical
von Neumann entropy for any rectangular complex matrix `M : Matrix d n ℂ`. -/
theorem vNEntropy_mul_conjTranspose_eq {d n : Type*} [Fintype d] [DecidableEq d]
    [Fintype n] [DecidableEq n] (M : Matrix d n ℂ) :
    vNEntropy (posSemidef_mul_conjTranspose_self' M).isHermitian =
    vNEntropy (posSemidef_conjTranspose_mul_self M).isHermitian := by
  let A : CMat d := M * Mᴴ
  let B : CMat n := Mᴴ * M
  have hA : A.IsHermitian := (posSemidef_mul_conjTranspose_self' M).isHermitian
  have hB : B.IsHermitian := (posSemidef_conjTranspose_mul_self M).isHermitian
  have hcount : ∀ lam : ℝ, lam ≠ 0 →
      (univ.filter fun i => hA.eigenvalues i = lam).card =
      (univ.filter fun i => hB.eigenvalues i = lam).card := by
    intro lam hlam
    rw [← finrank_ker_sub_eq_card_eig hA lam, ← finrank_ker_sub_eq_card_eig hB lam]
    have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
    let fAB : LinearMap.ker (Matrix.toLin' (A - (lam : ℂ) • 1)) →ₗ[ℂ]
        LinearMap.ker (Matrix.toLin' (B - (lam : ℂ) • 1)) :=
      { toFun := fun ⟨y, hy⟩ => ⟨Mᴴ.mulVec y, by
          simp only [LinearMap.mem_ker, Matrix.toLin'_apply, sub_mulVec, smul_mulVec,
            one_mulVec, sub_eq_zero] at hy ⊢
          calc
            B.mulVec (Mᴴ.mulVec y) = Mᴴ.mulVec (A.mulVec y) := by
              simp [A, B, mulVec_mulVec, Matrix.mul_assoc]
            _ = Mᴴ.mulVec ((lam : ℂ) • y) := by rw [hy]
            _ = (lam : ℂ) • Mᴴ.mulVec y := mulVec_smul Mᴴ (lam : ℂ) y⟩
        map_add' := fun _ _ => Subtype.ext (mulVec_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (mulVec_smul _ _ _) }
    let fBA : LinearMap.ker (Matrix.toLin' (B - (lam : ℂ) • 1)) →ₗ[ℂ]
        LinearMap.ker (Matrix.toLin' (A - (lam : ℂ) • 1)) :=
      { toFun := fun ⟨x, hx⟩ => ⟨(lam : ℂ)⁻¹ • M.mulVec x, by
          simp only [LinearMap.mem_ker, Matrix.toLin'_apply, sub_mulVec, smul_mulVec,
            one_mulVec, sub_eq_zero] at hx ⊢
          rw [mulVec_smul, smul_comm]
          congr 1
          calc
            A.mulVec (M.mulVec x) = M.mulVec (B.mulVec x) := by
              simp [A, B, mulVec_mulVec, Matrix.mul_assoc]
            _ = M.mulVec ((lam : ℂ) • x) := by rw [hx]
            _ = (lam : ℂ) • M.mulVec x := mulVec_smul M (lam : ℂ) x⟩
        map_add' := fun _ _ => Subtype.ext (by simp [mulVec_add, smul_add])
        map_smul' := fun c ⟨x, _⟩ => Subtype.ext (by
          change (lam : ℂ)⁻¹ • M.mulVec (c • x) = c • ((lam : ℂ)⁻¹ • M.mulVec x)
          rw [mulVec_smul, smul_comm]) }
    have e : LinearMap.ker (Matrix.toLin' (A - (lam : ℂ) • 1)) ≃ₗ[ℂ]
        LinearMap.ker (Matrix.toLin' (B - (lam : ℂ) • 1)) :=
      LinearEquiv.ofLinear fAB fBA
        (LinearMap.ext fun ⟨x, hx⟩ => Subtype.ext (by
          simp only [LinearMap.mem_ker, Matrix.toLin'_apply, sub_mulVec, smul_mulVec,
            one_mulVec, sub_eq_zero] at hx
          change Mᴴ.mulVec ((lam : ℂ)⁻¹ • M.mulVec x) = x
          rw [mulVec_smul, mulVec_mulVec]
          change (lam : ℂ)⁻¹ • B.mulVec x = x
          rw [hx, smul_smul, inv_mul_cancel₀ hlamC, one_smul]))
        (LinearMap.ext fun ⟨y, hy⟩ => Subtype.ext (by
          simp only [LinearMap.mem_ker, Matrix.toLin'_apply, sub_mulVec, smul_mulVec,
            one_mulVec, sub_eq_zero] at hy
          change (lam : ℂ)⁻¹ • M.mulVec (Mᴴ.mulVec y) = y
          rw [mulVec_mulVec]
          change (lam : ℂ)⁻¹ • A.mulVec y = y
          rw [hy, smul_smul, inv_mul_cancel₀ hlamC, one_smul]))
    exact e.finrank_eq
  let vals : Finset ℝ := (univ.image hA.eigenvalues) ∪ (univ.image hB.eigenvalues)
  unfold vNEntropy
  congr 1
  rw [sum_mul_log_fiberwise vals hA.eigenvalues (fun i => mem_union_left _ (mem_image_of_mem _ (mem_univ i))),
      sum_mul_log_fiberwise vals hB.eigenvalues (fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i)))]
  refine sum_congr rfl fun lam _ => ?_
  by_cases h0 : lam = 0
  · subst h0; simp
  · rw [hcount lam h0]

/-! ### Spectral Gibbs Variational Inequality for Hermitian Complex Matrices -/

theorem scalar_tangent (p k : ℝ) (hp : 0 ≤ p) :
    p * (k - Real.log p) ≤ Real.exp k - p := by
  rcases hp.eq_or_lt with rfl | h
  · simp only [zero_mul, sub_zero]; exact (Real.exp_pos k).le
  have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos k) h)) hp
  rw [Real.log_div (Real.exp_pos k).ne' h.ne', Real.log_exp, mul_sub p (_ / _),
    mul_div_cancel₀ _ h.ne'] at t
  linarith

/-- Spectral trace of `exp ℂ T` for Hermitian `T` equals `∑ j, exp (eigenvalues j)`. -/
theorem trace_exp_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {T : CMat n} (hT : T.IsHermitian) :
    (NormedSpace.exp ℂ T).trace = ∑ j, ((Real.exp (hT.eigenvalues j) : ℝ) : ℂ) := by
  let U : CMat n := hT.eigenvectorUnitary
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hT.eigenvectorUnitary.property)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hT.eigenvectorUnitary.property)
  let D : CMat n := diagonal (fun j => (hT.eigenvalues j : ℂ))
  have hspec : T = U * D * Uᴴ := by
    simpa [U, D, Matrix.star_eq_conjTranspose] using hT.spectral_theorem
  -- Compute exp ℂ (U * D * Uᴴ) = U * exp ℂ D * Uᴴ via power series
  have hpow : ∀ k : ℕ, T ^ k = U * D ^ k * Uᴴ := by
    intro k
    induction k with
    | zero => simp [hUr]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hspec]
      calc (U * D ^ k * Uᴴ) * (U * D * Uᴴ)
          = U * D ^ k * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ k * D) * Uᴴ := by rw [hUl, mul_one]; simp only [Matrix.mul_assoc]
  have hpowD : ∀ k : ℕ, D ^ k = diagonal (fun j => (hT.eigenvalues j : ℂ) ^ k) := by
    intro k
    induction k with
    | zero => ext a b; by_cases h : a = b <;> simp [h]
    | succ k ih =>
      rw [pow_succ, ih, diagonal_mul_diagonal]
      rfl
  -- HasSum of trace (T^k / k!)
  have hhas : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • T ^ k).trace)
      (NormedSpace.exp ℂ T).trace := by
    have hcont : Continuous (Matrix.trace : CMat n → ℂ) := by
      change Continuous (fun A : CMat n => ∑ i : n, A i i)
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    let trHom : CMat n →+ ℂ :=
      { toFun := Matrix.trace
        map_zero' := trace_zero n ℂ
        map_add' := trace_add }
    exact (NormedSpace.exp_series_hasSum_exp' T (𝕂 := ℂ)).map trHom hcont
  have hterm : ∀ k : ℕ, ((k.factorial : ℂ)⁻¹ • T ^ k).trace =
      ∑ j : n, ((k.factorial : ℂ)⁻¹ * (hT.eigenvalues j : ℂ) ^ k) := by
    intro k
    rw [trace_smul, hpow k, trace_mul_cycle, hUl, one_mul, hpowD k, trace_diagonal,
      smul_eq_mul, mul_sum]
  simp_rw [hterm] at hhas
  have hhas2 : HasSum (fun k : ℕ => ∑ j : n, ((k.factorial : ℂ)⁻¹ * (hT.eigenvalues j : ℂ) ^ k))
      (∑ j : n, ((Real.exp (hT.eigenvalues j) : ℝ) : ℂ)) := by
    refine hasSum_sum fun j _ => ?_
    have h1 := NormedSpace.exp_series_hasSum_exp' (hT.eigenvalues j : ℂ) (𝕂 := ℂ)
    rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at h1
    simpa [smul_eq_mul] using h1
  exact hhas.unique hhas2

/-- **Matrix Gibbs Variational Inequality**: for any finite-dimensional density matrix `Γ`
(`Γ ⪰ 0`, `Tr Γ = 1`) and any Hermitian matrix `T`,
`vNEntropy Γ + Re Tr(Γ T) ≤ log (Re Tr(exp T))`. -/
theorem matrix_gibbs_variational {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Γ T : CMat n} (hΓ_psd : Γ.PosSemidef) (hΓ_tr : Γ.trace = 1) (hT : T.IsHermitian) :
    vNEntropy hΓ_psd.isHermitian + (Γ * T).trace.re ≤
      Real.log (NormedSpace.exp ℂ T).trace.re := by
  let hΓ := hΓ_psd.isHermitian
  let U : CMat n := hΓ.eigenvectorUnitary
  let V : CMat n := hT.eigenvectorUnitary
  let p : n → ℝ := hΓ.eigenvalues
  let k : n → ℝ := hT.eigenvalues
  have hp_nn : ∀ i, 0 ≤ p i := hΓ_psd.eigenvalues_nonneg
  have hp_sum : ∑ i, p i = 1 := by
    have h1 := hΓ.trace_eq_sum_eigenvalues
    rw [hΓ_tr] at h1
    exact (Complex.ofReal_injective (by push_cast; exact h1)).symm
  have hZ_eq : (NormedSpace.exp ℂ T).trace.re = ∑ j, Real.exp (k j) := by
    rw [trace_exp_hermitian hT, Complex.re_sum]
    exact sum_congr rfl fun j _ => Complex.ofReal_re _
  let Z : ℝ := ∑ j, Real.exp (k j)
  have hZ_pos : 0 < Z := sum_pos (fun j _ => Real.exp_pos (k j)) univ_nonempty
  -- Overlap matrix W = Uᴴ * V is unitary, so w i j = ‖W i j‖² is doubly stochastic
  let W : CMat n := Uᴴ * V
  have hUl : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hΓ.eigenvectorUnitary.property)
  have hUr : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hΓ.eigenvectorUnitary.property)
  have hVl : Vᴴ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hT.eigenvectorUnitary.property)
  have hVr : V * Vᴴ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hT.eigenvectorUnitary.property)
  have hWl : Wᴴ * W = 1 := by
    calc Wᴴ * W = (Vᴴ * U) * (Uᴴ * V) := by simp [W, conjTranspose_mul]
      _ = Vᴴ * (U * Uᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUr, mul_one, hVl]
  have hWr : W * Wᴴ = 1 := mul_eq_one_comm.mp hWl
  let w : n → n → ℝ := fun i j => ‖W i j‖ ^ 2
  have hw_nn : ∀ i j, 0 ≤ w i j := fun _ _ => sq_nonneg _
  have hw_rows : ∀ i, ∑ j, w i j = 1 := by
    intro i
    have hii := congrFun (congrFun hWr i) i
    simp only [mul_apply, conjTranspose_apply, one_apply_eq] at hii
    apply Complex.ofReal_injective
    push_cast
    have : ∀ j, ((‖W i j‖ ^ 2 : ℝ) : ℂ) = W i j * star (W i j) := fun j => by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [w, this]
    exact hii
  have hw_cols : ∀ j, ∑ i, w i j = 1 := by
    intro j
    have hjj := congrFun (congrFun hWl j) j
    simp only [mul_apply, conjTranspose_apply, one_apply_eq] at hjj
    apply Complex.ofReal_injective
    push_cast
    have : ∀ i, ((‖W i j‖ ^ 2 : ℝ) : ℂ) = star (W i j) * W i j := fun i => by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [w, this]
    exact hjj
  -- Express (Γ * T).trace.re = ∑ i, ∑ j, w i j * (p i * k j)
  have htr_prod : (Γ * T).trace.re = ∑ i, ∑ j, w i j * (p i * k j) := by
    have hspecΓ : Γ = U * diagonal (fun i => (p i : ℂ)) * Uᴴ := by
      simpa [U, p, Matrix.star_eq_conjTranspose] using hΓ.spectral_theorem
    have hspecT : T = V * diagonal (fun j => (k j : ℂ)) * Vᴴ := by
      simpa [V, k, Matrix.star_eq_conjTranspose] using hT.spectral_theorem
    have h1 : (Γ * T).trace =
        (diagonal (fun i => (p i : ℂ)) * W * diagonal (fun j => (k j : ℂ)) * Wᴴ).trace := by
      rw [hspecΓ, hspecT]
      have : (U * diagonal (fun i => (p i : ℂ)) * Uᴴ) * (V * diagonal (fun j => (k j : ℂ)) * Vᴴ) =
          U * (diagonal (fun i => (p i : ℂ)) * W * diagonal (fun j => (k j : ℂ)) * Vᴴ) := by
        simp only [W, Matrix.mul_assoc]
      rw [this, trace_mul_comm]
      congr 1
      simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1]
    have h2 : (diagonal (fun i => (p i : ℂ)) * W * diagonal (fun j => (k j : ℂ)) * Wᴴ).trace =
        ∑ i, ∑ j, ((w i j * (p i * k j) : ℝ) : ℂ) := by
      simp only [trace, diag_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_diagonal, diagonal_mul, conjTranspose_apply]
      have hWsq : W i j * star (W i j) = ((w i j : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      push_cast
      rw [← hWsq]; ring
    rw [h2, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact sum_congr rfl fun j _ => Complex.ofReal_re _
  -- Apply scalar_tangent with shifted k' j = k j - log Z so ∑ exp (k' j) = 1
  rw [hZ_eq, htr_prod]
  unfold vNEntropy
  have hshift : ∀ i j, p i * ((k j - Real.log Z) - Real.log (p i)) ≤
      Real.exp (k j - Real.log Z) - p i := fun i j => scalar_tangent (p i) (k j - Real.log Z) (hp_nn i)
  have hsum_ineq :
      ∑ i, ∑ j, w i j * (p i * ((k j - Real.log Z) - Real.log (p i))) ≤
      ∑ i, ∑ j, w i j * (Real.exp (k j - Real.log Z) - p i) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hshift i j) (hw_nn i j)
  have hLHS : ∑ i, ∑ j, w i j * (p i * ((k j - Real.log Z) - Real.log (p i))) =
      (∑ i, ∑ j, w i j * (p i * k j)) - Real.log Z - ∑ i, p i * Real.log (p i) := by
    have h1 : ∀ i j, w i j * (p i * ((k j - Real.log Z) - Real.log (p i))) =
        w i j * (p i * k j) - w i j * (p i * Real.log Z) - w i j * (p i * Real.log (p i)) := by
      intro i j; ring
    simp_rw [h1, sum_sub_distrib]
    have ha : ∑ i, ∑ j, w i j * (p i * Real.log Z) = Real.log Z := by
      simp_rw [← sum_mul, hw_rows, one_mul, ← sum_mul, hp_sum, one_mul]
    have hb : ∑ i, ∑ j, w i j * (p i * Real.log (p i)) = ∑ i, p i * Real.log (p i) := by
      simp_rw [← sum_mul, hw_rows, one_mul]
    rw [ha, hb]
  have hRHS : ∑ i, ∑ j, w i j * (Real.exp (k j - Real.log Z) - p i) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib]
    have ha : ∑ i, ∑ j, w i j * Real.exp (k j - Real.log Z) = 1 := by
      rw [sum_comm]
      simp_rw [← sum_mul, hw_cols, one_mul, Real.exp_sub, Real.exp_log hZ_pos, ← sum_div]
      exact div_self hZ_pos.ne'
    have hb : ∑ i, ∑ j, w i j * p i = 1 := by
      simp_rw [← sum_mul, hw_rows, one_mul, hp_sum]
    rw [ha, hb, sub_self]
  rw [hLHS, hRHS] at hsum_ineq
  linarith

/-! ### Entrywise Exponential Domination & Dual Certificate -/

theorem matrix_pow_entry_le {n : Type*} [Fintype n] [DecidableEq n]
    (T : CMat n) (K : RMat n) (h : ∀ i j, ‖T i j‖ ≤ K i j) (m : ℕ) (i j : n) :
    ‖(T ^ m) i j‖ ≤ (K ^ m) i j := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split <;> simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    exact (norm_mul_le _ _).trans
      (mul_le_mul (ih i k) (h k j) (norm_nonneg _) ((norm_nonneg _).trans (ih i k)))

theorem matrix_exp_entry_le {n : Type*} [Fintype n] [DecidableEq n]
    (T : CMat n) (K : RMat n) (h : ∀ i j, ‖T i j‖ ≤ K i j) (i j : n) :
    ‖(NormedSpace.exp ℂ T) i j‖ ≤ (NormedSpace.exp ℝ K) i j := by
  have hT : HasSum (fun m : ℕ => ((m.factorial : ℂ)⁻¹ * (T ^ m) i j))
      ((NormedSpace.exp ℂ T) i j) := by
    have hc : Continuous (fun A : CMat n => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    let fHom : CMat n →+ ℂ :=
      { toFun := fun A => A i j
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hs := (NormedSpace.exp_series_hasSum_exp' T (𝕂 := ℂ)).map fHom hc
    simpa [fHom, smul_eq_mul] using hs
  have hK : HasSum (fun m : ℕ => ((m.factorial : ℝ)⁻¹ * (K ^ m) i j))
      ((NormedSpace.exp ℝ K) i j) := by
    have hc : Continuous (fun A : RMat n => A i j) :=
      (continuous_apply j).comp (continuous_apply i)
    let fHom : RMat n →+ ℝ :=
      { toFun := fun A => A i j
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hs := (NormedSpace.exp_series_hasSum_exp' K (𝕂 := ℝ)).map fHom hc
    simpa [fHom, smul_eq_mul] using hs
  refine hT.norm_le_of_bounded hK fun m => ?_
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (matrix_pow_entry_le T K h m i j) (by positivity)

private lemma exp_smul_one_mat {n : Type*} [Fintype n] [DecidableEq n]
    {𝕂 : Type*} [RCLike 𝕂] (c : 𝕂) :
    NormedSpace.exp 𝕂 (c • (1 : Matrix n n 𝕂)) = (NormedSpace.exp 𝕂 c) • (1 : Matrix n n 𝕂) := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (c • (1 : Matrix n n 𝕂)) (𝕂 := 𝕂)
  have h2 := NormedSpace.exp_series_hasSum_exp' c (𝕂 := 𝕂)
  have hc : Continuous (fun x : 𝕂 => x • (1 : Matrix n n 𝕂)) := continuous_id.smul continuous_const
  let sHom : 𝕂 →+ Matrix n n 𝕂 :=
    { toFun := fun x => x • (1 : Matrix n n 𝕂)
      map_zero' := zero_smul _ _
      map_add' := fun x y => add_smul x y _ }
  have h3 := h2.map sHom hc
  have heq : (fun k : ℕ => (k.factorial : 𝕂)⁻¹ • (c • (1 : Matrix n n 𝕂)) ^ k) =
      (fun k : ℕ => ((k.factorial : 𝕂)⁻¹ • c ^ k) • (1 : Matrix n n 𝕂)) := by
    funext k
    rw [smul_pow, one_pow, smul_smul, smul_eq_mul]
  rw [heq] at h1
  exact h1.unique h3

/-- Shifted trace domination: if `T` and real `K` have identical real diagonal entries and
`‖T i j‖ ≤ K i j` off-diagonal, then `Re Tr(exp ℂ T) ≤ Tr(exp ℝ K)`. -/
theorem trace_exp_domination {n : Type*} [Fintype n] [DecidableEq n]
    (T : CMat n) (K : RMat n)
    (hdiag : ∀ i, T i i = (K i i : ℂ))
    (hoff : ∀ i j, i ≠ j → ‖T i j‖ ≤ K i j) :
    (NormedSpace.exp ℂ T).trace.re ≤ (NormedSpace.exp ℝ K).trace := by
  let a : ℝ := ∑ i : n, |K i i|
  have ha_ge : ∀ i, 0 ≤ K i i + a := fun i => by
    have h1 : |K i i| ≤ a := single_le_sum (f := fun j => |K j j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    linarith [neg_abs_le (K i i)]
  let Ts : CMat n := T + (a : ℂ) • 1
  let Ks : RMat n := K + a • 1
  have hle : ∀ i j, ‖Ts i j‖ ≤ Ks i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [Ts, Ks, add_apply, smul_apply, one_apply_eq, smul_eq_mul, mul_one, hdiag i]
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_ge i)]
    · simp only [Ts, Ks, add_apply, smul_apply, one_apply_ne h, smul_eq_mul, mul_zero, add_zero]
      exact hoff i j h
  have hcommT : Commute T ((a : ℂ) • (1 : CMat n)) := by
    simp [Commute, SemiconjBy]
  have hcommK : Commute K (a • (1 : RMat n)) := by
    simp [Commute, SemiconjBy]
  have hexpT : NormedSpace.exp ℂ Ts = (Complex.exp (a : ℂ)) • NormedSpace.exp ℂ T := by
    rw [NormedSpace.exp_add_of_commute (𝕂 := ℂ) hcommT, exp_smul_one_mat,
      ← Complex.exp_eq_exp_ℂ, mul_smul_comm, mul_one]
  have hexpK : NormedSpace.exp ℝ Ks = (Real.exp a) • NormedSpace.exp ℝ K := by
    rw [NormedSpace.exp_add_of_commute (𝕂 := ℝ) hcommK, exp_smul_one_mat,
      ← Real.exp_eq_exp_ℝ, mul_smul_comm, mul_one]
  have hsum : (NormedSpace.exp ℂ Ts).trace.re ≤ (NormedSpace.exp ℝ Ks).trace := by
    simp only [trace, diag_apply, Complex.re_sum]
    refine sum_le_sum fun i _ => ?_
    exact (Complex.re_le_norm _).trans (matrix_exp_entry_le Ts Ks hle i i)
  rw [hexpT, hexpK, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      ← Complex.ofReal_exp, Complex.re_ofReal_mul] at hsum
  exact le_of_mul_le_mul_left hsum (Real.exp_pos a)

/-- **Dual Certificate Theorem (Pure States, Arbitrary Graph)**:
For any real symmetric matrix `K` with `K i j ≥ 0` off-diagonal (`i ≠ j`), and any complex
density matrix `Γ` (`Γ ⪰ 0`, `Tr Γ = 1`) with diagonal `p` and lower bounds `‖Γ i j‖ ≥ b i j`
off-diagonal:
`vNEntropy Γ ≤ log (Tr (exp K)) - ∑ i, p i * K i i - ∑_{i ≠ j} K i j * b i j`. -/
theorem dual_certificate {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Γ : CMat n} (hΓ_psd : Γ.PosSemidef) (hΓ_tr : Γ.trace = 1)
    (K : RMat n) (hK_sym : K.IsHermitian) (hK_off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (b : n → n → ℝ) (hb : ∀ i j, i ≠ j → b i j ≤ ‖Γ i j‖) :
    vNEntropy hΓ_psd.isHermitian ≤
      Real.log (NormedSpace.exp ℝ K).trace -
      (∑ i, (Γ i i).re * K i i) -
      (∑ i, ∑ j, if i ≠ j then K i j * b i j else 0) := by
  -- Define Hermitian T aligning each off-diagonal entry Γ i j
  let U : n → n → ℂ := fun i j =>
    if Γ j i = 0 then 1 else (Γ j i)⁻¹ * (‖Γ j i‖ : ℂ)
  -- Check U i j = conj (U j i), ‖U i j‖ = 1, and (Γ j i) * U i j = ‖Γ j i‖
  have hU_norm : ∀ i j, ‖U i j‖ = 1 := by
    intro i j
    unfold U
    split_ifs with h
    · simp
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  have hU_align : ∀ i j, Γ j i * U i j = (‖Γ j i‖ : ℂ) := by
    intro i j
    unfold U
    split_ifs with h
    · simp [h]
    · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  have hU_sym : ∀ i j, star (U j i) = U i j := by
    intro i j
    have hΓji : star (Γ i j) = Γ j i := by
      have := congrFun (congrFun hΓ_psd.isHermitian.eq j) i
      simpa [conjTranspose_apply] using this
    unfold U
    have hiff : Γ i j = 0 ↔ Γ j i = 0 := by
      rw [← hΓji]; simp
    by_cases h1 : Γ i j = 0 <;> by_cases h2 : Γ j i = 0
    · simp [h1, h2]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp only [if_neg h1, if_neg h2, star_mul', star_inv₀, hΓji, Complex.star_def, Complex.conj_ofReal]
      have hnorm_eq : ‖Γ i j‖ = ‖Γ j i‖ := by rw [← hΓji, norm_star]
      rw [hnorm_eq, mul_comm]
  let T : CMat n := Matrix.of fun i j => if i = j then (K i i : ℂ) else (K i j : ℂ) * U i j
  have hT_herm : T.IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, T, of_apply]
    by_cases h : j = i
    · subst h; simp
    · have hne : i ≠ j := Ne.symm h
      simp only [h, hne, ↓reduceIte]
      have hKij : K j i = K i j := by
        have := congrFun (congrFun hK_sym.eq i) j
        simpa [conjTranspose_apply] using this
      rw [star_mul', hU_sym i j, Complex.star_def, Complex.conj_ofReal, hKij, mul_comm]
  have hT_diag : ∀ i, T i i = (K i i : ℂ) := fun i => by simp [T]
  have hT_off : ∀ i j, i ≠ j → ‖T i j‖ ≤ K i j := by
    intro i j hij
    simp only [T, of_apply, hij, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hK_off i j hij), hU_norm i j, mul_one, le_refl]
  -- Apply Gibbs variational inequality + trace_exp_domination
  have hgibbs := matrix_gibbs_variational hΓ_psd hΓ_tr hT_herm
  have hdom := trace_exp_domination T K hT_diag hT_off
  have hexpT_pos : 0 < (NormedSpace.exp ℂ T).trace.re := by
    rw [trace_exp_hermitian hT_herm, Complex.re_sum]
    refine sum_pos (fun j _ => ?_) univ_nonempty
    rw [Complex.ofReal_re]
    exact Real.exp_pos _
  have hlog : Real.log (NormedSpace.exp ℂ T).trace.re ≤ Real.log (NormedSpace.exp ℝ K).trace :=
    Real.log_le_log hexpT_pos hdom
  -- Compute Re Tr(Γ * T) = ∑ i, (Γ i i).re * K i i + ∑_{i ≠ j} K i j * ‖Γ j i‖
  have htr : (Γ * T).trace.re =
      (∑ i, (Γ i i).re * K i i) + ∑ i, ∑ j, if i ≠ j then K i j * ‖Γ i j‖ else 0 := by
    simp only [trace, diag_apply, mul_apply, Complex.re_sum]
    have hsplit : ∀ j : n,
        ∑ i : n, (Γ j i * T i j).re =
        (Γ j j).re * K j j + ∑ i : n, if i ≠ j then K i j * ‖Γ j i‖ else 0 := by
      intro j
      have h1 : ∀ i : n, (Γ j i * T i j).re =
          (if i = j then (Γ j j).re * K j j else 0) +
          (if i ≠ j then K i j * ‖Γ j i‖ else 0) := by
        intro i
        by_cases h : i = j
        · subst h
          simp [T, Complex.mul_re]
        · simp only [T, of_apply, h, ↓reduceIte, zero_add]
          have hmul : Γ j i * ((K i j : ℂ) * U i j) = (K i j : ℂ) * (Γ j i * U i j) := by ring
          rw [hmul, hU_align i j, ← Complex.ofReal_mul, Complex.ofReal_re, if_pos h]
      simp_rw [h1, sum_add_distrib]
      congr 1
      rw [sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · simp
    simp_rw [hsplit, sum_add_distrib]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · rw [if_pos hij, if_pos hij]
      have hΓji : star (Γ i j) = Γ j i := by
        have := congrFun (congrFun hΓ_psd.isHermitian.eq j) i
        simpa [conjTranspose_apply] using this
      rw [← hΓji, norm_star]
    · rw [if_neg hij, if_neg hij]
  have htr_ge : (∑ i, (Γ i i).re * K i i) + (∑ i, ∑ j, if i ≠ j then K i j * b i j else 0) ≤
      (Γ * T).trace.re := by
    rw [htr]
    refine add_le_add_left (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) _
    by_cases hij : i ≠ j
    · rw [if_pos hij, if_pos hij]
      exact mul_le_mul_of_nonneg_left (hb i j hij) (hK_off i j hij)
    · rw [if_neg hij, if_neg hij]
  linarith

/-! ### General Negative-Off-Diagonal Entropy Minimum Theorem -/

/-- Power-series identity for `-x log x` on `[0, 1]`:
`-(x * log x) = (1 - x) - ∑' m, (1 - x)^(m + 2) / ((m + 2) * (m + 1))`. -/
theorem neg_mul_log_hasSum (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun m : ℕ => (1 - x) ^ (m + 2) / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)))
      ((1 - x) + x * Real.log x) := by
  -- Proof: integrate/telescope ∑_{m=0}^{N-1} t^{m+2} / ((m+2)(m+1)) = ∑ (1/(m+1) - 1/(m+2)) t^{m+2}
  -- = t * ∑_{k=1}^N t^k/k - ∑_{k=2}^{N+1} t^k/k = (t - 1) ∑_{k=1}^N t^k/k + t - t^{N+1}/(N+1)!
  -- And ∑_{k=1}^∞ t^k/k = -log(1 - t) for t = 1 - x ∈ [0, 1]!
  let t : ℝ := 1 - x
  have ht0 : 0 ≤ t := sub_nonneg.mpr hx1
  have ht1 : t ≤ 1 := by linarith
  -- Compute exact partial sums via telescoping!
  have hpartial : ∀ N : ℕ,
      ∑ m ∈ range N, t ^ (m + 2) / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
      t - t ^ (N + 1) / ((N + 1 : ℕ) : ℝ) - x * ∑ m ∈ range N, t ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero => simp [t]
    | succ N ih =>
      rw [sum_range_succ, sum_range_succ, ih]
      have h1 : (((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      have h2 : (((N + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
      have htx : t = 1 - x := rfl
      have hsplit : t ^ (N + 2) / (((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) =
          t ^ (N + 2) / ((N + 1 : ℕ) : ℝ) - t ^ (N + 2) / ((N + 2 : ℕ) : ℝ) := by
        field_simp
        push_cast; ring
      rw [hsplit]
      have hpow : t ^ (N + 2) = t ^ (N + 1) * (1 - x) := by rw [pow_succ]
      rw [mul_add]
      have : t ^ (N + 2) / ((N + 1 : ℕ) : ℝ) - t ^ (N + 1) / ((N + 1 : ℕ) : ℝ) =
          -x * (t ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) := by
        rw [hpow]; ring
      linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by positivity)]
  change Filter.Tendsto
    (fun N : ℕ => ∑ m ∈ range N, t ^ (m + 2) / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)))
    Filter.atTop (nhds ((1 - x) + x * Real.log x))
  simp_rw [hpartial]
  -- Two cases: x = 0 (t = 1) and x > 0 (0 ≤ t < 1)
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp only [zero_mul, sub_zero, add_zero, show t = 1 by dsimp [t]; ring, one_pow]
    have hlim : Filter.Tendsto (fun N : ℕ => (1 : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds (1 - 0)) := by
      refine Filter.Tendsto.sub tendsto_const_nhds ?_
      convert tendsto_one_div_add_atTop_nhds_zero_nat using 1
      ext N; push_cast; rfl
    simpa [sub_zero] using hlim
  · have ht_lt1 : t < 1 := by linarith
    have hlog_sum : HasSum (fun m : ℕ => t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (-Real.log (1 - t)) := by
      have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := t) (by rw [abs_of_nonneg ht0]; exact ht_lt1)
      simpa using h
    have hlog_tend := hlog_sum.tendsto_sum_nat
    have h1mt : 1 - t = x := by simp [t]
    rw [h1mt] at hlog_tend
    have htail : Filter.Tendsto (fun N : ℕ => t ^ (N + 1) / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun N => by positivity) (fun N => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      have hpow : t ^ (N + 1) ≤ 1 := pow_le_one₀ ht0 ht1
      simpa [one_div] using div_le_div_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ (N + 1 : ℕ))
    have hcomb := (tendsto_const_nhds (x := t)).sub htail |>.sub (hlog_tend.const_mul x)
    have htarget : t - 0 - x * (-Real.log x) = (1 - x) + x * Real.log x := by simp [t]
    rwa [htarget] at hcomb

/-- **General Negative-Off-Diagonal Entropy Minimum Theorem (any dimension `n`)**:
If `G` is a real symmetric PSD density matrix with all off-diagonal entries `G i j ≤ 0`,
and `H` is ANY complex PSD density matrix with `H i i = G i i` and `‖H i j‖ ≤ |G i j|`
for `i ≠ j`, then `vNEntropy G ≤ vNEntropy H`. -/
theorem negative_offdiag_min_entropy {n : Type*} [Fintype n] [DecidableEq n]
    {G : RMat n} (hG_psd : G.PosSemidef) (hG_tr : G.trace = 1)
    {H : CMat n} (hH_psd : H.PosSemidef) (hH_tr : H.trace = 1)
    (hdiag : ∀ i, H i i = (G i i : ℂ))
    (hoff : ∀ i j, i ≠ j → ‖H i j‖ ≤ -G i j) :
    vNEntropy (toComplex_posSemidef hG_psd).isHermitian ≤ vNEntropy hH_psd.isHermitian := by
  -- Every eigenvalue of any PSD density matrix lies in [0, 1]
  have heig_le1 : ∀ {X : CMat n} (hX : X.PosSemidef), X.trace = 1 → ∀ i,
      0 ≤ hX.isHermitian.eigenvalues i ∧ hX.isHermitian.eigenvalues i ≤ 1 := by
    intro X hX hXtr i
    have hnn := hX.eigenvalues_nonneg
    refine ⟨hnn i, ?_⟩
    have hsum : ∑ j, hX.isHermitian.eigenvalues j = 1 := by
      have h1 := hX.isHermitian.trace_eq_sum_eigenvalues
      rw [hXtr] at h1
      exact (Complex.ofReal_injective (by push_cast; exact h1)).symm
    rw [← hsum]
    exact single_le_sum (f := hX.isHermitian.eigenvalues) (fun j _ => hnn j) (mem_univ i)
  -- Express trace ((1 - X)^k) = ∑ i, (1 - λ_i)^k for Hermitian X
  have htr_pow : ∀ {X : CMat n} (hX : X.IsHermitian) (k : ℕ),
      ((1 - X) ^ k).trace.re = ∑ i, (1 - hX.eigenvalues i) ^ k := by
    intro X hX k
    let U : CMat n := hX.eigenvectorUnitary
    let lam : n → ℝ := hX.eigenvalues
    have hUl : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff'.mp hX.eigenvectorUnitary.property)
    have hUr : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hX.eigenvectorUnitary.property)
    let D : CMat n := diagonal (fun i => ((1 - lam i : ℝ) : ℂ))
    have h1X : 1 - X = U * D * Uᴴ := by
      have hspec : X = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
        simpa [U, lam, Matrix.star_eq_conjTranspose] using hX.spectral_theorem
      calc
        1 - X = U * 1 * Uᴴ - U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
          rw [mul_one, hUr]; congr 1
        _ = U * (1 - diagonal (fun i => (lam i : ℂ))) * Uᴴ := by
          rw [← sub_mul, ← mul_sub]
        _ = U * D * Uᴴ := by
          congr 2; ext a b
          by_cases h : a = b
          · subst h; simp [D]
          · simp [D, h]
    have hpow : ∀ m : ℕ, (1 - X) ^ m = U * D ^ m * Uᴴ := by
      intro m
      induction m with
      | zero => simp [hUr]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih, h1X]
        calc (U * D ^ m * Uᴴ) * (U * D * Uᴴ)
            = U * D ^ m * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (D ^ m * D) * Uᴴ := by rw [hUl, mul_one]; simp only [Matrix.mul_assoc]
    have hpowD : ∀ m : ℕ, D ^ m = diagonal (fun i => (((1 - lam i) ^ m : ℝ) : ℂ)) := by
      intro m
      induction m with
      | zero => ext a b; by_cases h : a = b <;> simp [h]
      | succ m ih =>
        rw [pow_succ, ih, diagonal_mul_diagonal]
        congr; ext i; simp [pow_succ]
    rw [hpow k, trace_mul_cycle, hUl, one_mul, hpowD k, trace_diagonal, Complex.re_sum]
    exact sum_congr rfl fun i _ => Complex.ofReal_re _
  -- Hence for any PSD density matrix X,
  -- HasSum (fun m => Tr((1 - X)^(m+2)).re / ((m+2)(m+1))) (Tr(1 - X).re - vNEntropy X)
  have hseries : ∀ {X : CMat n} (hX : X.PosSemidef) (hXtr : X.trace = 1),
      HasSum (fun m : ℕ => ((1 - X) ^ (m + 2)).trace.re / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)))
        (((1 - X).trace.re) - vNEntropy hX.isHermitian) := by
    intro X hX hXtr
    have hterm : ∀ m : ℕ,
        ((1 - X) ^ (m + 2)).trace.re / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) =
        ∑ i : n, (1 - hX.isHermitian.eigenvalues i) ^ (m + 2) /
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := fun m => by
      rw [htr_pow hX.isHermitian (m + 2), sum_div]
    simp_rw [hterm]
    have hsum := hasSum_sum fun i (_ : i ∈ univ) =>
      neg_mul_log_hasSum (hX.isHermitian.eigenvalues i)
        (heig_le1 hX hXtr i).1 (heig_le1 hX hXtr i).2
    have htarget : ∑ i : n, ((1 - hX.isHermitian.eigenvalues i) +
          hX.isHermitian.eigenvalues i * Real.log (hX.isHermitian.eigenvalues i)) =
        (1 - X).trace.re - vNEntropy hX.isHermitian := by
      rw [sum_add_distrib]
      have htr1 : ∑ i : n, (1 - hX.isHermitian.eigenvalues i) = (1 - X).trace.re := by
        simpa [pow_one] using (htr_pow hX.isHermitian 1).symm
      rw [htr1]
      unfold vNEntropy; ring
    rwa [htarget] at hsum
  -- Compare ‖(1 - H) i j‖ ≤ (1 - G) i j entrywise!
  have hGc_tr : (toComplex G).trace = 1 := by
    simp only [trace, diag_apply, toComplex, Matrix.map_apply]
    rw [← Complex.ofReal_sum]
    exact_mod_cast hG_tr
  have hentry : ∀ i j, ‖(1 - H) i j‖ ≤ (1 - G) i j := by
    intro i j
    by_cases h : i = j
    · subst h
      simp only [sub_apply, one_apply_eq, hdiag i]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      -- 0 ≤ 1 - G i i since G ⪰ 0 and Tr G = 1 implies G i i ≤ 1
      have hGii_le1 : G i i ≤ 1 := by
        have hnn : ∀ k : n, 0 ≤ G k k := fun k => by
          have := hG_psd.2 (Pi.single k 1)
          simpa [dotProduct, mulVec, Pi.single_apply] using this
        rw [← hG_tr]
        exact single_le_sum (f := fun k => G k k) (fun k _ => hnn k) (mem_univ i)
      rw [abs_of_nonneg (sub_nonneg.mpr hGii_le1)]
    · simp only [sub_apply, one_apply_ne h, zero_sub, norm_neg]
      exact hoff i j h
  have htr_le : ∀ m : ℕ, ((1 - H) ^ (m + 2)).trace.re ≤ ((1 - toComplex G) ^ (m + 2)).trace.re := by
    intro m
    have hG_pow : ((1 - toComplex G) ^ (m + 2)).trace.re = ((1 - G) ^ (m + 2)).trace := by
      have hmap : (1 - toComplex G) ^ (m + 2) = toComplex ((1 - G) ^ (m + 2)) := by
        have h1 : (1 - toComplex G) = toComplex (1 - G) := by
          ext a b; by_cases h : a = b <;> simp [toComplex, h]
        rw [h1]
        have hm : ∀ k : ℕ, (toComplex (1 - G)) ^ k = toComplex ((1 - G) ^ k) := by
          intro k; induction k with
          | zero => ext a b; by_cases h : a = b <;> simp [toComplex, h]
          | succ k ih =>
            rw [pow_succ, pow_succ, ih]
            ext a b; simp [toComplex, mul_apply]
        exact hm (m + 2)
      rw [hmap]
      simp [trace, diag_apply, toComplex]
    rw [hG_pow]
    simp only [trace, diag_apply, Complex.re_sum]
    refine sum_le_sum fun i _ => ?_
    exact (Complex.re_le_norm _).trans (matrix_pow_entry_le (1 - H) (1 - G) hentry (m + 2) i i)
  have hSG := hseries (toComplex_posSemidef hG_psd) hGc_tr
  have hSH := hseries hH_psd hH_tr
  have hsum_le : ((1 - H).trace.re - vNEntropy hH_psd.isHermitian) ≤
      ((1 - toComplex G).trace.re - vNEntropy (toComplex_posSemidef hG_psd).isHermitian) := by
    refine hasSum_le (fun m => ?_) hSH hSG
    exact div_le_div_of_nonneg_right (htr_le m) (by positivity)
  have htr_eq : (1 - H).trace.re = (1 - toComplex G).trace.re := by
    simp only [trace_sub, hH_tr, hGc_tr]
  linarith

end SignalInfo
