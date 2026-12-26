import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Fin.Tuple.Sort
import Gram

/- One block of the physical space: the clock levels of one energy
   against the levels of the rest with the opposite energy. A vector of
   the block is a rectangular matrix of coefficients. Two such vectors
   differ by a unitary on each side exactly when they have the same
   Schmidt coefficients, and each is carried to a diagonal form that is
   unique. -/
namespace Schmidt
open Matrix Polynomial
open scoped ComplexOrder

section General
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Two vectors of a block that differ by a unitary on the clock levels
    and a unitary on the levels of the rest. -/
def Same [DecidableEq m] [DecidableEq n] (A B : Matrix m n ℂ) : Prop :=
  ∃ U ∈ unitaryGroup m ℂ, ∃ V ∈ unitaryGroup n ℂ, B = U * A * V

/-- The weight of a block: the squared length of its vector. -/
noncomputable def weight (A : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ ^ 2

theorem trace_gram (A : Matrix m n ℂ) : (A * Aᴴ).trace = (weight A : ℂ) := by
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, weight, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem conj_gram [DecidableEq n] (U : Matrix m m ℂ) (V : Matrix n n ℂ)
    (hV : V ∈ unitaryGroup n ℂ) (A : Matrix m n ℂ) :
    U * A * V * (U * A * V)ᴴ = U * (A * Aᴴ) * star U := by
  have hVV : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hV
  calc U * A * V * (U * A * V)ᴴ = U * (A * (V * Vᴴ) * Aᴴ) * Uᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = U * (A * Aᴴ) * star U := by rw [hVV, Matrix.mul_one, star_eq_conjTranspose]

theorem trace_conj [DecidableEq m] (U : Matrix m m ℂ) (hU : U ∈ unitaryGroup m ℂ)
    (H : Matrix m m ℂ) : (U * H * star U).trace = H.trace := by
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, mem_unitaryGroup_iff'.mp hU,
    Matrix.mul_one]

/-- **The complete invariant of one block.** Two vectors differ by a
    unitary on each side exactly when `A * Aᴴ` and `B * Bᴴ` have the same
    characteristic polynomial, that is, the same Schmidt coefficients
    with the same multiplicities. -/
theorem same_iff [DecidableEq m] [DecidableEq n] (A B : Matrix m n ℂ) :
    Same A B ↔ (A * Aᴴ).charpoly = (B * Bᴴ).charpoly := by
  constructor
  · rintro ⟨U, hU, V, hV, rfl⟩
    rw [conj_gram U V hV A, Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc,
      mem_unitaryGroup_iff'.mp hU, Matrix.mul_one]
  · intro h
    have hA := isHermitian_mul_conjTranspose_self A
    have hB := isHermitian_mul_conjTranspose_self B
    have ev : hA.eigenvalues = hB.eigenvalues := (hA.eigenvalues_eq_eigenvalues_iff hB).mpr h
    have gram : B * Bᴴ = ((hB.eigenvectorUnitary : Matrix m m ℂ) *
        star (hA.eigenvectorUnitary : Matrix m m ℂ) * A) *
        ((hB.eigenvectorUnitary : Matrix m m ℂ) *
        star (hA.eigenvectorUnitary : Matrix m m ℂ) * A)ᴴ := by
      calc B * Bᴴ = (hB.eigenvectorUnitary : Matrix m m ℂ) *
            (star (hA.eigenvectorUnitary : Matrix m m ℂ) * (A * Aᴴ) *
              (hA.eigenvectorUnitary : Matrix m m ℂ)) *
            star (hB.eigenvectorUnitary : Matrix m m ℂ) := by
            rw [hA.star_mul_self_mul_eq_diagonal, ev]
            exact hB.spectral_theorem
        _ = _ := by
            simp only [conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
              Matrix.mul_assoc]
    obtain ⟨V, hV, e⟩ := Gram.right B _ gram
    exact ⟨_, mul_mem hB.eigenvectorUnitary.2 (unitary.star_mem hA.eigenvectorUnitary.2),
      V, hV, e⟩

/-- Vectors that differ by unitaries on the two sides have the same
    weight. -/
theorem weight_eq [DecidableEq m] [DecidableEq n] (A B : Matrix m n ℂ) (h : Same A B) :
    weight A = weight B := by
  obtain ⟨U, hU, V, hV, rfl⟩ := h
  apply Complex.ofReal_injective
  rw [← trace_gram, ← trace_gram, conj_gram U V hV A, trace_conj U hU]

end General

/-- The first `k` basis vectors of a space of `m` dimensions, as the
    columns of a matrix. -/
def emb (m k : ℕ) : Matrix (Fin m) (Fin k) ℂ := Matrix.of fun i j => if (i : ℕ) = j then 1 else 0

theorem emb_isometry {m k : ℕ} (h : k ≤ m) : (emb m k)ᴴ * emb m k = 1 := by
  ext j j'
  simp only [mul_apply, conjTranspose_apply, emb, of_apply, one_apply]
  rw [Finset.sum_eq_single (⟨j, j.2.trans_le h⟩ : Fin m)]
  · simp [Fin.ext_iff]
  · intro i _ hi
    have : (i : ℕ) ≠ j := fun e => hi (Fin.ext e)
    simp [this]
  · simp

/-- The vector of a block with given squared Schmidt coefficients:
    their square roots on the diagonal, zero elsewhere. -/
noncomputable def diag (m n : ℕ) (s : Fin (min m n) → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  emb m (min m n) * diagonal (fun k => ((Real.sqrt (s k) : ℝ) : ℂ)) * (emb n (min m n))ᴴ

theorem diag_gram {m n : ℕ} (s : Fin (min m n) → ℝ) (pos : ∀ k, 0 ≤ s k) :
    diag m n s * (diag m n s)ᴴ
      = emb m (min m n) * (diagonal (fun k => (s k : ℂ)) * (emb m (min m n))ᴴ) := by
  have sq : (diagonal fun k => ((Real.sqrt (s k) : ℝ) : ℂ)) *
      (diagonal fun k => ((Real.sqrt (s k) : ℝ) : ℂ))ᴴ = diagonal fun k => (s k : ℂ) := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext k
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (pos k)]
  unfold diag
  calc _ = emb m (min m n) * ((diagonal fun k => ((Real.sqrt (s k) : ℝ) : ℂ)) *
        ((emb n (min m n))ᴴ * emb n (min m n)) *
        (diagonal fun k => ((Real.sqrt (s k) : ℝ) : ℂ))ᴴ) * (emb m (min m n))ᴴ := by
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = _ := by rw [emb_isometry (min_le_right m n), Matrix.mul_one, sq, Matrix.mul_assoc]

/-- The characteristic polynomial of the diagonal form shows its
    coefficients. -/
theorem diag_charpoly {m n : ℕ} (s : Fin (min m n) → ℝ) (pos : ∀ k, 0 ≤ s k) :
    (X : ℂ[X]) ^ min m n * (diag m n s * (diag m n s)ᴴ).charpoly
      = X ^ m * ∏ k, (X - C (s k : ℂ)) := by
  have e := charpoly_mul_comm' (emb m (min m n))
    (diagonal (fun k => (s k : ℂ)) * (emb m (min m n))ᴴ)
  rw [Fintype.card_fin, Fintype.card_fin, Matrix.mul_assoc, emb_isometry (min_le_left m n),
    Matrix.mul_one, charpoly_diagonal] at e
  rw [diag_gram s pos]
  exact e

/-- The weight of the diagonal form is the sum of its coefficients. -/
theorem diag_weight {m n : ℕ} (s : Fin (min m n) → ℝ) (pos : ∀ k, 0 ≤ s k) :
    weight (diag m n s) = ∑ k, s k := by
  apply Complex.ofReal_injective
  rw [← trace_gram, diag_gram s pos, trace_mul_comm, Matrix.mul_assoc,
    emb_isometry (min_le_left m n), Matrix.mul_one, trace_diagonal, Complex.ofReal_sum]

/-- The eigenvalues of a positive matrix, listed from the largest down. -/
theorem sorted {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (hH : H.PosSemidef) :
    ∃ t : Fin k → ℝ, Antitone t ∧ (∀ i, 0 ≤ t i) ∧ H.charpoly = ∏ i, (X - C (t i : ℂ)) := by
  refine ⟨hH.1.eigenvalues ∘ Tuple.sort hH.1.eigenvalues ∘ Fin.rev, ?_,
    fun i => hH.eigenvalues_nonneg _, ?_⟩
  · intro i j hij
    exact Tuple.monotone_sort hH.1.eigenvalues (Fin.rev_le_rev.mpr hij)
  · rw [hH.1.charpoly_eq]
    exact ((Fin.revPerm.trans (Tuple.sort hH.1.eigenvalues)).prod_comp
      fun i => X - C (hH.1.eigenvalues i : ℂ)).symm

/-- A list of real numbers from the largest down is fixed by the
    polynomial that has them as roots. -/
theorem antitone_unique {k : ℕ} (t t' : Fin k → ℝ) (ht : Antitone t) (ht' : Antitone t')
    (h : ∏ i, (X - C (t i : ℂ)) = ∏ i, (X - C (t' i : ℂ))) : t = t' := by
  have roots : ∀ u : Fin k → ℝ,
      (∏ i, (X - C (u i : ℂ))).roots = Multiset.map (fun i => (u i : ℂ)) Finset.univ.val := by
    intro u
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have e := congrArg (fun p : ℂ[X] => p.roots.map Complex.re) h
  simp only [roots, Multiset.map_map, Function.comp_def, Complex.ofReal_re] at e
  rw [Fin.univ_val_map, Fin.univ_val_map] at e
  have p : List.Perm (List.ofFn t) (List.ofFn t') := Multiset.coe_eq_coe.mp e
  exact List.ofFn_injective (List.eq_of_perm_of_sorted p ht.ofFn_sorted ht'.ofFn_sorted)

/-- **Diagonal form.** Every vector of a block is carried by unitaries on
    the two sides to a diagonal form whose squared coefficients are
    nonnegative and run from the largest down. There are
    `min m n` of them. -/
theorem normal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ s : Fin (min m n) → ℝ, Antitone s ∧ (∀ k, 0 ≤ s k) ∧ Same A (diag m n s) := by
  suffices h : ∃ s : Fin (min m n) → ℝ, Antitone s ∧ (∀ k, 0 ≤ s k) ∧
      (X : ℂ[X]) ^ min m n * (A * Aᴴ).charpoly = X ^ m * ∏ k, (X - C (s k : ℂ)) by
    obtain ⟨s, hs, pos, e⟩ := h
    refine ⟨s, hs, pos, (same_iff _ _).mpr ?_⟩
    rw [← diag_charpoly s pos] at e
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) e
  rcases le_total m n with h | h
  · obtain ⟨t, ht, pos, e⟩ := sorted (A * Aᴴ) (posSemidef_self_mul_conjTranspose A)
    have hk : min m n = m := min_eq_left h
    have hp : (X : ℂ[X]) ^ min m n = X ^ m := by rw [hk]
    refine ⟨t ∘ Fin.cast hk, fun i j hij => ht hij, fun k => pos _, ?_⟩
    rw [hp, e]
    congr 1
    exact (Fin.prod_congr' (fun i => X - C (t i : ℂ)) hk).symm
  · obtain ⟨t, ht, pos, e⟩ := sorted (Aᴴ * A) (posSemidef_conjTranspose_mul_self A)
    have hk : min m n = n := min_eq_right h
    have hp : (X : ℂ[X]) ^ min m n = X ^ n := by rw [hk]
    have c := charpoly_mul_comm' A Aᴴ
    rw [Fintype.card_fin, Fintype.card_fin] at c
    refine ⟨t ∘ Fin.cast hk, fun i j hij => ht hij, fun k => pos _, ?_⟩
    rw [hp, c, e]
    congr 1
    exact (Fin.prod_congr' (fun i => X - C (t i : ℂ)) hk).symm

/-- **The diagonal form is unique.** -/
theorem diag_injective {m n : ℕ} (s s' : Fin (min m n) → ℝ) (hs : Antitone s)
    (hs' : Antitone s') (pos : ∀ k, 0 ≤ s k) (pos' : ∀ k, 0 ≤ s' k)
    (h : Same (diag m n s) (diag m n s')) : s = s' := by
  have e1 := diag_charpoly s pos
  rw [(same_iff _ _).mp h, diag_charpoly s' pos'] at e1
  exact antitone_unique s s' hs hs' (mul_left_cancel₀ (pow_ne_zero m X_ne_zero) e1.symm)

#print axioms trace_gram
#print axioms conj_gram
#print axioms trace_conj
#print axioms same_iff
#print axioms weight_eq
#print axioms emb_isometry
#print axioms diag_gram
#print axioms diag_charpoly
#print axioms diag_weight
#print axioms sorted
#print axioms antitone_unique
#print axioms normal
#print axioms diag_injective
end Schmidt
