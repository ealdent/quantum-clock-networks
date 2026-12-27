import Unique

/- From energies that are diagonal to any Hermitian energies. `Divisions`
   takes the levels of clock and rest grouped by energy. Here the clock
   energy `Hc` and the energy `Hr` of the rest are any Hermitian matrices
   on any finite sets of levels. The spectral theorem gives each a basis
   of eigenvectors. Grouping the eigenvectors by eigenvalue turns the
   pair into the grouped form, and every notion of `Divisions` goes with
   it. So the classification holds as it stands: the admissible divisions
   up to equivalence are the labels, and the labels are counted by the
   multiplicities of the eigenvalues. -/
namespace General
open Matrix
open scoped Kronecker

section Move
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- A change of basis between two sets of levels: a matrix whose
    conjugate transpose is its inverse on both sides. -/
def Iso (P : Matrix X Y ℂ) : Prop := Pᴴ * P = 1 ∧ P * Pᴴ = 1

/-- An operator seen in the new basis. -/
noncomputable def move (P : Matrix X Y ℂ) (M : Matrix X X ℂ) : Matrix Y Y ℂ := Pᴴ * M * P

theorem iso_conj {P : Matrix X Y ℂ} (h : Iso P) : Iso Pᴴ := by
  unfold Iso
  rw [conjTranspose_conjTranspose]
  exact ⟨h.2, h.1⟩

theorem move_mul {P : Matrix X Y ℂ} (h : Iso P) (M N : Matrix X X ℂ) :
    move P (M * N) = move P M * move P N := by
  unfold move
  calc Pᴴ * (M * N) * P = Pᴴ * M * (1 : Matrix X X ℂ) * N * P := by
        rw [Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = Pᴴ * M * (P * Pᴴ) * N * P := by rw [h.2]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem move_one {P : Matrix X Y ℂ} (h : Iso P) : move P 1 = 1 := by
  unfold move
  rw [Matrix.mul_one, h.1]

omit [DecidableEq X] [DecidableEq Y] [Fintype Y] in
theorem move_star (P : Matrix X Y ℂ) (M : Matrix X X ℂ) : move P (star M) = star (move P M) := by
  unfold move
  rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- A unitary stays unitary in the new basis. -/
theorem move_unitary {P : Matrix X Y ℂ} (h : Iso P) {M : Matrix X X ℂ}
    (hM : M ∈ unitaryGroup X ℂ) : move P M ∈ unitaryGroup Y ℂ := by
  rw [mem_unitaryGroup_iff', ← move_star, ← move_mul h, mem_unitaryGroup_iff'.mp hM, move_one h]

/-- Going to the new basis and back gives the operator again. -/
theorem move_back {P : Matrix X Y ℂ} (h : Iso P) (M : Matrix X X ℂ) :
    move Pᴴ (move P M) = M := by
  unfold move
  rw [conjTranspose_conjTranspose]
  calc P * (Pᴴ * M * P) * Pᴴ = (P * Pᴴ) * M * (P * Pᴴ) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [h.2, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq X] [DecidableEq Y] [Fintype Y] in
theorem move_hermitian (P : Matrix X Y ℂ) {M : Matrix X X ℂ} (hM : M.IsHermitian) :
    (move P M).IsHermitian :=
  isHermitian_conjTranspose_mul_mul P hM

/-- The spectrum is the same in the new basis. -/
theorem move_charpoly {P : Matrix X Y ℂ} (h : Iso P) (card : Fintype.card X = Fintype.card Y)
    (M : Matrix X X ℂ) : (move P M).charpoly = M.charpoly := by
  have e := charpoly_mul_comm' Pᴴ (M * P)
  rw [Matrix.mul_assoc M, h.2, Matrix.mul_one, card] at e
  unfold move
  rw [Matrix.mul_assoc]
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) e

theorem move_mulVec {P : Matrix X Y ℂ} (h : Iso P) (M : Matrix X X ℂ) (x : X → ℂ) :
    move P M *ᵥ (Pᴴ *ᵥ x) = Pᴴ *ᵥ (M *ᵥ x) := by
  unfold move
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, h.2, Matrix.mul_one]

/-- A vector keeps its length in the new basis. -/
theorem move_dot {P : Matrix X Y ℂ} (h : Iso P) (x : X → ℂ) :
    star (Pᴴ *ᵥ x) ⬝ᵥ (Pᴴ *ᵥ x) = star x ⬝ᵥ x := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, conjTranspose_conjTranspose, h.2,
    vecMul_one]

end Move

section Pair
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

/-- An admissible division, for any energies of clock and rest: the
    first one moved by a unitary `W`, such that the constraint seen from
    it is again a clock energy plus an energy of the rest, with the
    spectra of the first division. -/
def Admissible (Hc : Matrix I I ℂ) (Hr : Matrix J J ℂ) (W : Matrix (I × J) (I × J) ℂ) : Prop :=
  W ∈ unitaryGroup (I × J) ℂ ∧
    ∃ (g : Matrix I I ℂ) (h : Matrix J J ℂ), g.IsHermitian ∧ h.IsHermitian ∧
      g.charpoly = Hc.charpoly ∧ h.charpoly = Hr.charpoly ∧
      star W * Splits.constraint Hc Hr * W = Splits.constraint g h

/-- Two divisions are equivalent for the vector `Ω`: a unitary that
    commutes with the constraint and keeps `Ω` up to a phase carries the
    clock of the first to the clock of the second and the rest to the
    rest. -/
def Equivalent (Hc : Matrix I I ℂ) (Hr : Matrix J J ℂ) (Ω : I × J → ℂ)
    (W₁ W₂ : Matrix (I × J) (I × J) ℂ) : Prop :=
  ∃ U ∈ unitaryGroup (I × J) ℂ, ∃ u ∈ unitaryGroup I ℂ, ∃ v ∈ unitaryGroup J ℂ, ∃ c : ℂ,
    Splits.constraint Hc Hr * U = U * Splits.constraint Hc Hr ∧ U * W₁ = W₂ * (u ⊗ₖ v) ∧
    star c * c = 1 ∧ U *ᵥ Ω = c • Ω

theorem iso_kron {A : Matrix I K ℂ} {B : Matrix J L ℂ} (hA : Iso A) (hB : Iso B) :
    Iso (A ⊗ₖ B) := by
  unfold Iso
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hA.1, hA.2, hB.1,
    hB.2, one_kronecker_one, one_kronecker_one]
  exact ⟨rfl, rfl⟩

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L] in
theorem move_kron (A : Matrix I K ℂ) (B : Matrix J L ℂ) (u : Matrix I I ℂ) (v : Matrix J J ℂ) :
    move (A ⊗ₖ B) (u ⊗ₖ v) = move A u ⊗ₖ move B v := by
  unfold move
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- The constraint in new bases of clock and rest is the constraint of
    the two energies in the new bases. -/
theorem move_constraint {A : Matrix I K ℂ} {B : Matrix J L ℂ} (hA : Iso A) (hB : Iso B)
    (Hc : Matrix I I ℂ) (Hr : Matrix J J ℂ) :
    move (A ⊗ₖ B) (Splits.constraint Hc Hr) = Splits.constraint (move A Hc) (move B Hr) := by
  have a := move_kron A B Hc 1
  have b := move_kron A B 1 Hr
  rw [move_one hB] at a
  rw [move_one hA] at b
  unfold Splits.constraint
  rw [← a, ← b]
  unfold move
  rw [Matrix.mul_add, Matrix.add_mul]

/-- An admissible division stays admissible in new bases of clock and
    rest. -/
theorem admissible_move {A : Matrix I K ℂ} {B : Matrix J L ℂ} (hA : Iso A) (hB : Iso B)
    (cI : Fintype.card I = Fintype.card K) (cJ : Fintype.card J = Fintype.card L)
    (Hc : Matrix I I ℂ) (Hr : Matrix J J ℂ) (W : Matrix (I × J) (I × J) ℂ)
    (h : Admissible Hc Hr W) : Admissible (move A Hc) (move B Hr) (move (A ⊗ₖ B) W) := by
  obtain ⟨uW, g, k, hg, hk, sc, sr, e⟩ := h
  have hP := iso_kron hA hB
  refine ⟨move_unitary hP uW, move A g, move B k, move_hermitian A hg, move_hermitian B hk,
    ?_, ?_, ?_⟩
  · rw [move_charpoly hA cI, move_charpoly hA cI, sc]
  · rw [move_charpoly hB cJ, move_charpoly hB cJ, sr]
  · rw [← move_constraint hA hB, ← move_star, ← move_mul hP, ← move_mul hP, e,
      move_constraint hA hB]

/-- Equivalent divisions stay equivalent in new bases of clock and
    rest. -/
theorem equivalent_move {A : Matrix I K ℂ} {B : Matrix J L ℂ} (hA : Iso A) (hB : Iso B)
    (Hc : Matrix I I ℂ) (Hr : Matrix J J ℂ) (Ω : I × J → ℂ)
    (W₁ W₂ : Matrix (I × J) (I × J) ℂ) (h : Equivalent Hc Hr Ω W₁ W₂) :
    Equivalent (move A Hc) (move B Hr) ((A ⊗ₖ B)ᴴ *ᵥ Ω) (move (A ⊗ₖ B) W₁)
      (move (A ⊗ₖ B) W₂) := by
  obtain ⟨U, hU, u, hu, v, hv, c, cU, eU, hc, oU⟩ := h
  have hP := iso_kron hA hB
  refine ⟨move (A ⊗ₖ B) U, move_unitary hP hU, move A u, move_unitary hA hu, move B v,
    move_unitary hB hv, c, ?_, ?_, hc, ?_⟩
  · rw [← move_constraint hA hB, ← move_mul hP, ← move_mul hP, cU]
  · rw [← move_kron, ← move_mul hP, ← move_mul hP, eU]
  · rw [move_mulVec hP, oU, mulVec_smul]

end Pair

section Diagonal
variable {X : Type*} [Fintype X] [DecidableEq X] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- How many levels a map sends to `e`. -/
def mult (f : X → ι) (e : ι) : ℕ := Fintype.card {x // f x = e}

/-- The levels grouped by the value of a map. -/
noncomputable def index (f : X → ι) : X ≃ Divisions.Levels (mult f) :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun e => Fintype.equivFin {x // f x = e})

omit [DecidableEq X] [Fintype ι] in
theorem index_symm (f : X → ι) (p : Divisions.Levels (mult f)) : f ((index f).symm p) = p.1 := by
  have h : ((index f) ((index f).symm p)).1 = f ((index f).symm p) := rfl
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The eigenvectors of a Hermitian matrix, grouped by the value of a
    map on their labels. -/
noncomputable def basis {H : Matrix X X ℂ} (hH : H.IsHermitian) (f : X → ι) :
    Matrix X (Divisions.Levels (mult f)) ℂ :=
  (hH.eigenvectorUnitary : Matrix X X ℂ).submatrix id (index f).symm

theorem basis_iso {H : Matrix X X ℂ} (hH : H.IsHermitian) (f : X → ι) : Iso (basis hH f) := by
  have u1 : star (hH.eigenvectorUnitary : Matrix X X ℂ) * (hH.eigenvectorUnitary : Matrix X X ℂ)
      = 1 := mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have u2 : (hH.eigenvectorUnitary : Matrix X X ℂ) * star (hH.eigenvectorUnitary : Matrix X X ℂ)
      = 1 := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  unfold Iso basis
  rw [conjTranspose_submatrix, ← star_eq_conjTranspose]
  constructor
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, u1, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, u2, submatrix_id_id]

omit [Fintype ι] in
/-- **The spectral theorem, grouped.** If the map gives each eigenvector
    its eigenvalue through `ε`, the matrix in the basis of grouped
    eigenvectors is the energy with levels grouped by energy. -/
theorem basis_diagonal {H : Matrix X X ℂ} (hH : H.IsHermitian) (f : X → ι) (ε : ι → ℝ)
    (hf : ∀ x, ε (f x) = hH.eigenvalues x) :
    move (basis hH f) H = Kernel.energy (mult f) ε := by
  have s : (star (hH.eigenvectorUnitary : Matrix X X ℂ) * H
        * (hH.eigenvectorUnitary : Matrix X X ℂ)).submatrix (index f).symm (index f).symm
      = (star (hH.eigenvectorUnitary : Matrix X X ℂ)).submatrix (index f).symm id * H
        * (hH.eigenvectorUnitary : Matrix X X ℂ).submatrix id (index f).symm := by
    rw [submatrix_mul (star (hH.eigenvectorUnitary : Matrix X X ℂ) * H) _ _ id _
        Function.bijective_id,
      submatrix_mul (star (hH.eigenvectorUnitary : Matrix X X ℂ)) H _ id id
        Function.bijective_id, submatrix_id_id]
  unfold move basis Kernel.energy
  rw [conjTranspose_submatrix, ← star_eq_conjTranspose, ← s, hH.star_mul_self_mul_eq_diagonal,
    submatrix_diagonal_equiv]
  congr 1
  funext p
  show ((hH.eigenvalues ((index f).symm p) : ℝ) : ℂ) = ((ε p.1 : ℝ) : ℂ)
  rw [← hf, index_symm f p]

end Diagonal

section Energies
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Hc : Matrix I I ℂ} {Hr : Matrix J J ℂ}

/-- The energies: those of the clock, and those of the rest with the
    sign reversed. A clock level of energy `e` pairs with levels of the
    rest of energy `-e`. -/
noncomputable def energies (hc : Hc.IsHermitian) (hr : Hr.IsHermitian) : Finset ℝ :=
  Finset.univ.image hc.eigenvalues ∪ Finset.univ.image fun j => -hr.eigenvalues j

/-- The energy of an eigenvector of the clock. -/
noncomputable def clockEnergy (hc : Hc.IsHermitian) (hr : Hr.IsHermitian) (i : I) :
    energies hc hr :=
  ⟨hc.eigenvalues i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-- The energy of an eigenvector of the rest, with the sign reversed. -/
noncomputable def restEnergy (hc : Hc.IsHermitian) (hr : Hr.IsHermitian) (j : J) :
    energies hc hr :=
  ⟨-hr.eigenvalues j,
    Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun j => -hr.eigenvalues j) (Finset.mem_univ j))⟩

/-- How many clock levels have the energy `e`. -/
noncomputable def clock (hc : Hc.IsHermitian) (hr : Hr.IsHermitian) : energies hc hr → ℕ :=
  mult (clockEnergy hc hr)

/-- How many levels of the rest have the energy `-e`. -/
noncomputable def rest (hc : Hc.IsHermitian) (hr : Hr.IsHermitian) : energies hc hr → ℕ :=
  mult (restEnergy hc hr)

/-- The number of clock levels at `e` is the multiplicity of `e` among
    the eigenvalues of the clock energy. -/
theorem clock_eq (hc : Hc.IsHermitian) (hr : Hr.IsHermitian) (e : energies hc hr) :
    clock hc hr e = Fintype.card {i // hc.eigenvalues i = (e : ℝ)} :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff)

/-- The number of levels of the rest at `e` is the multiplicity of `-e`
    among the eigenvalues of the energy of the rest. -/
theorem rest_eq (hc : Hc.IsHermitian) (hr : Hr.IsHermitian) (e : energies hc hr) :
    rest hc hr e = Fintype.card {j // hr.eigenvalues j = -(e : ℝ)} :=
  Fintype.card_congr
    (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff.trans neg_eq_iff_eq_neg)

/-- Bases of clock and rest in which the two energies are diagonal with
    levels grouped by energy. -/
theorem diagonalize (hc : Hc.IsHermitian) (hr : Hr.IsHermitian) :
    ∃ (ε : energies hc hr → ℝ) (A : Matrix I (Divisions.Levels (clock hc hr)) ℂ)
      (B : Matrix J (Divisions.Levels (rest hc hr)) ℂ),
      Function.Injective ε ∧ Iso A ∧ Iso B ∧
      Fintype.card I = Fintype.card (Divisions.Levels (clock hc hr)) ∧
      Fintype.card J = Fintype.card (Divisions.Levels (rest hc hr)) ∧
      move A Hc = Kernel.energy (clock hc hr) ε ∧ move B Hr = Kernel.energy (rest hc hr) (-ε) :=
  ⟨Subtype.val, basis hc (clockEnergy hc hr), basis hr (restEnergy hc hr),
    Subtype.val_injective, basis_iso hc _, basis_iso hr _,
    Fintype.card_congr (index (clockEnergy hc hr)), Fintype.card_congr (index (restEnergy hc hr)),
    basis_diagonal hc _ _ fun _ => rfl, basis_diagonal hr _ _ fun _ => neg_neg _⟩

/-- **Divisions up to equivalence are the labels, for any Hermitian
    energies.** Let the clock energy and the energy of the rest be
    Hermitian, and let `Ω` be a physical vector of length one. There is a
    map from divisions to labels with these properties. It gives every
    admissible division a label. Two admissible divisions are equivalent
    exactly when it gives them the same label. Every label is the label
    of an admissible division. The labels take
    `(B - 1) + ∑ e, (min (clock e) (rest e) - 1)` real numbers, where
    `clock e` and `rest e` are the multiplicities of `e` and `-e` among
    the eigenvalues of the two energies, and `B` is the number of
    energies at which both are positive. -/
theorem classification (hc : Hc.IsHermitian) (hr : Hr.IsHermitian) (Ω : I × J → ℂ)
    (hΩ : Splits.constraint Hc Hr *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1) :
    ∃ label : Matrix (I × J) (I × J) ℂ →
        ∀ e : energies hc hr, Fin (min (clock hc hr e) (rest hc hr e)) → ℝ,
      (∀ W, Admissible Hc Hr W →
        label W ∈ Family.Labels fun e => min (clock hc hr e) (rest hc hr e)) ∧
      (∀ W₁ W₂, Admissible Hc Hr W₁ → Admissible Hc Hr W₂ →
        (Equivalent Hc Hr Ω W₁ W₂ ↔ label W₁ = label W₂)) ∧
      (∀ s ∈ Family.Labels fun e => min (clock hc hr e) (rest hc hr e),
        ∃ W, Admissible Hc Hr W ∧ label W = s) ∧
      Module.finrank ℝ (vectorSpan ℝ (Family.Labels fun e => min (clock hc hr e) (rest hc hr e)))
        = (Fintype.card {e // 0 < clock hc hr e ∧ 0 < rest hc hr e} - 1)
          + ∑ e, (min (clock hc hr e) (rest hc hr e) - 1) := by
  obtain ⟨ε, A, B, hε, hA, hB, cI, cJ, eA, eB⟩ := diagonalize hc hr
  have hP := iso_kron hA hB
  have hΩ' : Divisions.constraint (clock hc hr) (rest hc hr) ε *ᵥ ((A ⊗ₖ B)ᴴ *ᵥ Ω) = 0 := by
    show Splits.constraint (Kernel.energy (clock hc hr) ε) (Kernel.energy (rest hc hr) (-ε))
      *ᵥ ((A ⊗ₖ B)ᴴ *ᵥ Ω) = 0
    rw [← eA, ← eB, ← move_constraint hA hB, move_mulVec hP, hΩ, mulVec_zero]
  have nΩ' : star ((A ⊗ₖ B)ᴴ *ᵥ Ω) ⬝ᵥ ((A ⊗ₖ B)ᴴ *ᵥ Ω) = 1 := by
    rw [move_dot hP]
    exact nΩ
  have fwd : ∀ W, Admissible Hc Hr W →
      Divisions.Admissible (clock hc hr) (rest hc hr) ε (move (A ⊗ₖ B) W) := by
    intro W h
    have z := admissible_move hA hB cI cJ Hc Hr W h
    rw [eA, eB] at z
    exact z
  have back : ∀ W', Divisions.Admissible (clock hc hr) (rest hc hr) ε W' →
      Admissible Hc Hr (move (A ⊗ₖ B)ᴴ W') := by
    intro W' h
    have h' : Admissible (move A Hc) (move B Hr) W' := by
      rw [eA, eB]
      exact h
    have z := admissible_move (iso_conj hA) (iso_conj hB) cI.symm cJ.symm _ _ W' h'
    rw [move_back hA, move_back hB, ← conjTranspose_kronecker] at z
    exact z
  have there : ∀ W' : Matrix (Divisions.Levels (clock hc hr) × Divisions.Levels (rest hc hr))
      (Divisions.Levels (clock hc hr) × Divisions.Levels (rest hc hr)) ℂ,
      move (A ⊗ₖ B) (move (A ⊗ₖ B)ᴴ W') = W' := by
    intro W'
    have z := move_back (iso_conj hP) W'
    rw [conjTranspose_conjTranspose] at z
    exact z
  have eqv : ∀ W₁ W₂, Equivalent Hc Hr Ω W₁ W₂ ↔
      Divisions.Equivalent (clock hc hr) (rest hc hr) ε ((A ⊗ₖ B)ᴴ *ᵥ Ω) (move (A ⊗ₖ B) W₁)
        (move (A ⊗ₖ B) W₂) := by
    intro W₁ W₂
    constructor
    · intro h
      have z := equivalent_move hA hB Hc Hr Ω W₁ W₂ h
      rw [eA, eB] at z
      exact z
    · intro h
      have h' : Equivalent (move A Hc) (move B Hr) ((A ⊗ₖ B)ᴴ *ᵥ Ω) (move (A ⊗ₖ B) W₁)
          (move (A ⊗ₖ B) W₂) := by
        rw [eA, eB]
        exact h
      have z := equivalent_move (iso_conj hA) (iso_conj hB) _ _ _ _ _ h'
      rw [move_back hA, move_back hB, ← conjTranspose_kronecker, move_back hP, move_back hP,
        conjTranspose_conjTranspose, mulVec_mulVec, hP.2, one_mulVec] at z
      exact z
  have lab : ∀ W, ∃ s, Admissible Hc Hr W →
      s ∈ (Family.Labels fun e => min (clock hc hr e) (rest hc hr e)) ∧
      Divisions.HasLabel (clock hc hr) (rest hc hr) ε ((A ⊗ₖ B)ᴴ *ᵥ Ω) (move (A ⊗ₖ B) W) s := by
    intro W
    by_cases h : Admissible Hc Hr W
    · obtain ⟨s, hs, l⟩ := Divisions.has_label _ _ ε hε _ hΩ' nΩ' _ (fwd W h)
      exact ⟨s, fun _ => ⟨hs, l⟩⟩
    · exact ⟨fun _ _ => 0, fun k => absurd k h⟩
  choose label hlabel using lab
  refine ⟨label, fun W h => (hlabel W h).1, fun W₁ W₂ h₁ h₂ => ?_, fun s hs => ?_,
    Orbits.count _ _⟩
  · rw [eqv]
    exact (Divisions.classification _ _ ε hε _ hΩ' nΩ').2.1 _ _ _ _ (hlabel W₁ h₁).1
      (hlabel W₂ h₂).1 (hlabel W₁ h₁).2 (hlabel W₂ h₂).2
  · obtain ⟨W', a, l⟩ := Divisions.label_reached _ _ ε hε _ hΩ' nΩ' s hs
    have a' := back W' a
    have l' := (hlabel _ a').2
    rw [there] at l'
    exact ⟨move (A ⊗ₖ B)ᴴ W', a', Divisions.label_eq _ _ ε hε _ nΩ' W' W' _ _ (hlabel _ a').1 hs
      l' l (Unique.refl _ _ ε _ W')⟩

/-- **The division is unique exactly when the count is zero, for any
    Hermitian energies.** -/
theorem unique_iff (hc : Hc.IsHermitian) (hr : Hr.IsHermitian) (Ω : I × J → ℂ)
    (hΩ : Splits.constraint Hc Hr *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1) :
    (∀ W₁ W₂, Admissible Hc Hr W₁ → Admissible Hc Hr W₂ → Equivalent Hc Hr Ω W₁ W₂)
      ↔ (Fintype.card {e // 0 < clock hc hr e ∧ 0 < rest hc hr e} - 1)
          + ∑ e, (min (clock hc hr e) (rest hc hr e) - 1) = 0 := by
  obtain ⟨label, mem, iff, onto, count⟩ := classification hc hr Ω hΩ nΩ
  rw [← count]
  constructor
  · intro h
    by_contra hne
    obtain ⟨s₁, hs₁, s₂, hs₂, d⟩ := Unique.two_labels _ hne
    obtain ⟨W₁, a₁, l₁⟩ := onto s₁ hs₁
    obtain ⟨W₂, a₂, l₂⟩ := onto s₂ hs₂
    apply d
    rw [← l₁, ← l₂]
    exact (iff W₁ W₂ a₁ a₂).mp (h W₁ W₂ a₁ a₂)
  · intro h W₁ W₂ a₁ a₂
    exact (iff W₁ W₂ a₁ a₂).mpr (Unique.one_label _ h _ (mem W₁ a₁) _ (mem W₂ a₂))

end Energies

section Agree
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m n : ι → ℕ) (ε : ι → ℝ)

/-- For energies that are diagonal the notions here are those of
    `Divisions`. -/
theorem admissible_iff
    (W : Matrix (Divisions.Levels m × Divisions.Levels n)
      (Divisions.Levels m × Divisions.Levels n) ℂ) :
    Divisions.Admissible m n ε W ↔ Admissible (Kernel.energy m ε) (Kernel.energy n (-ε)) W :=
  Iff.rfl

theorem equivalent_iff (Ω : Divisions.Levels m × Divisions.Levels n → ℂ)
    (W₁ W₂ : Matrix (Divisions.Levels m × Divisions.Levels n)
      (Divisions.Levels m × Divisions.Levels n) ℂ) :
    Divisions.Equivalent m n ε Ω W₁ W₂
      ↔ Equivalent (Kernel.energy m ε) (Kernel.energy n (-ε)) Ω W₁ W₂ :=
  Iff.rfl

end Agree

#print axioms iso_conj
#print axioms move_mul
#print axioms move_one
#print axioms move_star
#print axioms move_unitary
#print axioms move_back
#print axioms move_hermitian
#print axioms move_charpoly
#print axioms move_mulVec
#print axioms move_dot
#print axioms iso_kron
#print axioms move_kron
#print axioms move_constraint
#print axioms admissible_move
#print axioms equivalent_move
#print axioms index_symm
#print axioms basis_iso
#print axioms basis_diagonal
#print axioms clock_eq
#print axioms rest_eq
#print axioms diagonalize
#print axioms classification
#print axioms unique_iff
#print axioms admissible_iff
#print axioms equivalent_iff
end General
