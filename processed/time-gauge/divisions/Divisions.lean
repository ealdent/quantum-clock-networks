import Splits
import Kernel

/- The two pictures joined. `Splits` is about operators on pairs of
   levels and `Kernel` about matrices of coefficients. Here the clock has
   `m e` levels of energy `ε e` and the rest has `n e` levels of energy
   `-ε e`, and one physical vector `Ω` of length one is given. A division
   is the first one moved by a unitary `W`, and it is admissible if the
   constraint seen from it is again a clock energy plus an energy of the
   rest, with the same spectra. Two divisions are equivalent if a
   symmetry of the constraint that keeps `Ω`, up to a phase, carries one
   to the other. The theorem `classification` says that every admissible
   division has exactly one label, that two divisions are equivalent
   exactly when their labels agree, that every label belongs to a
   division, and how many numbers a label holds. -/
namespace Divisions
open Matrix
open scoped Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m n : ι → ℕ) (ε : ι → ℝ)

/-- The levels of a part, grouped by energy: `k e` levels for each `e`. -/
abbrev Levels (k : ι → ℕ) : Type _ := Σ e, Fin (k e)

/-- The constraint on pairs of levels: the clock has energy `ε e` on its
    levels at `e`, the rest has energy `-ε e` on its levels at `e`. -/
noncomputable def constraint : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ :=
  Splits.constraint (Kernel.energy m ε) (Kernel.energy n (-ε))

/-- The physical vector with label `s`, on pairs of levels. -/
noncomputable def model (s : ∀ e, Fin (min (m e) (n e)) → ℝ) : Levels m × Levels n → ℂ :=
  vec (blockDiagonal' (Orbits.model m n s))ᵀ

/-- An admissible division: the first one moved by a unitary `W`, such
    that the constraint seen from it is again a clock energy `g` plus an
    energy `h` of the rest, with the spectra of the first division. -/
def Admissible (W : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ) : Prop :=
  W ∈ unitaryGroup (Levels m × Levels n) ℂ ∧
    ∃ (g : Matrix (Levels m) (Levels m) ℂ) (h : Matrix (Levels n) (Levels n) ℂ),
      g.IsHermitian ∧ h.IsHermitian ∧ g.charpoly = (Kernel.energy m ε).charpoly ∧
      h.charpoly = (Kernel.energy n (-ε)).charpoly ∧
      star W * constraint m n ε * W = Splits.constraint g h

/-- The division moved by `W` has the label `s` for the vector `Ω`: the
    division is the first one moved by a symmetry `M` of the constraint,
    up to separate changes of basis of clock and rest, and seen from it
    `Ω` is the vector with label `s`. -/
def HasLabel (Ω : Levels m × Levels n → ℂ)
    (W : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ)
    (s : ∀ e, Fin (min (m e) (n e)) → ℝ) : Prop :=
  ∃ M ∈ unitaryGroup (Levels m × Levels n) ℂ, ∃ u ∈ unitaryGroup (Levels m) ℂ,
    ∃ v ∈ unitaryGroup (Levels n) ℂ,
      constraint m n ε * M = M * constraint m n ε ∧ W = M * (u ⊗ₖ v) ∧ M *ᵥ model m n s = Ω

/-- Two divisions are equivalent for the vector `Ω`: a unitary `U` that
    commutes with the constraint and keeps `Ω` up to a phase carries the
    one to the other. It carries the clock of the first to the clock of
    the second and the rest to the rest, which is to say that `U * W₁`
    and `W₂` differ by separate changes of basis. -/
def Equivalent (Ω : Levels m × Levels n → ℂ)
    (W₁ W₂ : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ) : Prop :=
  ∃ U ∈ unitaryGroup (Levels m × Levels n) ℂ, ∃ u ∈ unitaryGroup (Levels m) ℂ,
    ∃ v ∈ unitaryGroup (Levels n) ℂ, ∃ c : ℂ,
      constraint m n ε * U = U * constraint m n ε ∧ U * W₁ = W₂ * (u ⊗ₖ v) ∧
      star c * c = 1 ∧ U *ᵥ Ω = c • Ω

/-- The inverse of a unitary that commutes with a matrix commutes with
    it. -/
theorem star_commutes {K : Type*} [Fintype K] [DecidableEq K] (C U : Matrix K K ℂ)
    (hU : U ∈ unitaryGroup K ℂ) (c : C * U = U * C) : C * star U = star U * C := by
  calc C * star U = star U * U * C * star U := by
        rw [mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]
    _ = star U * (C * U) * star U := by
        rw [c]
        simp only [Matrix.mul_assoc]
    _ = star U * C * (U * star U) := by simp only [Matrix.mul_assoc]
    _ = star U * C := by rw [mem_unitaryGroup_iff.mp hU, Matrix.mul_one]

/-- A unitary keeps the length of a vector. -/
theorem unit_mulVec {K : Type*} [Fintype K] [DecidableEq K] (U : Matrix K K ℂ)
    (hU : star U * U = 1) (x : K → ℂ) : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = star x ⬝ᵥ x := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, hU, vecMul_one]

/-- A vector of length one has at least one component. -/
theorem nonempty_of_unit {K : Type*} [Fintype K] (x : K → ℂ) (h : star x ⬝ᵥ x = 1) :
    Nonempty K := by
  by_contra hK
  haveI := not_nonempty_iff.mp hK
  simp [dotProduct] at h

omit [Fintype ι] in
/-- The energy of a part is Hermitian. -/
theorem energy_hermitian (k : ι → ℕ) : (Kernel.energy k ε).IsHermitian := by
  unfold Kernel.energy
  refine isHermitian_diagonal_of_self_adjoint _ ?_
  funext p
  exact Complex.conj_ofReal _

/-- The squared length of a vector is the weight of its matrix of
    coefficients. -/
theorem norm_coefficients {I J : Type*} [Fintype I] [Fintype J] (Ψ : Matrix I J ℂ) :
    star (vec Ψᵀ) ⬝ᵥ vec Ψᵀ = (Schmidt.weight Ψ : ℂ) := by
  rw [star_vec_dotProduct_vec, ← Schmidt.trace_gram, ← trace_transpose (Ψ * Ψᴴ), transpose_mul]
  rfl

/-- The constraint on pairs of levels is the constraint of `Kernel` on
    the matrix of coefficients. -/
theorem constraint_vec (Ψ : Matrix (Levels m) (Levels n) ℂ) :
    constraint m n ε *ᵥ vec Ψᵀ = vec (Kernel.constraint m n ε Ψ)ᵀ := by
  unfold constraint
  rw [Splits.constraint_coefficients]
  unfold Kernel.constraint Kernel.energy
  rw [diagonal_transpose]

/-- A physical vector of length one is a family of blocks of total
    weight one. -/
theorem blocks_of_physical (hε : Function.Injective ε) (x : Levels m × Levels n → ℂ)
    (hx : constraint m n ε *ᵥ x = 0) (nx : star x ⬝ᵥ x = 1) :
    ∃ A : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ,
      Orbits.Normalized m n A ∧ x = vec (blockDiagonal' A)ᵀ := by
  obtain ⟨Ψ, rfl⟩ : ∃ Ψ : Matrix (Levels m) (Levels n) ℂ, x = vec Ψᵀ :=
    ⟨of fun i j => x (i, j), by
      ext ⟨i, j⟩
      rfl⟩
  rw [constraint_vec] at hx
  have k : Kernel.constraint m n ε Ψ = 0 :=
    transpose_injective (vec_eq_zero_iff.mp hx)
  obtain ⟨A, rfl⟩ := (Kernel.physical_iff m n ε hε Ψ).mp k
  refine ⟨A, ?_, rfl⟩
  rw [norm_coefficients] at nx
  have w : Schmidt.weight (blockDiagonal' A) = 1 := by exact_mod_cast nx
  unfold Orbits.Normalized
  rw [← Kernel.length]
  exact w

/-- The vector with a given label is physical. -/
theorem model_physical (hε : Function.Injective ε) (s : ∀ e, Fin (min (m e) (n e)) → ℝ) :
    constraint m n ε *ᵥ model m n s = 0 := by
  unfold model
  rw [constraint_vec, (Kernel.physical_iff m n ε hε _).mpr ⟨_, rfl⟩, transpose_zero, vec_zero]

/-- The vector with a given label has length one. -/
theorem model_unit (s : ∀ e, Fin (min (m e) (n e)) → ℝ)
    (hs : s ∈ Family.Labels fun e => min (m e) (n e)) :
    star (model m n s) ⬝ᵥ model m n s = 1 := by
  unfold model
  rw [norm_coefficients]
  have w : Schmidt.weight (blockDiagonal' (Orbits.model m n s)) = 1 := by
    have z := Orbits.model_normalized m n s hs
    unfold Orbits.Normalized at z
    rw [← Kernel.length] at z
    exact z
  rw [w, Complex.ofReal_one]

/-- Separate changes of basis that commute with the two energies and
    carry one physical vector to another act block by block. -/
theorem same_of_local (hε : Function.Injective ε)
    (A B : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ)
    (p : Matrix (Levels m) (Levels m) ℂ) (hp : p ∈ unitaryGroup (Levels m) ℂ)
    (q : Matrix (Levels n) (Levels n) ℂ) (hq : q ∈ unitaryGroup (Levels n) ℂ)
    (cp : Kernel.energy m ε * p = p * Kernel.energy m ε)
    (cq : Kernel.energy n (-ε) * q = q * Kernel.energy n (-ε))
    (e : (p ⊗ₖ q) *ᵥ vec (blockDiagonal' A)ᵀ = vec (blockDiagonal' B)ᵀ) :
    Orbits.Same m n A B := by
  rw [Splits.coefficients] at e
  have e' : p * blockDiagonal' A * qᵀ = blockDiagonal' B := transpose_injective (vec_inj.mp e)
  exact (Kernel.local_iff m n ε hε A B).mp ⟨p, hp, q, hq, cp, cq, e'.symm⟩

/-- Two physical vectors that agree block by block, up to unitaries, are
    exchanged by separate changes of basis that commute with the two
    energies. -/
theorem local_of_same (hε : Function.Injective ε)
    (A B : ∀ e, Matrix (Fin (m e)) (Fin (n e)) ℂ) (h : Orbits.Same m n A B) :
    ∃ p ∈ unitaryGroup (Levels m) ℂ, ∃ q ∈ unitaryGroup (Levels n) ℂ,
      Kernel.energy m ε * p = p * Kernel.energy m ε ∧
      Kernel.energy n (-ε) * q = q * Kernel.energy n (-ε) ∧
      (p ⊗ₖ q) *ᵥ vec (blockDiagonal' A)ᵀ = vec (blockDiagonal' B)ᵀ := by
  obtain ⟨p, hp, q, hq, cp, cq, e⟩ := (Kernel.local_iff m n ε hε A B).mpr h
  exact ⟨p, hp, q, hq, cp, cq, by rw [Splits.coefficients, e]⟩

/-- A division with a label is admissible. -/
theorem admissible_of_label (Ω : Levels m × Levels n → ℂ)
    (W : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ)
    (s : ∀ e, Fin (min (m e) (n e)) → ℝ) (l : HasLabel m n ε Ω W s) : Admissible m n ε W := by
  obtain ⟨M, hM, u, hu, v, hv, c, e, -⟩ := l
  have huv : u ⊗ₖ v ∈ unitaryGroup (Levels m × Levels n) ℂ := kronecker_mem_unitary hu hv
  have uu : star u * u = 1 := mem_unitaryGroup_iff'.mp hu
  have vv : star v * v = 1 := mem_unitaryGroup_iff'.mp hv
  refine ⟨e ▸ mul_mem hM huv, star u * Kernel.energy m ε * u, star v * Kernel.energy n (-ε) * v,
    isHermitian_conjTranspose_mul_mul u (energy_hermitian ε m),
    isHermitian_conjTranspose_mul_mul v (energy_hermitian (-ε) n), ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, mem_unitaryGroup_iff.mp hu,
      Matrix.mul_one]
  · rw [Matrix.mul_assoc, charpoly_mul_comm, Matrix.mul_assoc, mem_unitaryGroup_iff.mp hv,
      Matrix.mul_one]
  · have fixed := Splits.admissible_of_commutes _ _ M hM c
    calc star W * constraint m n ε * W
        = star (u ⊗ₖ v) * (star M * constraint m n ε * M) * (u ⊗ₖ v) := by
          rw [e, Matrix.star_mul]
          simp only [Matrix.mul_assoc]
      _ = star (u ⊗ₖ v) * constraint m n ε * (u ⊗ₖ v) := by
          unfold constraint
          rw [fixed]
      _ = _ := by
          unfold constraint Splits.constraint
          rw [star_eq_conjTranspose (u ⊗ₖ v), conjTranspose_kronecker, ← star_eq_conjTranspose,
            ← star_eq_conjTranspose, Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul,
            ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
            Matrix.mul_one, uu, vv]

/-- **Every admissible division has a label.** -/
theorem has_label (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1)
    (W : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ) (hW : Admissible m n ε W) :
    ∃ s ∈ Family.Labels (fun e => min (m e) (n e)), HasLabel m n ε Ω W s := by
  haveI := nonempty_of_unit Ω nΩ
  haveI : Nonempty (Levels m) := ⟨(Classical.arbitrary (Levels m × Levels n)).1⟩
  haveI : Nonempty (Levels n) := ⟨(Classical.arbitrary (Levels m × Levels n)).2⟩
  obtain ⟨uW, g, h, hg, hh, sc, sr, e⟩ := hW
  obtain ⟨u, hu, v, hv, M, hM, eW, cM⟩ :=
    Splits.admissible (Kernel.energy m ε) g (Kernel.energy n (-ε)) h (energy_hermitian ε m) hg
      (energy_hermitian (-ε) n) hh sc sr W uW e
  have cM' : constraint m n ε * M = M * constraint m n ε := cM
  have cS := star_commutes _ M hM cM'
  have hΩ' : constraint m n ε *ᵥ (star M *ᵥ Ω) = 0 := by
    rw [mulVec_mulVec, cS, ← mulVec_mulVec, hΩ, mulVec_zero]
  have nΩ' : star (star M *ᵥ Ω) ⬝ᵥ (star M *ᵥ Ω) = 1 := by
    rw [unit_mulVec _ (by rw [star_star]; exact mem_unitaryGroup_iff.mp hM), nΩ]
  obtain ⟨A, nA, eA⟩ := blocks_of_physical m n ε hε _ hΩ' nΩ'
  obtain ⟨s, hs, same⟩ := Orbits.label_exists m n A nA
  obtain ⟨p, hp, q, hq, cp, cq, eB⟩ := local_of_same m n ε hε A _ same
  have hpq : p ⊗ₖ q ∈ unitaryGroup (Levels m × Levels n) ℂ := kronecker_mem_unitary hp hq
  have cpq : constraint m n ε * (p ⊗ₖ q) = (p ⊗ₖ q) * constraint m n ε :=
    (Splits.product_iff (Kernel.energy m ε) p (Kernel.energy n (-ε)) q hp hq).mpr ⟨cp, cq⟩
  have cpq' := star_commutes _ _ hpq cpq
  refine ⟨s, hs, M * star (p ⊗ₖ q), mul_mem hM (unitary.star_mem hpq), p * u, mul_mem hp hu,
    q * v, mul_mem hq hv, ?_, ?_, ?_⟩
  · calc constraint m n ε * (M * star (p ⊗ₖ q))
        = constraint m n ε * M * star (p ⊗ₖ q) := by rw [Matrix.mul_assoc]
      _ = M * (constraint m n ε * star (p ⊗ₖ q)) := by rw [cM', Matrix.mul_assoc]
      _ = _ := by rw [cpq', Matrix.mul_assoc]
  · rw [mul_kronecker_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (p ⊗ₖ q)),
      mem_unitaryGroup_iff'.mp hpq, Matrix.one_mul]
    exact eW
  · show (M * star (p ⊗ₖ q)) *ᵥ vec (blockDiagonal' (Orbits.model m n s))ᵀ = Ω
    rw [← eB, ← eA, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc M,
      mem_unitaryGroup_iff'.mp hpq, Matrix.mul_one, mem_unitaryGroup_iff.mp hM, one_mulVec]

/-- **Equivalent divisions have the same label.** -/
theorem label_eq (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (nΩ : star Ω ⬝ᵥ Ω = 1)
    (W₁ W₂ : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ)
    (s₁ s₂ : ∀ e, Fin (min (m e) (n e)) → ℝ)
    (hs₁ : s₁ ∈ Family.Labels fun e => min (m e) (n e))
    (hs₂ : s₂ ∈ Family.Labels fun e => min (m e) (n e))
    (l₁ : HasLabel m n ε Ω W₁ s₁) (l₂ : HasLabel m n ε Ω W₂ s₂)
    (eq : Equivalent m n ε Ω W₁ W₂) : s₁ = s₂ := by
  haveI := nonempty_of_unit Ω nΩ
  haveI : Nonempty (Levels m) := ⟨(Classical.arbitrary (Levels m × Levels n)).1⟩
  haveI : Nonempty (Levels n) := ⟨(Classical.arbitrary (Levels m × Levels n)).2⟩
  obtain ⟨M₁, hM₁, u₁, hu₁, v₁, hv₁, c₁, e₁, o₁⟩ := l₁
  obtain ⟨M₂, hM₂, u₂, hu₂, v₂, hv₂, c₂, e₂, o₂⟩ := l₂
  obtain ⟨U, hU, u, hu, v, hv, c, cU, eU, hc, oU⟩ := eq
  have h₁ : u₁ ⊗ₖ v₁ ∈ unitaryGroup (Levels m × Levels n) ℂ := kronecker_mem_unitary hu₁ hv₁
  obtain ⟨p, hp, q, hq, key⟩ : ∃ p ∈ unitaryGroup (Levels m) ℂ, ∃ q ∈ unitaryGroup (Levels n) ℂ,
      star M₂ * U * M₁ = p ⊗ₖ q := by
    refine ⟨u₂ * u * star u₁, mul_mem (mul_mem hu₂ hu) (unitary.star_mem hu₁),
      v₂ * v * star v₁, mul_mem (mul_mem hv₂ hv) (unitary.star_mem hv₁), ?_⟩
    have a : star M₂ * U * M₁ * (u₁ ⊗ₖ v₁) = (u₂ ⊗ₖ v₂) * (u ⊗ₖ v) := by
      calc star M₂ * U * M₁ * (u₁ ⊗ₖ v₁) = star M₂ * (U * (M₁ * (u₁ ⊗ₖ v₁))) := by
            simp only [Matrix.mul_assoc]
        _ = star M₂ * (M₂ * (u₂ ⊗ₖ v₂) * (u ⊗ₖ v)) := by rw [← e₁, eU, e₂]
        _ = star M₂ * M₂ * (u₂ ⊗ₖ v₂) * (u ⊗ₖ v) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [mem_unitaryGroup_iff'.mp hM₂, Matrix.one_mul]
    calc star M₂ * U * M₁ = star M₂ * U * M₁ * ((u₁ ⊗ₖ v₁) * star (u₁ ⊗ₖ v₁)) := by
          rw [mem_unitaryGroup_iff.mp h₁, Matrix.mul_one]
      _ = star M₂ * U * M₁ * (u₁ ⊗ₖ v₁) * star (u₁ ⊗ₖ v₁) := by rw [← Matrix.mul_assoc]
      _ = (u₂ ⊗ₖ v₂) * (u ⊗ₖ v) * (star u₁ ⊗ₖ star v₁) := by
          rw [a, star_eq_conjTranspose (u₁ ⊗ₖ v₁), conjTranspose_kronecker,
            ← star_eq_conjTranspose, ← star_eq_conjTranspose]
      _ = _ := by rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  have cpq : constraint m n ε * (p ⊗ₖ q) = (p ⊗ₖ q) * constraint m n ε := by
    rw [← key]
    have c₂' := star_commutes _ M₂ hM₂ c₂
    calc constraint m n ε * (star M₂ * U * M₁)
        = constraint m n ε * star M₂ * U * M₁ := by simp only [Matrix.mul_assoc]
      _ = star M₂ * (constraint m n ε * U) * M₁ := by
          rw [c₂']
          simp only [Matrix.mul_assoc]
      _ = star M₂ * U * (constraint m n ε * M₁) := by
          rw [cU]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [c₁]
          simp only [Matrix.mul_assoc]
  obtain ⟨cp, cq⟩ :=
    (Splits.product_iff (Kernel.energy m ε) p (Kernel.energy n (-ε)) q hp hq).mp cpq
  have move : (p ⊗ₖ q) *ᵥ model m n s₁ = c • model m n s₂ := by
    rw [← key, ← mulVec_mulVec, ← mulVec_mulVec, o₁, oU, mulVec_smul, ← o₂, mulVec_mulVec,
      mem_unitaryGroup_iff'.mp hM₂, one_mulVec]
  have hc' : c * star c = 1 := by
    rw [mul_comm]
    exact hc
  have hp' : star c • p ∈ unitaryGroup (Levels m) ℂ := by
    rw [mem_unitaryGroup_iff', star_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hc', one_smul]
    exact mem_unitaryGroup_iff'.mp hp
  have cp' : Kernel.energy m ε * (star c • p) = (star c • p) * Kernel.energy m ε := by
    rw [Matrix.mul_smul, Matrix.smul_mul, cp]
  have move' : ((star c • p) ⊗ₖ q) *ᵥ model m n s₁ = model m n s₂ := by
    rw [smul_kronecker, smul_mulVec, move, smul_smul, hc, one_smul]
  exact Orbits.label_unique m n s₁ s₂ hs₁ hs₂
    (same_of_local m n ε hε (Orbits.model m n s₁) (Orbits.model m n s₂) (star c • p) hp' q hq
      cp' cq move')

/-- **Divisions with the same label are equivalent.** -/
theorem equivalent_of_label (Ω : Levels m × Levels n → ℂ)
    (W₁ W₂ : Matrix (Levels m × Levels n) (Levels m × Levels n) ℂ)
    (s : ∀ e, Fin (min (m e) (n e)) → ℝ)
    (l₁ : HasLabel m n ε Ω W₁ s) (l₂ : HasLabel m n ε Ω W₂ s) : Equivalent m n ε Ω W₁ W₂ := by
  obtain ⟨M₁, hM₁, u₁, hu₁, v₁, hv₁, c₁, e₁, o₁⟩ := l₁
  obtain ⟨M₂, hM₂, u₂, hu₂, v₂, hv₂, c₂, e₂, o₂⟩ := l₂
  refine ⟨M₂ * star M₁, mul_mem hM₂ (unitary.star_mem hM₁), star u₂ * u₁,
    mul_mem (unitary.star_mem hu₂) hu₁, star v₂ * v₁, mul_mem (unitary.star_mem hv₂) hv₁, 1,
    ?_, ?_, by simp, ?_⟩
  · have c₁' := star_commutes _ M₁ hM₁ c₁
    calc constraint m n ε * (M₂ * star M₁)
        = constraint m n ε * M₂ * star M₁ := by rw [Matrix.mul_assoc]
      _ = M₂ * (constraint m n ε * star M₁) := by rw [c₂, Matrix.mul_assoc]
      _ = _ := by rw [c₁', Matrix.mul_assoc]
  · calc M₂ * star M₁ * W₁ = M₂ * (star M₁ * M₁) * (u₁ ⊗ₖ v₁) := by
          rw [e₁]
          simp only [Matrix.mul_assoc]
      _ = M₂ * (u₁ ⊗ₖ v₁) := by rw [mem_unitaryGroup_iff'.mp hM₁, Matrix.mul_one]
      _ = M₂ * ((u₂ * star u₂ * u₁) ⊗ₖ (v₂ * star v₂ * v₁)) := by
          rw [mem_unitaryGroup_iff.mp hu₂, mem_unitaryGroup_iff.mp hv₂, Matrix.one_mul,
            Matrix.one_mul]
      _ = M₂ * ((u₂ ⊗ₖ v₂) * ((star u₂ * u₁) ⊗ₖ (star v₂ * v₁))) := by
          rw [Matrix.mul_assoc u₂, Matrix.mul_assoc v₂, mul_kronecker_mul]
      _ = _ := by rw [e₂, Matrix.mul_assoc]
  · calc (M₂ * star M₁) *ᵥ Ω = (M₂ * star M₁) *ᵥ (M₁ *ᵥ model m n s) := by rw [o₁]
      _ = (M₂ * (star M₁ * M₁)) *ᵥ model m n s := by rw [mulVec_mulVec, Matrix.mul_assoc]
      _ = Ω := by rw [mem_unitaryGroup_iff'.mp hM₁, Matrix.mul_one, o₂]
      _ = (1 : ℂ) • Ω := (one_smul _ _).symm

/-- **Every label belongs to a division.** -/
theorem label_reached (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1)
    (s : ∀ e, Fin (min (m e) (n e)) → ℝ) (hs : s ∈ Family.Labels fun e => min (m e) (n e)) :
    ∃ W, Admissible m n ε W ∧ HasLabel m n ε Ω W s := by
  obtain ⟨M, hM, c, o⟩ :=
    Splits.reach_pairs (fun i : Levels m => ε i.1) (fun j : Levels n => (-ε) j.1)
      (model m n s) Ω (model_physical m n ε hε s) hΩ (model_unit m n s hs) nΩ
  have c' : constraint m n ε * M = M * constraint m n ε := c
  have l : HasLabel m n ε Ω M s :=
    ⟨M, hM, 1, one_mem _, 1, one_mem _, c', by rw [one_kronecker_one, Matrix.mul_one], o⟩
  exact ⟨M, admissible_of_label m n ε Ω M s l, l⟩

/-- **Divisions up to equivalence are the labels.** Let `Ω` be a
    physical vector of length one. Every admissible division has exactly
    one label. Two divisions are equivalent exactly when their labels
    agree. Every label belongs to an admissible division. The labels take
    `(B - 1) + ∑ e, (min (m e) (n e) - 1)` real numbers, where `B` is the
    number of energies at which both the clock and the rest have a
    level. -/
theorem classification (hε : Function.Injective ε) (Ω : Levels m × Levels n → ℂ)
    (hΩ : constraint m n ε *ᵥ Ω = 0) (nΩ : star Ω ⬝ᵥ Ω = 1) :
    (∀ W, Admissible m n ε W →
      ∃! s, s ∈ (Family.Labels fun e => min (m e) (n e)) ∧ HasLabel m n ε Ω W s) ∧
    (∀ W₁ W₂ s₁ s₂, s₁ ∈ (Family.Labels fun e => min (m e) (n e)) →
      s₂ ∈ (Family.Labels fun e => min (m e) (n e)) →
      HasLabel m n ε Ω W₁ s₁ → HasLabel m n ε Ω W₂ s₂ →
      (Equivalent m n ε Ω W₁ W₂ ↔ s₁ = s₂)) ∧
    (∀ s ∈ (Family.Labels fun e => min (m e) (n e)),
      ∃ W, Admissible m n ε W ∧ HasLabel m n ε Ω W s) ∧
    Module.finrank ℝ (vectorSpan ℝ (Family.Labels fun e => min (m e) (n e)))
      = (Fintype.card {e // 0 < m e ∧ 0 < n e} - 1) + ∑ e, (min (m e) (n e) - 1) := by
  refine ⟨fun W hW => ?_, fun W₁ W₂ s₁ s₂ hs₁ hs₂ l₁ l₂ => ⟨fun eq => ?_, fun h => ?_⟩,
    fun s hs => label_reached m n ε hε Ω hΩ nΩ s hs, Orbits.count m n⟩
  · obtain ⟨s, hs, l⟩ := has_label m n ε hε Ω hΩ nΩ W hW
    exact ⟨s, ⟨hs, l⟩, fun s' ⟨hs', l'⟩ =>
      label_eq m n ε hε Ω nΩ W W s' s hs' hs l' l (equivalent_of_label m n ε Ω W W s l l)⟩
  · exact label_eq m n ε hε Ω nΩ W₁ W₂ s₁ s₂ hs₁ hs₂ l₁ l₂ eq
  · subst h
    exact equivalent_of_label m n ε Ω W₁ W₂ s₁ l₁ l₂

#print axioms star_commutes
#print axioms unit_mulVec
#print axioms nonempty_of_unit
#print axioms energy_hermitian
#print axioms norm_coefficients
#print axioms constraint_vec
#print axioms blocks_of_physical
#print axioms model_physical
#print axioms model_unit
#print axioms same_of_local
#print axioms local_of_same
#print axioms admissible_of_label
#print axioms has_label
#print axioms label_eq
#print axioms equivalent_of_label
#print axioms label_reached
#print axioms classification
end Divisions
