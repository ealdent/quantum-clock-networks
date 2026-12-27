import ProgMeas.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Naimark Unitary Dilation, Coherent Query Error, and Adaptive Program Reuse

Formalizes Step 1 and Step 2 of `studies/frontiers/PROGRAMMING.md`:
1. Any `m`-outcome POVM `T` on `Fin d × Fin D` dilates to a fixed unitary `W` on
   `Fin d × Fin D × Fin m` whose `0`-ancilla compression is `∑ j, z j • T j`.
2. Any mixed program state `σ` purifies to `ψ_σ` with coherent query error
   `‖W_act (J_σ v) - J_σ (U_P v)‖₂ ≤ √(2 m δ) ‖v‖₂`.
3. Any `s`-query adaptive quantum circuit (`QueryCircuit d s`) reusing one program
   register incurs total vector error `≤ s √(2 m δ)` and event probability error
   `≤ 2 s √(2 m δ)`, while inducing a single fixed POVM on the `D`-dimensional program
   register — yielding the one-use dimension bound `|I| * (a - 2 s √(2 m δ)) ≤ D`.
-/

noncomputable section
open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker

namespace ProgMeas

/-! ### Norm-squared helpers for complex vectors -/

def normSq {α : Type*} [Fintype α] (v : α → ℂ) : ℝ :=
  ∑ a, ‖v a‖ ^ 2

theorem normSq_nonneg {α : Type*} [Fintype α] (v : α → ℂ) : 0 ≤ normSq v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem ofReal_normSq {α : Type*} [Fintype α] (v : α → ℂ) :
    (normSq v : ℂ) = star v ⬝ᵥ v := by
  unfold normSq
  push_cast
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']

theorem normSq_isometry {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {K : Matrix β α ℂ} (hK : Kᴴ * K = 1) (v : α → ℂ) :
    normSq (K.mulVec v) = normSq v := by
  apply Complex.ofReal_injective
  rw [ofReal_normSq, ofReal_normSq, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hK, vecMul_one]

theorem normSq_sub {α : Type*} [Fintype α] (u v : α → ℂ) :
    normSq (u - v) = normSq u + normSq v - 2 * (star u ⬝ᵥ v).re := by
  unfold normSq
  have h : ∀ a, ‖u a - v a‖ ^ 2 = ‖u a‖ ^ 2 + ‖v a‖ ^ 2 - 2 * (star (u a) * v a).re := by
    intro a
    have hc := Complex.normSq_sub (u a) (v a)
    simp only [Complex.normSq_eq_norm_sq, Complex.star_def] at hc ⊢
    have hre : (starRingEnd ℂ (u a) * v a).re = (u a * starRingEnd ℂ (v a)).re := by
      rw [← Complex.conj_re, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    linarith
  simp only [Pi.sub_apply, h, sum_sub_distrib, sum_add_distrib, ← mul_sum, dotProduct,
    Pi.star_apply, Complex.re_sum]

/-- Triangle inequality for `Real.sqrt (normSq ·)`. -/
theorem sqrt_normSq_add_le {α : Type*} [Fintype α] (u v : α → ℂ) :
    Real.sqrt (normSq (u + v)) ≤ Real.sqrt (normSq u) + Real.sqrt (normSq v) := by
  let eu : EuclideanSpace ℂ α := WithLp.toLp 2 u
  let ev : EuclideanSpace ℂ α := WithLp.toLp 2 v
  have hnorm : ∀ w : α → ℂ, ‖(WithLp.toLp 2 w : EuclideanSpace ℂ α)‖ = Real.sqrt (normSq w) := by
    intro w
    rw [EuclideanSpace.norm_eq]
    rfl
  have hadd : (WithLp.toLp 2 (u + v) : EuclideanSpace ℂ α) = eu + ev := rfl
  rw [← hnorm (u + v), ← hnorm u, ← hnorm v, hadd]
  exact norm_add_le eu ev

theorem sqrt_normSq_sub_le {α : Type*} [Fintype α] (u v w : α → ℂ) :
    Real.sqrt (normSq (u - w)) ≤ Real.sqrt (normSq (u - v)) + Real.sqrt (normSq (v - w)) := by
  have heq : u - w = (u - v) + (v - w) := by ext a; simp
  rw [heq]
  exact sqrt_normSq_add_le (u - v) (v - w)

/-- For any two unit vectors `u, v` and any coordinate subset `S`,
`|∑_{a ∈ S} ‖u a‖² - ∑_{a ∈ S} ‖v a‖²| ≤ 2 * √(normSq (u - v))`. -/
theorem subset_prob_diff_le {α : Type*} [Fintype α] (u v : α → ℂ)
    (hu : normSq u = 1) (hv : normSq v = 1) (S : Finset α) :
    |(∑ a ∈ S, ‖u a‖ ^ 2) - (∑ a ∈ S, ‖v a‖ ^ 2)| ≤ 2 * Real.sqrt (normSq (u - v)) := by
  have hdiff : |(∑ a ∈ S, ‖u a‖ ^ 2) - (∑ a ∈ S, ‖v a‖ ^ 2)| ≤
      ∑ a : α, |‖u a‖ ^ 2 - ‖v a‖ ^ 2| := by
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
  have hterm : ∀ a : α, |‖u a‖ ^ 2 - ‖v a‖ ^ 2| ≤ (‖u a‖ + ‖v a‖) * ‖u a - v a‖ := by
    intro a
    have h1 : ‖u a‖ ^ 2 - ‖v a‖ ^ 2 = (‖u a‖ + ‖v a‖) * (‖u a‖ - ‖v a‖) := by ring
    rw [h1, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le (u a) (v a))
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
  -- Cauchy–Schwarz: ∑ (‖u a‖ + ‖v a‖) * ‖u a - v a‖ ≤ √(∑ (‖u a‖ + ‖v a‖)²) * √(normSq (u - v))
  have hcs : (∑ a : α, (‖u a‖ + ‖v a‖) * ‖u a - v a‖) ^ 2 ≤
      (∑ a : α, (‖u a‖ + ‖v a‖) ^ 2) * normSq (u - v) := by
    unfold normSq
    simpa [Pi.sub_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq univ (fun a => ‖u a‖ + ‖v a‖) (fun a => ‖u a - v a‖)
  have hsum_uv : ∑ a : α, (‖u a‖ + ‖v a‖) ^ 2 ≤ 4 := by
    have h1 : ∀ a : α, (‖u a‖ + ‖v a‖) ^ 2 ≤ 2 * (‖u a‖ ^ 2 + ‖v a‖ ^ 2) := fun a => by
      nlinarith [sq_nonneg (‖u a‖ - ‖v a‖)]
    calc
      ∑ a : α, (‖u a‖ + ‖v a‖) ^ 2
        ≤ ∑ a : α, 2 * (‖u a‖ ^ 2 + ‖v a‖ ^ 2) := sum_le_sum fun a _ => h1 a
      _ = 2 * (normSq u + normSq v) := by
          unfold normSq; rw [← mul_sum, sum_add_distrib]
      _ = 4 := by rw [hu, hv]; norm_num
  have hsq : (∑ a : α, (‖u a‖ + ‖v a‖) * ‖u a - v a‖) ^ 2 ≤ (2 * Real.sqrt (normSq (u - v))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (normSq_nonneg _)]
    calc
      (∑ a : α, (‖u a‖ + ‖v a‖) * ‖u a - v a‖) ^ 2
        ≤ (∑ a : α, (‖u a‖ + ‖v a‖) ^ 2) * normSq (u - v) := hcs
      _ ≤ 4 * normSq (u - v) := mul_le_mul_of_nonneg_right hsum_uv (normSq_nonneg _)
      _ = 2 ^ 2 * normSq (u - v) := by norm_num
  have hnn : 0 ≤ 2 * Real.sqrt (normSq (u - v)) := by positivity
  have hle : ∑ a : α, (‖u a‖ + ‖v a‖) * ‖u a - v a‖ ≤ 2 * Real.sqrt (normSq (u - v)) := by
    nlinarith [sq_nonneg ((∑ a : α, (‖u a‖ + ‖v a‖) * ‖u a - v a‖) - 2 * Real.sqrt (normSq (u - v)))]
  exact hdiff.trans ((sum_le_sum fun a _ => hterm a).trans hle)

/-! ### Explicit Naimark Unitary Dilation of any Finite POVM -/

private theorem orthonormal_to_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (u : α → EuclideanSpace ℂ α) (hu : Orthonormal ℂ u) :
    let U : Mat α := Matrix.of fun q p => (u p) q
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  intro U
  have hU_left : Uᴴ * U = 1 := by
    ext p₁ p₂
    simp only [mul_apply, conjTranspose_apply, U, of_apply, one_apply]
    have h := orthonormal_iff_ite.mp hu p₁ p₂
    rw [PiLp.inner_apply] at h
    rw [← h]
    refine sum_congr rfl fun x _ => ?_
    rw [RCLike.inner_apply, Complex.star_def, mul_comm]
  exact ⟨hU_left, mul_eq_one_comm.mp hU_left⟩

/-- Extend an isometry `V : Matrix (n × Fin m) n ℂ` (`Vᴴ * V = 1`, `m > 0`) to a unitary
matrix `U : Mat (n × Fin m)` whose `(·, 0)` columns equal `V`. -/
theorem extend_isometry_to_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {m : ℕ} [NeZero m]
    (V : Matrix (n × Fin m) n ℂ) (hV : Vᴴ * V = 1) :
    ∃ U : Mat (n × Fin m),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ (q : n × Fin m) (a : n), U q (a, 0) = V q a := by
  classical
  let E := EuclideanSpace ℂ (n × Fin m)
  let cols : n → E := fun a => WithLp.toLp 2 (fun q => V q a)
  have hcols_orth : Orthonormal ℂ cols := by
    rw [orthonormal_iff_ite]
    intro a b
    have hab := congrFun (congrFun hV b) a
    simp only [mul_apply, conjTranspose_apply, one_apply] at hab
    rw [PiLp.inner_apply]
    have hinner : ∑ q : n × Fin m, inner ℂ (cols a q) (cols b q) = (Vᴴ * V) a b := by
      simp only [cols, PiLp.toLp_apply, mul_apply, conjTranspose_apply, RCLike.inner_apply,
        Complex.star_def, mul_comm]
    rw [hinner, hV, one_apply]
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range cols)
  have hfinS : Module.finrank ℂ S = Fintype.card n := by
    have hli : LinearIndependent ℂ cols := hcols_orth.linearIndependent
    rw [finrank_span_eq_card hli]
  have hfinE : Module.finrank ℂ E = Fintype.card (n × Fin m) :=
    finrank_euclideanSpace
  have hfin_sum : Module.finrank ℂ S + Module.finrank ℂ Sᗮ = Module.finrank ℂ E :=
    Submodule.finrank_add_finrank_orthogonal S
  let Rest := { j : Fin m // j ≠ 0 }
  have hcard_rest : Fintype.card (n × Rest) = Module.finrank ℂ Sᗮ := by
    have hRest : Fintype.card Rest + 1 = m := by
      have h1 : Fintype.card Rest = Fintype.card (Fin m) - 1 := by
        have hcomp := Fintype.card_subtype_compl (fun j : Fin m => j = 0)
        have hsing : Fintype.card { j : Fin m // j = 0 } = 1 := Fintype.card_unique
        change Fintype.card { j : Fin m // ¬ j = 0 } = Fintype.card (Fin m) - 1
        rw [hcomp, hsing]
      have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      simp only [Fintype.card_fin] at h1
      omega
    have hprod : Fintype.card (n × Fin m) = Fintype.card n * m := by
      simp [Fintype.card_prod]
    have hprodR : Fintype.card (n × Rest) = Fintype.card n * Fintype.card Rest := by
      simp [Fintype.card_prod]
    have hm' : Fintype.card n * m = Fintype.card n + Fintype.card n * Fintype.card Rest := by
      calc Fintype.card n * m = Fintype.card n * (Fintype.card Rest + 1) := by rw [hRest]
        _ = Fintype.card n + Fintype.card n * Fintype.card Rest := by ring
    rw [hprodR]
    have hsum := hfin_sum
    rw [hfinS, hfinE, hprod, hm'] at hsum
    omega
  let eRest : Fin (Module.finrank ℂ Sᗮ) ≃ n × Rest :=
    (Fintype.equivFinOfCardEq hcard_rest).symm
  let bPerp : OrthonormalBasis (n × Rest) ℂ Sᗮ :=
    (stdOrthonormalBasis ℂ Sᗮ).reindex eRest
  let u : n × Fin m → E := fun p =>
    if h : p.2 = 0 then cols p.1 else (bPerp (p.1, ⟨p.2, h⟩) : E)
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro p₁ p₂
    by_cases h1 : p₁.2 = 0 <;> by_cases h2 : p₂.2 = 0
    · simp only [u, dif_pos h1, dif_pos h2]
      rw [orthonormal_iff_ite.mp hcols_orth p₁.1 p₂.1]
      have heq : (p₁ = p₂) ↔ (p₁.1 = p₂.1) := by
        constructor
        · intro h; exact congrArg Prod.fst h
        · intro h; exact Prod.ext h (h1.trans h2.symm)
      simp [heq]
    · simp only [u, dif_pos h1, dif_neg h2]
      have hmem1 : cols p₁.1 ∈ S := Submodule.subset_span ⟨p₁.1, rfl⟩
      have hmem2 : (bPerp (p₂.1, ⟨p₂.2, h2⟩) : E) ∈ Sᗮ := (bPerp _).property
      have hne : p₁ ≠ p₂ := fun h => h2 (h ▸ h1)
      rw [if_neg hne]
      exact (Submodule.inner_right_of_mem_orthogonal hmem1 hmem2)
    · simp only [u, dif_neg h1, dif_pos h2]
      have hmem1 : (bPerp (p₁.1, ⟨p₁.2, h1⟩) : E) ∈ Sᗮ := (bPerp _).property
      have hmem2 : cols p₂.1 ∈ S := Submodule.subset_span ⟨p₂.1, rfl⟩
      have hne : p₁ ≠ p₂ := fun h => h1 (h.symm ▸ h2)
      rw [if_neg hne]
      exact (Submodule.inner_left_of_mem_orthogonal hmem2 hmem1)
    · simp only [u, dif_neg h1, dif_neg h2]
      have hinner : inner ℂ (bPerp (p₁.1, ⟨p₁.2, h1⟩) : E) (bPerp (p₂.1, ⟨p₂.2, h2⟩) : E) =
          inner ℂ (bPerp (p₁.1, ⟨p₁.2, h1⟩)) (bPerp (p₂.1, ⟨p₂.2, h2⟩)) := rfl
      rw [hinner, orthonormal_iff_ite.mp bPerp.orthonormal]
      have heq : ((p₁.1, (⟨p₁.2, h1⟩ : Rest)) = (p₂.1, (⟨p₂.2, h2⟩ : Rest))) ↔ (p₁ = p₂) := by
        constructor
        · intro h
          rcases Prod.mk.inj h with ⟨ha, hb⟩
          exact Prod.ext ha (congrArg Subtype.val hb)
        · intro h; subst h; rfl
      simp [heq]
  have hU := orthonormal_to_unitary u hu_orth
  refine ⟨Matrix.of fun q p => (u p) q, hU.1, hU.2, fun q a => ?_⟩
  change u (a, 0) q = V q a
  dsimp only [u]
  rw [dif_pos rfl]
  rfl

/-- Naimark dilation of any `m`-outcome POVM `T` with unit-modulus phases `z`:
yields a fixed unitary `W` on `n × Fin m` whose `0`-ancilla compression is `∑ j, z j • T j`. -/
theorem povm_unitary_dilation {n : Type*} [Fintype n] [DecidableEq n]
    {m : ℕ} [NeZero m]
    (T : Fin m → Mat n) (hT : IsPOVM T) (z : Fin m → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    ∃ W : Mat (n × Fin m),
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      ∀ a b : n, W (a, 0) (b, 0) = ∑ j : Fin m, z j * T j a b := by
  classical
  -- Square roots S j := CFC.sqrt (T j)
  let S : Fin m → Mat n := fun j => CFC.sqrt (T j)
  have hS_herm : ∀ j, (S j).IsHermitian := fun j => by
    have hnn : 0 ≤ T j := (hT.1 j).nonneg
    have hsa : IsSelfAdjoint (CFC.sqrt (T j)) := CFC.sqrt_nonneg (T j) |>.isSelfAdjoint
    exact hsa
  have hS_sq : ∀ j, (S j)ᴴ * S j = T j := fun j => by
    rw [(hS_herm j).eq]
    exact CFC.sqrt_mul_sqrt_self (T j) (hT.1 j).nonneg
  let V : Matrix (n × Fin m) n ℂ := Matrix.of fun q b => S q.2 q.1 b
  have hV : Vᴴ * V = 1 := by
    ext a b
    simp only [mul_apply, conjTranspose_apply, V, of_apply]
    rw [Fintype.sum_prod_type, sum_comm]
    calc
      ∑ j : Fin m, ∑ c : n, star (S j c a) * S j c b
        = ∑ j : Fin m, ((S j)ᴴ * S j) a b := by
          refine sum_congr rfl fun j _ => ?_
          simp [mul_apply, conjTranspose_apply]
      _ = ∑ j : Fin m, T j a b := sum_congr rfl fun j _ => by rw [hS_sq j]
      _ = (∑ j : Fin m, T j) a b := (Matrix.sum_apply a b _ _).symm
      _ = (1 : Mat n) a b := by rw [hT.2]
  obtain ⟨U, hUl, hUr, hU0⟩ := extend_isometry_to_unitary V hV
  let D : Mat (n × Fin m) := Matrix.diagonal fun q => z q.2
  have hDhD : Dᴴ * D = 1 := by
    ext p q
    simp only [D, diagonal_conjTranspose, diagonal_mul_diagonal, one_apply]
    by_cases h : p = q
    · subst h
      simp only [diagonal_apply_eq, ↓reduceIte, Pi.star_apply, Complex.star_def]
      have hn : starRingEnd ℂ (z p.2) * z p.2 = ((‖z p.2‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; push_cast; rfl
      rw [hn, hz p.2]; norm_num
    · simp [h]
  have hDDh : D * Dᴴ = 1 := mul_eq_one_comm.mp hDhD
  let W : Mat (n × Fin m) := Uᴴ * D * U
  have hWh : Wᴴ = Uᴴ * Dᴴ * U := by
    simp [W, conjTranspose_mul, mul_assoc]
  have hWl : Wᴴ * W = 1 := by
    calc Wᴴ * W = (Uᴴ * Dᴴ * U) * (Uᴴ * D * U) := by rw [hWh]
      _ = Uᴴ * Dᴴ * (U * Uᴴ) * D * U := by simp only [mul_assoc]
      _ = Uᴴ * (Dᴴ * D) * U := by rw [hUr, mul_one]; simp only [mul_assoc]
      _ = Uᴴ * U := by rw [hDhD, mul_one]
      _ = 1 := hUl
  have hWr : W * Wᴴ = 1 := mul_eq_one_comm.mp hWl
  refine ⟨W, hWl, hWr, fun a b => ?_⟩
  -- Compute W (a, 0) (b, 0) = (Uᴴ * D * U) (a, 0) (b, 0) = ∑ q, star (V q a) * z q.2 * V q b
  have hWab : W (a, 0) (b, 0) = ∑ q : n × Fin m, star (V q a) * (z q.2 * V q b) := by
    simp only [W, mul_apply, conjTranspose_apply, D]
    have hD : ∀ q : n × Fin m, ∑ p : n × Fin m, (Matrix.diagonal fun r : n × Fin m => z r.2) q p * U p (b, 0) =
        z q.2 * U q (b, 0) := by
      intro q
      rw [sum_eq_single q]
      · simp
      · intro p _ hpq; simp [diagonal_apply_ne _ (Ne.symm hpq)]
      · simp
    calc
      ∑ p : n × Fin m, (∑ q : n × Fin m, star (U q (a, 0)) * (Matrix.diagonal fun r : n × Fin m => z r.2) q p) * U p (b, 0)
        = ∑ q : n × Fin m, star (U q (a, 0)) * (∑ p : n × Fin m, (Matrix.diagonal fun r : n × Fin m => z r.2) q p * U p (b, 0)) := by
          simp_rw [sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun q _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun p _ => by ring
      _ = ∑ q : n × Fin m, star (V q a) * (z q.2 * V q b) := by
          refine sum_congr rfl fun q _ => by rw [hD q, hU0 q a, hU0 q b]
  rw [hWab, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  calc
    ∑ c : n, star (V (c, j) a) * (z j * V (c, j) b)
      = z j * ∑ c : n, star (S j c a) * S j c b := by
        rw [mul_sum]
        exact sum_congr rfl fun c _ => by simp only [V, of_apply]; ring
    _ = z j * ((S j)ᴴ * S j) a b := by simp [mul_apply, conjTranspose_apply]
    _ = z j * T j a b := by rw [hS_sq j]

/-! ### Purification of a mixed state -/

theorem purify_state {D : ℕ} {σ : Mat (Fin D)} (hσ : IsState σ) :
    ∃ ψ : Fin D × Fin D → ℂ,
      normSq ψ = 1 ∧
      ∀ x y : Fin D, ∑ k : Fin D, ψ (x, k) * star (ψ (y, k)) = σ x y := by
  let hH := hσ.1.isHermitian
  let U : Mat (Fin D) := hH.eigenvectorUnitary
  let lam : Fin D → ℝ := hH.eigenvalues
  have hlam : ∀ k, 0 ≤ lam k := hσ.1.eigenvalues_nonneg
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
  have hspec : σ = U * diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have htr : ∑ k, lam k = 1 := by
    have h1 := hH.trace_eq_sum_eigenvalues
    rw [hσ.2] at h1
    have h2 : (1 : ℂ) = ((∑ k, lam k : ℝ) : ℂ) := by push_cast; exact h1
    exact (Complex.ofReal_injective h2).symm
  let ψ : Fin D × Fin D → ℂ := fun p => (Real.sqrt (lam p.2) : ℂ) * U p.1 p.2
  refine ⟨ψ, ?_, ?_⟩
  · unfold normSq
    rw [Fintype.sum_prod_type, sum_comm]
    calc
      ∑ k : Fin D, ∑ x : Fin D, ‖(Real.sqrt (lam k) : ℂ) * U x k‖ ^ 2
        = ∑ k : Fin D, lam k * ∑ x : Fin D, ‖U x k‖ ^ 2 := by
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, Real.sq_sqrt (hlam k)]
      _ = ∑ k : Fin D, lam k := by
          refine sum_congr rfl fun k _ => ?_
          have hcol : ∑ x : Fin D, ‖U x k‖ ^ 2 = 1 := by
            have hkk := congrFun (congrFun hU_mul k) k
            simp only [mul_apply, conjTranspose_apply, one_apply_eq] at hkk
            apply Complex.ofReal_injective
            push_cast
            simp only [← Complex.conj_mul']
            simpa [Complex.star_def] using hkk
          rw [hcol, mul_one]
      _ = 1 := htr
  · intro x y
    have hxy := congrFun (congrFun hspec x) y
    rw [hxy]
    simp only [ψ, mul_apply, diagonal_apply, conjTranspose_apply, star_mul', Complex.star_def,
      Complex.conj_ofReal]
    have hinner : ∀ k : Fin D,
        (∑ j : Fin D, U x j * if j = k then (lam j : ℂ) else 0) = U x k * (lam k : ℂ) := by
      intro k
      rw [sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk]
      · simp
    simp_rw [hinner]
    refine sum_congr rfl fun k _ => ?_
    have hsq : ((Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ)) = (lam k : ℂ) := by
      norm_cast
      exact Real.mul_self_sqrt (hlam k)
    calc
      (Real.sqrt (lam k) : ℂ) * U x k * ((Real.sqrt (lam k) : ℂ) * starRingEnd ℂ (U y k))
        = ((Real.sqrt (lam k) : ℂ) * (Real.sqrt (lam k) : ℂ)) * (U x k * starRingEnd ℂ (U y k)) := by ring
      _ = U x k * (lam k : ℂ) * starRingEnd ℂ (U y k) := by rw [hsq]; ring

/-! ### Coherent Query Error Bound `‖W_act (J_σ v) - J_σ (U_P v)‖₂² ≤ 2 m δ ‖v‖₂²` -/

/-- Phase unitary `U_P = ∑ j, z j • P j` associated to projective measurement `P` and phases `z`. -/
def phaseUnitary {d m : ℕ} (z : Fin m → ℂ) (P : Fin m → Mat (Fin d)) : Mat (Fin d) :=
  ∑ j, z j • P j

theorem phaseUnitary_unitary {d m : ℕ} {r : Fin m → ℕ} {P : Fin m → Mat (Fin d)}
    (hP : IsProjMeas r P) (z : Fin m → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    (phaseUnitary z P)ᴴ * phaseUnitary z P = 1 ∧
    phaseUnitary z P * (phaseUnitary z P)ᴴ = 1 := by
  have h1 : (phaseUnitary z P)ᴴ * phaseUnitary z P = 1 := by
    unfold phaseUnitary
    rw [conjTranspose_sum, sum_mul]
    simp_rw [mul_sum, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, (hP.1 _).eq]
    have hdiag : ∀ i : Fin m,
        (∑ j : Fin m, star (z i) • z j • (P i * P j)) = P i := by
      intro i
      rw [sum_eq_single i]
      · rw [hP.2.1 i, smul_smul]
        have hzz : star (z i) * z i = 1 := by
          rw [Complex.star_def, Complex.conj_mul', hz i]; norm_num
        rw [hzz, one_smul]
      · intro j _ hji; rw [hP.2.2.1 i j hji.symm, smul_zero, smul_zero]
      · simp
    simp_rw [hdiag]
    exact hP.2.2.2.1
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

/-- Action of a unitary `W` on `(Fin d × Fin D × Fin m)` extended by identity on
spectator `R` and purifying register `Fin D`. -/
def applyW {R : Type*} {d D m : ℕ} (W : Mat ((Fin d × Fin D) × Fin m))
    (Φ : R × Fin d × Fin D × Fin m × Fin D → ℂ) :
    R × Fin d × Fin D × Fin m × Fin D → ℂ :=
  fun ⟨r, a, x, j, k⟩ =>
    ∑ b : Fin d, ∑ y : Fin D, ∑ l : Fin m,
      W ((a, x), j) ((b, y), l) * Φ (r, b, y, l, k)

/-- Action of a system unitary `U` on `Fin d` extended by identity on `R`. -/
def applyU {R : Type*} {d : ℕ} (U : Mat (Fin d)) (v : R × Fin d → ℂ) : R × Fin d → ℂ :=
  fun ⟨r, a⟩ => ∑ b : Fin d, U a b * v (r, b)

/-- Adjoin the initialized program purification `ψ` and ancilla `|0⟩`. -/
def adjoinProg {R : Type*} {d D m : ℕ} [NeZero m]
    (ψ : Fin D × Fin D → ℂ) (v : R × Fin d → ℂ) :
    R × Fin d × Fin D × Fin m × Fin D → ℂ :=
  fun ⟨r, a, x, j, k⟩ => if j = 0 then v (r, a) * ψ (x, k) else 0

theorem applyW_normSq {R : Type*} [Fintype R] {d D m : ℕ}
    {W : Mat ((Fin d × Fin D) × Fin m)} (hW : Wᴴ * W = 1)
    (Φ : R × Fin d × Fin D × Fin m × Fin D → ℂ) :
    normSq (applyW W Φ) = normSq Φ := by
  classical
  -- Rewrite as a sum over (r, k) of normSq of W *ᵥ slice
  have hslice' : ∀ (Ψ : R × Fin d × Fin D × Fin m × Fin D → ℂ),
      normSq Ψ = ∑ r : R, ∑ k : Fin D,
        normSq (fun q : (Fin d × Fin D) × Fin m => Ψ (r, q.1.1, q.1.2, q.2, k)) := by
    intro Ψ
    unfold normSq
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    conv_lhs =>
      arg 2; ext a; arg 2; ext x; rw [sum_comm]
    conv_lhs =>
      arg 2; ext a; rw [sum_comm]
    rw [sum_comm]
  rw [hslice' (applyW W Φ), hslice' Φ]
  refine sum_congr rfl fun r _ => sum_congr rfl fun k _ => ?_
  have heq : (fun q : (Fin d × Fin D) × Fin m => applyW W Φ (r, q.1.1, q.1.2, q.2, k)) =
      W.mulVec (fun q : (Fin d × Fin D) × Fin m => Φ (r, q.1.1, q.1.2, q.2, k)) := by
    ext ⟨⟨a, x⟩, j⟩
    simp only [applyW, mulVec, dotProduct, Fintype.sum_prod_type]
  rw [heq]
  exact normSq_isometry hW _

theorem applyU_normSq {R : Type*} [Fintype R] {d : ℕ}
    {U : Mat (Fin d)} (hU : Uᴴ * U = 1) (v : R × Fin d → ℂ) :
    normSq (applyU U v) = normSq v := by
  unfold normSq
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  have heq : (fun a => applyU U v (r, a)) = U.mulVec (fun b => v (r, b)) := rfl
  exact normSq_isometry hU (fun b => v (r, b))

theorem adjoinProg_normSq {R : Type*} [Fintype R] {d D : ℕ} (m : ℕ) [NeZero m]
    {ψ : Fin D × Fin D → ℂ} (hψ : normSq ψ = 1) (v : R × Fin d → ℂ) :
    normSq (adjoinProg (m := m) ψ v) = normSq v := by
  unfold normSq adjoinProg
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
  have hzero : ∀ x : Fin D, ∑ j : Fin m, ∑ k : Fin D, ‖if j = 0 then v (r, a) * ψ (x, k) else 0‖ ^ 2 =
      ‖v (r, a)‖ ^ 2 * ∑ k : Fin D, ‖ψ (x, k)‖ ^ 2 := by
    intro x
    rw [sum_eq_single (0 : Fin m)]
    · simp only [↓reduceIte, norm_mul, mul_pow, ← mul_sum]
    · intro j _ hj; simp only [if_neg hj, norm_zero, sq, mul_zero, sum_const_zero]
    · intro h0; exact absurd (mem_univ (0 : Fin m)) h0
  simp_rw [hzero, ← mul_sum]
  have hψ' : ∑ x : Fin D, ∑ k : Fin D, ‖ψ (x, k)‖ ^ 2 = 1 := by
    simpa [normSq, Fintype.sum_prod_type] using hψ
  rw [hψ', mul_one]

/-- Exact coherent query error: `‖W_act (J_σ v) - J_σ (U_P v)‖₂² ≤ 2 m δ ‖v‖₂²`. -/
theorem coherent_query_error {R : Type*} [Fintype R] {d D m : ℕ} [NeZero m]
    {T : Fin m → Mat (Fin d × Fin D)} {W : Mat ((Fin d × Fin D) × Fin m)}
    {P : Fin m → Mat (Fin d)} {r : Fin m → ℕ} {σ : Mat (Fin D)} {ψ : Fin D × Fin D → ℂ}
    {z : Fin m → ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hT : IsPOVM T) (hP : IsProjMeas r P) (hσ : IsState σ)
    (hW_unit : Wᴴ * W = 1)
    (hW_comp : ∀ a b : Fin d × Fin D, W (a, 0) (b, 0) = ∑ j : Fin m, z j * T j a b)
    (hψ_norm : normSq ψ = 1)
    (hψ_pur : ∀ x y : Fin D, ∑ k : Fin D, ψ (x, k) * star (ψ (y, k)) = σ x y)
    (hz : ∀ j, ‖z j‖ = 1)
    (hacc : ∀ ρ : Mat (Fin d), IsState ρ →
      tvDist (fun j => (T j * (ρ ⊗ₖ σ)).trace.re) (fun j => (P j * ρ).trace.re) ≤ δ)
    (v : R × Fin d → ℂ) :
    normSq (applyW W (adjoinProg ψ v) - adjoinProg ψ (applyU (phaseUnitary z P) v)) ≤
      2 * (m : ℝ) * δ * normSq v := by
  let E : Fin m → Mat (Fin d) := fun j => inducedEffect (T j) σ
  let U : Mat (Fin d) := phaseUnitary z P
  have hU_unit := (phaseUnitary_unitary hP z hz).1
  have hE_sum : ∑ j, E j = 1 := inducedEffect_sum hT.2 hσ.2
  have hE_herm : ∀ j, (E j).IsHermitian := fun j => (inducedEffect_posSemidef (hT.1 j) hσ.1).isHermitian
  have htv_E : ∀ ρ : Mat (Fin d), IsState ρ →
      tvDist (fun j => (E j * ρ).trace.re) (fun j => (P j * ρ).trace.re) ≤ δ := by
    intro ρ hρ
    have heq : (fun j => (E j * ρ).trace.re) = (fun j => (T j * (ρ ⊗ₖ σ)).trace.re) := by
      ext j; exact congrArg Complex.re (trace_mul_kron (T j) ρ σ).symm
    rw [heq]; exact hacc ρ hρ
  -- Rewrite squared distance via normSq_sub
  rw [normSq_sub, applyW_normSq hW_unit, adjoinProg_normSq m hψ_norm, adjoinProg_normSq m hψ_norm,
    applyU_normSq hU_unit]
  -- Compute inner product ⟨applyW W (adjoinProg ψ v), adjoinProg ψ (applyU U v)⟩
  -- Note: star (applyW W (adjoinProg ψ v)) ⬝ᵥ adjoinProg ψ (applyU U v)
  -- Its real part equals Re ⟨adjoinProg ψ (applyU U v), applyW W (adjoinProg ψ v)⟩
  have hre_sym : (star (applyW W (adjoinProg ψ v)) ⬝ᵥ adjoinProg ψ (applyU U v)).re =
      (star (adjoinProg ψ (applyU U v)) ⬝ᵥ applyW W (adjoinProg ψ v)).re := by
    have hconj : star (star (applyW W (adjoinProg ψ v)) ⬝ᵥ adjoinProg ψ (applyU U v)) =
        star (adjoinProg ψ (applyU U v)) ⬝ᵥ applyW W (adjoinProg ψ v) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      refine sum_congr rfl fun x _ => mul_comm _ _
    rw [← Complex.conj_re]
    exact congrArg Complex.re hconj
  rw [hre_sym]
  -- Compute star (adjoinProg ψ (applyU U v)) ⬝ᵥ applyW W (adjoinProg ψ v)
  have hcross : star (adjoinProg ψ (applyU U v)) ⬝ᵥ applyW W (adjoinProg ψ v) =
      ∑ r0 : R, star (U.mulVec (fun a => v (r0, a))) ⬝ᵥ
        ((∑ j : Fin m, z j • E j).mulVec (fun a => v (r0, a))) := by
    simp only [dotProduct, Pi.star_apply, adjoinProg, applyW, applyU, Fintype.sum_prod_type]
    refine sum_congr rfl fun r0 _ => ?_
    -- Collapse the j = 0 and l = 0 sums
    have hcollapse : ∀ (a : Fin d) (x : Fin D),
        ∑ j : Fin m, ∑ k : Fin D,
          star (if j = 0 then (∑ c : Fin d, U a c * v (r0, c)) * ψ (x, k) else 0) *
          ∑ b : Fin d, ∑ y : Fin D, ∑ l : Fin m,
            W ((a, x), j) ((b, y), l) * (if l = 0 then v (r0, b) * ψ (y, k) else 0) =
        star (∑ c : Fin d, U a c * v (r0, c)) *
          ∑ b : Fin d, ∑ y : Fin D,
            (∑ j : Fin m, z j * T j (a, x) (b, y)) * v (r0, b) * σ y x := by
      intro a x
      rw [sum_eq_single (0 : Fin m)]
      · simp only [↓reduceIte]
        have hinner : ∀ (k : Fin D) (b : Fin d) (y : Fin D),
            ∑ l : Fin m, W ((a, x), 0) ((b, y), l) * (if l = 0 then v (r0, b) * ψ (y, k) else 0) =
            (∑ j : Fin m, z j * T j (a, x) (b, y)) * (v (r0, b) * ψ (y, k)) := by
          intro k b y
          rw [sum_eq_single (0 : Fin m)]
          · simp [hW_comp (a, x) (b, y)]
          · intro l _ hl; simp [hl]
          · simp
        simp_rw [hinner, star_mul']
        calc
          ∑ k : Fin D, star (∑ c : Fin d, U a c * v (r0, c)) * star (ψ (x, k)) *
              ∑ b : Fin d, ∑ y : Fin D, (∑ j : Fin m, z j * T j (a, x) (b, y)) * (v (r0, b) * ψ (y, k))
            = star (∑ c : Fin d, U a c * v (r0, c)) *
              ∑ b : Fin d, ∑ y : Fin D,
                (∑ j : Fin m, z j * T j (a, x) (b, y)) * v (r0, b) *
                (∑ k : Fin D, ψ (y, k) * star (ψ (x, k))) := by
              have hk1 : ∀ k : Fin D,
                  star (∑ c : Fin d, U a c * v (r0, c)) * star (ψ (x, k)) *
                  ∑ b : Fin d, ∑ y : Fin D, (∑ j : Fin m, z j * T j (a, x) (b, y)) * (v (r0, b) * ψ (y, k)) =
                  ∑ b : Fin d, ∑ y : Fin D,
                    star (∑ c : Fin d, U a c * v (r0, c)) *
                    ((∑ j : Fin m, z j * T j (a, x) (b, y)) * v (r0, b) * (ψ (y, k) * star (ψ (x, k)))) := by
                intro k
                rw [mul_sum]
                refine sum_congr rfl fun b _ => ?_
                rw [mul_sum]
                refine sum_congr rfl fun y _ => by ring
              simp_rw [hk1]
              rw [sum_comm]
              rw [mul_sum]
              refine sum_congr rfl fun b _ => ?_
              rw [sum_comm, mul_sum]
              refine sum_congr rfl fun y _ => ?_
              rw [mul_sum, mul_sum]
          _ = star (∑ c : Fin d, U a c * v (r0, c)) *
              ∑ b : Fin d, ∑ y : Fin D, (∑ j : Fin m, z j * T j (a, x) (b, y)) * v (r0, b) * σ y x := by
              simp_rw [hψ_pur]
      · intro j _ hj; simp [hj]
      · simp
    simp_rw [hcollapse]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum]
    congr 1
    -- Show ∑ x, ∑ b, ∑ y, (∑ j, z j * T j (a,x) (b,y)) * v (r0, b) * σ y x = ((∑ j, z j • E j) *ᵥ v_r0) a
    simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, E, inducedEffect, of_apply]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    calc
      ∑ x : Fin D, ∑ y : Fin D, (∑ j : Fin m, z j * T j (a, x) (b, y)) * v (r0, b) * σ y x
        = ∑ j : Fin m, z j * (∑ x : Fin D, ∑ y : Fin D, T j (a, x) (b, y) * σ y x) * v (r0, b) := by
          have h1 : ∀ x y : Fin D,
              (∑ j : Fin m, z j * T j (a, x) (b, y)) * v (r0, b) * σ y x =
              ∑ j : Fin m, z j * (T j (a, x) (b, y) * σ y x) * v (r0, b) := by
            intro x y; rw [sum_mul, sum_mul]; exact sum_congr rfl fun j _ => by ring
          simp_rw [h1]
          conv_lhs => arg 2; ext x; rw [sum_comm]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          simp only [mul_sum, sum_mul, mul_assoc]
      _ = ∑ j : Fin m, z j * (∑ x : Fin D, ∑ y : Fin D, T j (a, x) (b, y) * σ y x) * v (r0, b) := rfl
  rw [hcross]
  -- Now bound each slice r0: 2 ‖v_r0‖² - 2 Re ⟨U v_r0, (∑ z j • E j) v_r0⟩ ≤ 2 m δ ‖v_r0‖²
  have hnorm_split : normSq v = ∑ r0 : R, normSq (fun a => v (r0, a)) := by
    unfold normSq; exact Fintype.sum_prod_type _
  rw [hnorm_split, Complex.re_sum, mul_sum, mul_sum]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun r0 _ => ?_
  let vr : Fin d → ℂ := fun a => v (r0, a)
  -- ⟨U vr, (∑ z j • E j) vr⟩ = ‖vr‖² + ∑ j, z j * ⟨U vr, (E j - P j) vr⟩
  have hsplit' : star (U.mulVec vr) ⬝ᵥ ((∑ j : Fin m, z j • E j).mulVec vr) =
      (normSq vr : ℂ) + ∑ j : Fin m, z j * (star (U.mulVec vr) ⬝ᵥ ((E j - P j).mulVec vr)) := by
    have hsum_eq : (∑ j : Fin m, z j • E j) = U + ∑ j : Fin m, z j • (E j - P j) := by
      simp only [U, phaseUnitary, smul_sub, sum_sub_distrib, add_sub_cancel]
    rw [hsum_eq, add_mulVec, dotProduct_add]
    congr 1
    · rw [← ofReal_normSq (U.mulVec vr), normSq_isometry hU_unit vr]
    · rw [sum_mulVec, dotProduct_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hsplit', Complex.add_re, Complex.ofReal_re, Complex.re_sum]
  -- Bound each term: -(Re (z j * ⟨U vr, (E j - P j) vr⟩)) ≤ δ * normSq vr
  have hterm : ∀ j : Fin m,
      -(z j * (star (U.mulVec vr) ⬝ᵥ ((E j - P j).mulVec vr))).re ≤ δ * normSq vr := by
    intro j
    have h1 : -(z j * (star (U.mulVec vr) ⬝ᵥ ((E j - P j).mulVec vr))).re ≤
        ‖z j * (star (U.mulVec vr) ⬝ᵥ ((E j - P j).mulVec vr))‖ := by
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [norm_mul, hz j, one_mul] at h1
    -- Cauchy–Schwarz on EuclideanSpace: ‖⟨a, b⟩‖ ≤ √(normSq a) * √(normSq b)
    let ea : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (U.mulVec vr)
    let eb : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 ((E j - P j).mulVec vr)
    have hinner : star (U.mulVec vr) ⬝ᵥ ((E j - P j).mulVec vr) = inner ℂ ea eb := by
      rw [PiLp.inner_apply]
      simp only [dotProduct, Pi.star_apply, ea, eb, PiLp.toLp_apply, RCLike.inner_apply,
        Complex.star_def, mul_comm]
    have hcs : ‖star (U.mulVec vr) ⬝ᵥ ((E j - P j).mulVec vr)‖ ≤
        Real.sqrt (normSq (U.mulVec vr)) * Real.sqrt (normSq ((E j - P j).mulVec vr)) := by
      rw [hinner]
      simpa [EuclideanSpace.norm_eq, normSq, ea, eb] using norm_inner_le_norm ea eb
    have hop : normSq ((E j - P j).mulVec vr) ≤ δ ^ 2 * normSq vr :=
      effect_op_close hδ hE_herm hP.1 hE_sum hP.2.2.2.1 htv_E j vr
    have hsqrt : Real.sqrt (normSq ((E j - P j).mulVec vr)) ≤ δ * Real.sqrt (normSq vr) := by
      calc Real.sqrt (normSq ((E j - P j).mulVec vr))
          ≤ Real.sqrt (δ ^ 2 * normSq vr) := Real.sqrt_le_sqrt hop
        _ = Real.sqrt (δ ^ 2) * Real.sqrt (normSq vr) := Real.sqrt_mul (sq_nonneg δ) _
        _ = δ * Real.sqrt (normSq vr) := by rw [Real.sqrt_sq hδ]
    calc
      -(z j * (star (U.mulVec vr) ⬝ᵥ ((E j - P j).mulVec vr))).re
        ≤ ‖star (U.mulVec vr) ⬝ᵥ ((E j - P j).mulVec vr)‖ := h1
      _ ≤ Real.sqrt (normSq (U.mulVec vr)) * Real.sqrt (normSq ((E j - P j).mulVec vr)) := hcs
      _ = Real.sqrt (normSq vr) * Real.sqrt (normSq ((E j - P j).mulVec vr)) := by
          rw [normSq_isometry hU_unit vr]
      _ ≤ Real.sqrt (normSq vr) * (δ * Real.sqrt (normSq vr)) :=
          mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
      _ = δ * (Real.sqrt (normSq vr) * Real.sqrt (normSq vr)) := by ring
      _ = δ * normSq vr := by rw [Real.mul_self_sqrt (normSq_nonneg vr)]
  have hsum_term : -∑ j : Fin m, (z j * (star (U.mulVec vr) ⬝ᵥ ((E j - P j).mulVec vr))).re ≤
      (m : ℝ) * (δ * normSq vr) := by
    rw [← sum_neg_distrib]
    calc
      ∑ j : Fin m, -(z j * (star (U.mulVec vr) ⬝ᵥ ((E j - P j).mulVec vr))).re
        ≤ ∑ _j : Fin m, (δ * normSq vr) := sum_le_sum fun j _ => hterm j
      _ = (m : ℝ) * (δ * normSq vr) := by simp
  linarith

/-! ### Adaptive `s`-Query Circuit, Reuse Telescoping, and One-Use Dimension Bound -/

/-- A fixed `s`-query adaptive quantum circuit acting on a workspace + `d`-dimensional query slot,
with arbitrary intermediate isometries (including fresh probe preparation, history-controlled
unitaries, and coherent classical measurements) and final outcome register `Out`. -/
structure QueryCircuit (d s : ℕ) where
  Space : Fin (s + 1) → Type
  [fin : ∀ t, Fintype (Space t)]
  [dec : ∀ t, DecidableEq (Space t)]
  init : Space 0 × Fin d → ℂ
  init_norm : normSq init = 1
  K : ∀ t : Fin s, Matrix (Space t.succ × Fin d) (Space t.castSucc × Fin d) ℂ
  K_iso : ∀ t : Fin s, (K t)ᴴ * K t = 1
  Out : Type
  [finOut : Fintype Out]
  [decOut : DecidableEq Out]
  Rem : Type
  [finRem : Fintype Rem]
  [decRem : DecidableEq Rem]
  K_end : Matrix (Out × Rem) (Space (Fin.last s) × Fin d) ℂ
  K_end_iso : K_endᴴ * K_end = 1

attribute [instance] QueryCircuit.fin QueryCircuit.dec QueryCircuit.finOut
  QueryCircuit.decOut QueryCircuit.finRem QueryCircuit.decRem

/-- Apply an isometry `K : Matrix β α ℂ` on the first factor and identity on `Fin D × Fin m × Fin D`. -/
def liftIso {α β : Type*} [Fintype α] {D m : ℕ}
    (K : Matrix β α ℂ) (Φ : α × Fin D × Fin m × Fin D → ℂ) :
    β × Fin D × Fin m × Fin D → ℂ :=
  fun ⟨b, x, j, k⟩ => ∑ a : α, K b a * Φ (a, x, j, k)

theorem liftIso_normSq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] {D m : ℕ}
    {K : Matrix β α ℂ} (hK : Kᴴ * K = 1) (Φ : α × Fin D × Fin m × Fin D → ℂ) :
    normSq (liftIso K Φ) = normSq Φ := by
  have h1 : normSq (liftIso K Φ) =
      ∑ p : Fin D × Fin m × Fin D, normSq (fun b : β => liftIso K Φ (b, p)) := by
    unfold normSq; rw [Fintype.sum_prod_type, sum_comm]
  have h2 : normSq Φ =
      ∑ p : Fin D × Fin m × Fin D, normSq (fun a : α => Φ (a, p)) := by
    unfold normSq; rw [Fintype.sum_prod_type, sum_comm]
  rw [h1, h2]
  refine sum_congr rfl fun ⟨x, j, k⟩ _ => ?_
  exact normSq_isometry hK (fun a => Φ (a, x, j, k))

/-- Reassociate `((R × Fin d) × Fin D × Fin m × Fin D)` with `(R × Fin d × Fin D × Fin m × Fin D)`. -/
def reassoc {R : Type*} {d D m : ℕ} (Φ : (R × Fin d) × Fin D × Fin m × Fin D → ℂ) :
    R × Fin d × Fin D × Fin m × Fin D → ℂ :=
  fun ⟨r, a, x, j, k⟩ => Φ ((r, a), x, j, k)

def unassoc {R : Type*} {d D m : ℕ} (Φ : R × Fin d × Fin D × Fin m × Fin D → ℂ) :
    (R × Fin d) × Fin D × Fin m × Fin D → ℂ :=
  fun ⟨⟨r, a⟩, x, j, k⟩ => Φ (r, a, x, j, k)

theorem normSq_reassoc {R : Type*} [Fintype R] {d D m : ℕ}
    (Φ : (R × Fin d) × Fin D × Fin m × Fin D → ℂ) :
    normSq (reassoc Φ) = normSq Φ := by
  unfold normSq reassoc
  simp only [Fintype.sum_prod_type]

theorem normSq_unassoc {R : Type*} [Fintype R] {d D m : ℕ}
    (Φ : R × Fin d × Fin D × Fin m × Fin D → ℂ) :
    normSq (unassoc Φ) = normSq Φ := by
  unfold normSq unassoc
  simp only [Fintype.sum_prod_type]

/-- Ideal state vector after `t` queries (`0 ≤ t ≤ s`). -/
def QueryCircuit.idealState {d s : ℕ} (C : QueryCircuit d s) (U : Mat (Fin d)) :
    ∀ t : Fin (s + 1), C.Space t × Fin d → ℂ :=
  Fin.induction C.init fun t prev => (C.K t).mulVec (applyU U prev)

/-- Real state vector after `t` queries (`0 ≤ t ≤ s`) reusing one program purification `ψ` and
dilated unitary `W`. -/
def QueryCircuit.realState {d s D m : ℕ} [NeZero m] (C : QueryCircuit d s)
    (W : Mat ((Fin d × Fin D) × Fin m)) (ψ : Fin D × Fin D → ℂ) :
    ∀ t : Fin (s + 1), (C.Space t × Fin d) × Fin D × Fin m × Fin D → ℂ :=
  Fin.induction (unassoc (adjoinProg ψ C.init)) fun t prev =>
    liftIso (C.K t) (unassoc (applyW W (reassoc prev)))

theorem QueryCircuit.idealState_norm {d s : ℕ} (C : QueryCircuit d s)
    {U : Mat (Fin d)} (hU : Uᴴ * U = 1) (t : Fin (s + 1)) :
    normSq (C.idealState U t) = 1 := by
  induction t using Fin.induction with
  | zero => exact C.init_norm
  | succ t ih =>
    change normSq ((C.K t).mulVec (applyU U (C.idealState U t.castSucc))) = 1
    rw [normSq_isometry (C.K_iso t), applyU_normSq hU, ih]

theorem QueryCircuit.realState_norm {d s D m : ℕ} [NeZero m] (C : QueryCircuit d s)
    {W : Mat ((Fin d × Fin D) × Fin m)} (hW : Wᴴ * W = 1)
    {ψ : Fin D × Fin D → ℂ} (hψ : normSq ψ = 1) (t : Fin (s + 1)) :
    normSq (C.realState W ψ t) = 1 := by
  induction t using Fin.induction with
  | zero =>
    change normSq (unassoc (adjoinProg ψ C.init)) = 1
    rw [normSq_unassoc, adjoinProg_normSq m hψ, C.init_norm]
  | succ t ih =>
    change normSq (liftIso (C.K t) (unassoc (applyW W (reassoc (C.realState W ψ t.castSucc))))) = 1
    rw [liftIso_normSq (C.K_iso t), normSq_unassoc, applyW_normSq hW, normSq_reassoc, ih]

/-- **Program-reuse telescoping theorem**: after `t` queries, the joint purified real state
is within Euclidean distance `t * √(2 m δ)` of the ideal state tensored with the untouched program. -/
theorem QueryCircuit.telescoping {d s D m : ℕ} [NeZero m] (C : QueryCircuit d s)
    {T : Fin m → Mat (Fin d × Fin D)} {W : Mat ((Fin d × Fin D) × Fin m)}
    {P : Fin m → Mat (Fin d)} {r : Fin m → ℕ} {σ : Mat (Fin D)} {ψ : Fin D × Fin D → ℂ}
    {z : Fin m → ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hT : IsPOVM T) (hP : IsProjMeas r P) (hσ : IsState σ)
    (hW_unit : Wᴴ * W = 1)
    (hW_comp : ∀ a b : Fin d × Fin D, W (a, 0) (b, 0) = ∑ j : Fin m, z j * T j a b)
    (hψ_norm : normSq ψ = 1)
    (hψ_pur : ∀ x y : Fin D, ∑ k : Fin D, ψ (x, k) * star (ψ (y, k)) = σ x y)
    (hz : ∀ j, ‖z j‖ = 1)
    (hacc : ∀ ρ : Mat (Fin d), IsState ρ →
      tvDist (fun j => (T j * (ρ ⊗ₖ σ)).trace.re) (fun j => (P j * ρ).trace.re) ≤ δ)
    (t : Fin (s + 1)) :
    Real.sqrt (normSq (C.realState W ψ t - unassoc (adjoinProg ψ (C.idealState (phaseUnitary z P) t)))) ≤
      (t.val : ℝ) * Real.sqrt (2 * (m : ℝ) * δ) := by
  let U := phaseUnitary z P
  have hU_unit := (phaseUnitary_unitary hP z hz).1
  induction t using Fin.induction with
  | zero =>
    simp only [realState, idealState, Fin.induction_zero, sub_self, Fin.val_zero, Nat.cast_zero,
      zero_mul]
    have hz0 : normSq (0 : (C.Space 0 × Fin d) × Fin D × Fin m × Fin D → ℂ) = 0 := by
      simp [normSq]
    rw [hz0, Real.sqrt_zero]
  | succ t ih =>
    change Real.sqrt (normSq (liftIso (C.K t) (unassoc (applyW W (reassoc (C.realState W ψ t.castSucc)))) -
        unassoc (adjoinProg ψ ((C.K t).mulVec (applyU U (C.idealState U t.castSucc)))))) ≤
      ((t.val + 1 : ℕ) : ℝ) * Real.sqrt (2 * (m : ℝ) * δ)
    push_cast
    -- Lift K t commutes with unassoc ∘ adjoinProg ψ
    have hcomm : unassoc (adjoinProg (m := m) ψ ((C.K t).mulVec (applyU U (C.idealState U t.castSucc)))) =
        liftIso (C.K t) (unassoc (adjoinProg (m := m) ψ (applyU U (C.idealState U t.castSucc)))) := by
      ext ⟨b, x, j, k⟩
      simp only [unassoc, adjoinProg, liftIso, mulVec, dotProduct]
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte, sum_mul]
        refine sum_congr rfl fun a _ => by ring
      · simp only [if_neg hj, mul_zero, sum_const_zero]
    rw [hcomm]
    -- Linearity of liftIso (C.K t)
    have hlin : ∀ Φ₁ Φ₂ : (C.Space t.castSucc × Fin d) × Fin D × Fin m × Fin D → ℂ,
        liftIso (C.K t) Φ₁ - liftIso (C.K t) Φ₂ = liftIso (C.K t) (Φ₁ - Φ₂) := by
      intro Φ₁ Φ₂; ext ⟨b, x, j, k⟩
      simp [liftIso, ← sum_sub_distrib, mul_sub]
    rw [hlin, liftIso_normSq (C.K_iso t)]
    -- Drop unassoc
    have hunlin : ∀ Ψ₁ Ψ₂ : C.Space t.castSucc × Fin d × Fin D × Fin m × Fin D → ℂ,
        unassoc Ψ₁ - unassoc Ψ₂ = unassoc (Ψ₁ - Ψ₂) := fun _ _ => rfl
    rw [hunlin, normSq_unassoc]
    -- Split at applyW W (adjoinProg ψ (C.idealState U t.castSucc))
    let mid := applyW W (adjoinProg ψ (C.idealState U t.castSucc))
    have htri := sqrt_normSq_sub_le (applyW W (reassoc (C.realState W ψ t.castSucc))) mid
      (adjoinProg ψ (applyU U (C.idealState U t.castSucc)))
    -- First term: ‖applyW W (reassoc real - adjoinProg ideal)‖ = ‖real - unassoc (adjoinProg ideal)‖
    have hWlin : ∀ Ψ₁ Ψ₂ : C.Space t.castSucc × Fin d × Fin D × Fin m × Fin D → ℂ,
        applyW W Ψ₁ - applyW W Ψ₂ = applyW W (Ψ₁ - Ψ₂) := by
      intro Ψ₁ Ψ₂; ext ⟨r0, a, x, j, k⟩
      simp only [Pi.sub_apply, applyW, ← sum_sub_distrib, mul_sub]
    have hterm1 : normSq (applyW W (reassoc (C.realState W ψ t.castSucc)) - mid) =
        normSq (C.realState W ψ t.castSucc - unassoc (adjoinProg ψ (C.idealState U t.castSucc))) := by
      rw [hWlin, applyW_normSq hW_unit]
      rw [← normSq_reassoc]
      rfl
    -- Second term: coherent_query_error
    have hterm2_sq : normSq (mid - adjoinProg ψ (applyU U (C.idealState U t.castSucc))) ≤
        2 * (m : ℝ) * δ := by
      have h := coherent_query_error hδ hT hP hσ hW_unit hW_comp hψ_norm hψ_pur hz hacc
        (C.idealState U t.castSucc)
      rw [C.idealState_norm hU_unit t.castSucc, mul_one] at h
      exact h
    have hterm2 : Real.sqrt (normSq (mid - adjoinProg ψ (applyU U (C.idealState U t.castSucc)))) ≤
        Real.sqrt (2 * (m : ℝ) * δ) := Real.sqrt_le_sqrt hterm2_sq
    calc
      Real.sqrt (normSq (applyW W (reassoc (C.realState W ψ t.castSucc)) -
          adjoinProg ψ (applyU U (C.idealState U t.castSucc))))
        ≤ Real.sqrt (normSq (applyW W (reassoc (C.realState W ψ t.castSucc)) - mid)) +
          Real.sqrt (normSq (mid - adjoinProg ψ (applyU U (C.idealState U t.castSucc)))) := htri
      _ ≤ (t.val : ℝ) * Real.sqrt (2 * (m : ℝ) * δ) + Real.sqrt (2 * (m : ℝ) * δ) := by
          rw [hterm1]; exact add_le_add ih hterm2
      _ = ((t.val : ℝ) + 1) * Real.sqrt (2 * (m : ℝ) * δ) := by ring

/-- Ideal final vector on `C.Out × C.Rem`. -/
def QueryCircuit.idealFinal {d s : ℕ} (C : QueryCircuit d s) (U : Mat (Fin d)) :
    C.Out × C.Rem → ℂ :=
  C.K_end.mulVec (C.idealState U (Fin.last s))

/-- Real final vector on `(C.Out × C.Rem) × Fin D × Fin m × Fin D`. -/
def QueryCircuit.realFinal {d s D m : ℕ} [NeZero m] (C : QueryCircuit d s)
    (W : Mat ((Fin d × Fin D) × Fin m)) (ψ : Fin D × Fin D → ℂ) :
    (C.Out × C.Rem) × Fin D × Fin m × Fin D → ℂ :=
  liftIso C.K_end (C.realState W ψ (Fin.last s))

/-- Ideal probability of outcome `o : C.Out`. -/
def QueryCircuit.idealProb {d s : ℕ} (C : QueryCircuit d s) (U : Mat (Fin d)) (o : C.Out) : ℝ :=
  ∑ r : C.Rem, ‖C.idealFinal U (o, r)‖ ^ 2

/-- Real probability of outcome `o : C.Out`. -/
def QueryCircuit.realProb {d s D m : ℕ} [NeZero m] (C : QueryCircuit d s)
    (W : Mat ((Fin d × Fin D) × Fin m)) (ψ : Fin D × Fin D → ℂ) (o : C.Out) : ℝ :=
  ∑ r : C.Rem, ∑ x : Fin D, ∑ j : Fin m, ∑ k : Fin D, ‖C.realFinal W ψ ((o, r), x, j, k)‖ ^ 2

/-- Event probability discrepancy between real and ideal runs is at most `2 s √(2 m δ)`. -/
theorem QueryCircuit.event_prob_diff {d s D m : ℕ} [NeZero m] (C : QueryCircuit d s)
    {T : Fin m → Mat (Fin d × Fin D)} {W : Mat ((Fin d × Fin D) × Fin m)}
    {P : Fin m → Mat (Fin d)} {r : Fin m → ℕ} {σ : Mat (Fin D)} {ψ : Fin D × Fin D → ℂ}
    {z : Fin m → ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hT : IsPOVM T) (hP : IsProjMeas r P) (hσ : IsState σ)
    (hW_unit : Wᴴ * W = 1)
    (hW_comp : ∀ a b : Fin d × Fin D, W (a, 0) (b, 0) = ∑ j : Fin m, z j * T j a b)
    (hψ_norm : normSq ψ = 1)
    (hψ_pur : ∀ x y : Fin D, ∑ k : Fin D, ψ (x, k) * star (ψ (y, k)) = σ x y)
    (hz : ∀ j, ‖z j‖ = 1)
    (hacc : ∀ ρ : Mat (Fin d), IsState ρ →
      tvDist (fun j => (T j * (ρ ⊗ₖ σ)).trace.re) (fun j => (P j * ρ).trace.re) ≤ δ)
    (S : Finset C.Out) :
    |(∑ o ∈ S, C.realProb W ψ o) - (∑ o ∈ S, C.idealProb (phaseUnitary z P) o)| ≤
      2 * (s : ℝ) * Real.sqrt (2 * (m : ℝ) * δ) := by
  let U := phaseUnitary z P
  have hU_unit := (phaseUnitary_unitary hP z hz).1
  let vReal := C.realFinal W ψ
  let vIdeal : (C.Out × C.Rem) × Fin D × Fin m × Fin D → ℂ :=
    fun ⟨p, x, j, k⟩ => if j = 0 then C.idealFinal U p * ψ (x, k) else 0
  have hvReal_norm : normSq vReal = 1 := by
    change normSq (liftIso C.K_end (C.realState W ψ (Fin.last s))) = 1
    rw [liftIso_normSq C.K_end_iso, C.realState_norm hW_unit hψ_norm]
  have hvIdeal_norm : normSq vIdeal = 1 := by
    have h1 : normSq (C.idealFinal U) = 1 := by
      rw [QueryCircuit.idealFinal, normSq_isometry C.K_end_iso, C.idealState_norm hU_unit]
    have h2 : normSq vIdeal = normSq (C.idealFinal U) := by
      unfold normSq vIdeal
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun o _ => sum_congr rfl fun r0 _ => ?_
      have hz0 : ∀ x : Fin D, ∑ j : Fin m, ∑ k : Fin D,
          ‖if j = 0 then C.idealFinal U (o, r0) * ψ (x, k) else 0‖ ^ 2 =
          ‖C.idealFinal U (o, r0)‖ ^ 2 * ∑ k : Fin D, ‖ψ (x, k)‖ ^ 2 := by
        intro x
        rw [sum_eq_single (0 : Fin m)]
        · simp only [↓reduceIte, norm_mul, mul_pow, ← mul_sum]
        · intro j _ hj; simp [hj]
        · simp
      simp_rw [hz0, ← mul_sum]
      have hψ' : ∑ x : Fin D, ∑ k : Fin D, ‖ψ (x, k)‖ ^ 2 = 1 := by
        simpa [normSq, Fintype.sum_prod_type] using hψ_norm
      rw [hψ', mul_one]
    rw [h2, h1]
  -- Distance between vReal and vIdeal equals distance before K_end
  have hdist : Real.sqrt (normSq (vReal - vIdeal)) ≤ (s : ℝ) * Real.sqrt (2 * (m : ℝ) * δ) := by
    have hcomm : vIdeal = liftIso C.K_end (unassoc (adjoinProg ψ (C.idealState U (Fin.last s)))) := by
      ext ⟨p, x, j, k⟩
      simp only [vIdeal, liftIso, unassoc, adjoinProg, QueryCircuit.idealFinal, mulVec, dotProduct]
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte, sum_mul]
        exact sum_congr rfl fun a _ => by ring
      · simp [hj]
    have hlin : vReal - vIdeal =
        liftIso C.K_end (C.realState W ψ (Fin.last s) -
          unassoc (adjoinProg ψ (C.idealState U (Fin.last s)))) := by
      rw [hcomm]
      ext ⟨p, x, j, k⟩
      change liftIso C.K_end (C.realState W ψ (Fin.last s)) (p, x, j, k) -
          liftIso C.K_end (unassoc (adjoinProg ψ (C.idealState U (Fin.last s)))) (p, x, j, k) = _
      simp [liftIso, ← sum_sub_distrib, mul_sub]
    rw [hlin, liftIso_normSq C.K_end_iso]
    simpa [Fin.val_last] using
      C.telescoping hδ hT hP hσ hW_unit hW_comp hψ_norm hψ_pur hz hacc (Fin.last s)
  -- Express both probabilities as sums over the coordinate subset {q | q.1.1 ∈ S}
  let Tset : Finset ((C.Out × C.Rem) × Fin D × Fin m × Fin D) :=
    univ.filter fun q => q.1.1 ∈ S
  have hsum_Tset : ∀ f : (C.Out × C.Rem) × Fin D × Fin m × Fin D → ℝ,
      ∑ q ∈ Tset, f q =
      ∑ o ∈ S, ∑ r0 : C.Rem, ∑ x : Fin D, ∑ j : Fin m, ∑ k : Fin D, f ((o, r0), x, j, k) := by
    intro f
    simp only [Tset, sum_filter, Fintype.sum_prod_type]
    have hite : ∀ o : C.Out,
        (∑ r0 : C.Rem, ∑ x : Fin D, ∑ j : Fin m, ∑ k : Fin D,
          if o ∈ S then f ((o, r0), x, j, k) else 0) =
        if o ∈ S then ∑ r0 : C.Rem, ∑ x : Fin D, ∑ j : Fin m, ∑ k : Fin D, f ((o, r0), x, j, k) else 0 := by
      intro o; split_ifs <;> simp
    simp_rw [hite]
    rw [← sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hRealS : ∑ q ∈ Tset, ‖vReal q‖ ^ 2 = ∑ o ∈ S, C.realProb W ψ o := by
    rw [hsum_Tset]
    rfl
  have hIdealS : ∑ q ∈ Tset, ‖vIdeal q‖ ^ 2 = ∑ o ∈ S, C.idealProb U o := by
    rw [hsum_Tset]
    refine sum_congr rfl fun o _ => ?_
    unfold QueryCircuit.idealProb
    refine sum_congr rfl fun r0 _ => ?_
    have hz0 : ∀ x : Fin D, ∑ j : Fin m, ∑ k : Fin D,
        ‖vIdeal ((o, r0), x, j, k)‖ ^ 2 =
        ‖C.idealFinal U (o, r0)‖ ^ 2 * ∑ k : Fin D, ‖ψ (x, k)‖ ^ 2 := by
      intro x
      simp only [vIdeal]
      rw [sum_eq_single (0 : Fin m)]
      · simp only [↓reduceIte, norm_mul, mul_pow, ← mul_sum]
      · intro j _ hj; simp [hj]
      · intro h0; exact absurd (mem_univ (0 : Fin m)) h0
    simp_rw [hz0, ← mul_sum]
    have hψ' : ∑ x : Fin D, ∑ k : Fin D, ‖ψ (x, k)‖ ^ 2 = 1 := by
      simpa [normSq, Fintype.sum_prod_type] using hψ_norm
    rw [hψ', mul_one]
  rw [← hRealS, ← hIdealS]
  calc
    |(∑ q ∈ Tset, ‖vReal q‖ ^ 2) - (∑ q ∈ Tset, ‖vIdeal q‖ ^ 2)|
      ≤ 2 * Real.sqrt (normSq (vReal - vIdeal)) :=
        subset_prob_diff_le vReal vIdeal hvReal_norm hvIdeal_norm Tset
    _ ≤ 2 * ((s : ℝ) * Real.sqrt (2 * (m : ℝ) * δ)) :=
        mul_le_mul_of_nonneg_left hdist (by norm_num)
    _ = 2 * (s : ℝ) * Real.sqrt (2 * (m : ℝ) * δ) := by ring

/-! ### Fixed Single-Register POVM Induced by `QueryCircuit` & One-Use Dimension Bound -/

/-- Stepwise linear matrix `realMatrixStep t` for `QueryCircuit`. -/
def QueryCircuit.realMatrixStep {d s D m : ℕ} [NeZero m] (C : QueryCircuit d s)
    (W : Mat ((Fin d × Fin D) × Fin m)) :
    ∀ t : Fin (s + 1), Matrix ((C.Space t × Fin d) × Fin D × Fin m) (Fin D) ℂ :=
  Fin.induction
    (Matrix.of fun ⟨⟨r, a⟩, x, j⟩ x₀ => if j = 0 ∧ x = x₀ then C.init (r, a) else 0)
    fun t prev =>
      Matrix.of fun ⟨b, x, j⟩ x₀ =>
        ∑ a : C.Space t.castSucc × Fin d, C.K t b a *
          ∑ c : Fin d, ∑ y : Fin D, ∑ l : Fin m,
            W ((a.2, x), j) ((c, y), l) * prev ((a.1, c), y, l) x₀

/-- Explicit linear map `L : Fin D → ((C.Out × C.Rem) × Fin D × Fin m)` representing the
entire real circuit acting on a single program basis vector `|x⟩_P` (before coupling to `P'`). -/
def QueryCircuit.realMatrix {d s D m : ℕ} [NeZero m] (C : QueryCircuit d s)
    (W : Mat ((Fin d × Fin D) × Fin m)) :
    Matrix ((C.Out × C.Rem) × Fin D × Fin m) (Fin D) ℂ :=
  Matrix.of fun ⟨p, x, j⟩ x₀ =>
    ∑ a : C.Space (Fin.last s) × Fin d, C.K_end p a * C.realMatrixStep W (Fin.last s) (a, x, j) x₀

theorem QueryCircuit.realFinal_eq_realMatrix {d s D m : ℕ} [NeZero m] (C : QueryCircuit d s)
    (W : Mat ((Fin d × Fin D) × Fin m)) (ψ : Fin D × Fin D → ℂ)
    (p : C.Out × C.Rem) (x : Fin D) (j : Fin m) (k : Fin D) :
    C.realFinal W ψ (p, x, j, k) =
      ∑ x₀ : Fin D, C.realMatrix W (p, x, j) x₀ * ψ (x₀, k) := by
  have hstep : ∀ t : Fin (s + 1), ∀ a x j k,
      C.realState W ψ t (a, x, j, k) = ∑ x₀ : Fin D, C.realMatrixStep W t (a, x, j) x₀ * ψ (x₀, k) := by
    intro t
    induction t using Fin.induction with
    | zero =>
      intro ⟨r, a⟩ x j k
      change (if j = 0 then C.init (r, a) * ψ (x, k) else 0) =
        ∑ x₀ : Fin D, (if j = 0 ∧ x = x₀ then C.init (r, a) else 0) * ψ (x₀, k)
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte, true_and]
        rw [sum_eq_single x]
        · simp
        · intro x₀ _ hx₀; simp [Ne.symm hx₀]
        · simp
      · simp [hj]
    | succ t ih =>
      intro b x j k
      change ∑ a : C.Space t.castSucc × Fin d, C.K t b a *
          ∑ c : Fin d, ∑ y : Fin D, ∑ l : Fin m,
            W ((a.2, x), j) ((c, y), l) * C.realState W ψ t.castSucc ((a.1, c), y, l, k) =
        ∑ x₀ : Fin D, (∑ a : C.Space t.castSucc × Fin d, C.K t b a *
          ∑ c : Fin d, ∑ y : Fin D, ∑ l : Fin m,
            W ((a.2, x), j) ((c, y), l) * C.realMatrixStep W t.castSucc ((a.1, c), y, l) x₀) * ψ (x₀, k)
      have hsub : ∀ a : C.Space t.castSucc × Fin d,
          C.K t b a * ∑ c : Fin d, ∑ y : Fin D, ∑ l : Fin m,
            W ((a.2, x), j) ((c, y), l) * C.realState W ψ t.castSucc ((a.1, c), y, l, k) =
          ∑ x₀ : Fin D, (C.K t b a * ∑ c : Fin d, ∑ y : Fin D, ∑ l : Fin m,
            W ((a.2, x), j) ((c, y), l) * C.realMatrixStep W t.castSucc ((a.1, c), y, l) x₀) * ψ (x₀, k) := by
        intro a
        simp_rw [ih]
        have h1 : ∀ c y l,
            W ((a.2, x), j) ((c, y), l) * ∑ x₀ : Fin D, C.realMatrixStep W t.castSucc ((a.1, c), y, l) x₀ * ψ (x₀, k) =
            ∑ x₀ : Fin D, (W ((a.2, x), j) ((c, y), l) * C.realMatrixStep W t.castSucc ((a.1, c), y, l) x₀) * ψ (x₀, k) := by
          intro c y l; rw [mul_sum]; exact sum_congr rfl fun x₀ _ => by ring
        simp_rw [h1]
        conv_lhs => arg 2; arg 2; ext c; arg 2; ext y; rw [sum_comm]
        conv_lhs => arg 2; arg 2; ext c; rw [sum_comm]
        conv_lhs => arg 2; rw [sum_comm]
        rw [mul_sum]
        refine sum_congr rfl fun x₀ _ => ?_
        simp only [sum_mul, mul_sum, mul_assoc]
      simp_rw [hsub]
      rw [sum_comm]
      refine sum_congr rfl fun x₀ _ => by rw [sum_mul]
  -- Apply K_end
  simp only [QueryCircuit.realFinal, liftIso, QueryCircuit.realMatrix, of_apply]
  have h1 : ∀ a : C.Space (Fin.last s) × Fin d,
      C.K_end p a * C.realState W ψ (Fin.last s) (a, x, j, k) =
      ∑ x₀ : Fin D, (C.K_end p a * C.realMatrixStep W (Fin.last s) (a, x, j) x₀) * ψ (x₀, k) := by
    intro a
    rw [hstep (Fin.last s) a x j k, mul_sum]
    exact sum_congr rfl fun x₀ _ => by ring
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun x₀ _ => by rw [sum_mul]

/-- `realMatrix` is an isometry `Fin D → ((C.Out × C.Rem) × Fin D × Fin m)` whenever `W` is unitary. -/
theorem QueryCircuit.realMatrix_isometry {d s D m : ℕ} [NeZero m] (C : QueryCircuit d s)
    {W : Mat ((Fin d × Fin D) × Fin m)} (hW : Wᴴ * W = 1) :
    (C.realMatrix W)ᴴ * C.realMatrix W = 1 := by
  -- Proof via polarization from norm preservation on every vector u : Fin D → ℂ!
  have hnorm : ∀ u : Fin D → ℂ, normSq ((C.realMatrix W).mulVec u) = normSq u := by
    intro u
    -- Embed u into ψ (x, k) = if k = 0 then u x else 0 (assuming D > 0; if D = 0 trivial!)
    by_cases hD : D = 0
    · subst hD; simp [normSq]
    · haveI : NeZero D := ⟨hD⟩
      let ψ : Fin D × Fin D → ℂ := fun p => if p.2 = 0 then u p.1 else 0
      -- Compare normSq (C.realFinal W ψ) with normSq ((C.realMatrix W).mulVec u)
      have h1 : normSq (C.realFinal W ψ) = normSq ((C.realMatrix W).mulVec u) := by
        unfold normSq
        simp only [Fintype.sum_prod_type]
        refine sum_congr rfl fun o _ => sum_congr rfl fun r0 _ =>
          sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
        rw [sum_eq_single (0 : Fin D)]
        · rw [C.realFinal_eq_realMatrix W ψ (o, r0) x j 0]
          simp [ψ, mulVec, dotProduct]
        · intro k _ hk
          rw [C.realFinal_eq_realMatrix W ψ (o, r0) x j k]
          simp [ψ, hk]
        · simp
      have h2 : normSq (C.realFinal W ψ) = normSq ψ := by
        -- Prove normSq (C.realState W ψ t) = normSq ψ by induction
        have hs : ∀ t : Fin (s + 1), normSq (C.realState W ψ t) = normSq ψ := by
          intro t
          induction t using Fin.induction with
          | zero =>
            simp only [QueryCircuit.realState, Fin.induction_zero]
            rw [normSq_unassoc]
            unfold normSq adjoinProg
            simp only [Fintype.sum_prod_type]
            have h0 : ∀ r a x, ∑ j : Fin m, ∑ k : Fin D,
                ‖if j = 0 then C.init (r, a) * ψ (x, k) else 0‖ ^ 2 =
                ‖C.init (r, a)‖ ^ 2 * ∑ k : Fin D, ‖ψ (x, k)‖ ^ 2 := by
              intro r a x
              rw [sum_eq_single (0 : Fin m)]
              · simp only [↓reduceIte, norm_mul, mul_pow, ← mul_sum]
              · intro j _ hj; simp [hj]
              · simp
            simp_rw [h0, ← mul_sum, ← sum_mul]
            have hi : ∑ r, ∑ a, ‖C.init (r, a)‖ ^ 2 = 1 := by
              simpa [normSq, Fintype.sum_prod_type] using C.init_norm
            rw [hi, one_mul]
          | succ t ih =>
            change normSq (liftIso (C.K t) (unassoc (applyW W (reassoc (C.realState W ψ t.castSucc))))) = normSq ψ
            rw [liftIso_normSq (C.K_iso t), normSq_unassoc, applyW_normSq hW, normSq_reassoc, ih]
        rw [QueryCircuit.realFinal, liftIso_normSq C.K_end_iso, hs]
      have h3 : normSq ψ = normSq u := by
        unfold normSq ψ
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_eq_single (0 : Fin D)]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      rw [← h1, h2, h3]
  -- Standard polarization: if M = Lᴴ * L - 1 is Hermitian and uᴴ M u = 0 for all u, then M = 0
  let M : Mat (Fin D) := (C.realMatrix W)ᴴ * C.realMatrix W - 1
  have hMH : M.IsHermitian := by
    simp only [M, IsHermitian, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_one]
  have hM0 : ∀ u : Fin D → ℂ, star u ⬝ᵥ M.mulVec u = 0 := by
    intro u
    have hq : star u ⬝ᵥ ((C.realMatrix W)ᴴ * C.realMatrix W).mulVec u = star u ⬝ᵥ u := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, ← ofReal_normSq, ← ofReal_normSq,
        hnorm u]
    simp only [M, sub_mulVec, one_mulVec, dotProduct_sub, hq, sub_self]
  -- Extract every entry M a b = 0 using u = e_a, e_a + e_b, e_a + I * e_b
  have hM_zero : M = 0 := by
    ext a b
    have hdiag : ∀ c : Fin D, M c c = 0 := by
      intro c
      have h := hM0 (Pi.single c 1)
      simpa [dotProduct, mulVec, Pi.single_apply] using h
    by_cases hab : a = b
    · subst hab; exact hdiag a
    · have h1 := hM0 ((Pi.single a (1 : ℂ) : Fin D → ℂ) + (Pi.single b (1 : ℂ) : Fin D → ℂ))
      have h2 := hM0 ((Pi.single a (1 : ℂ) : Fin D → ℂ) + Complex.I • (Pi.single b (1 : ℂ) : Fin D → ℂ))
      have hexp : ∀ c₁ c₂ : ℂ,
          star (c₁ • (Pi.single a (1 : ℂ) : Fin D → ℂ) + c₂ • (Pi.single b (1 : ℂ) : Fin D → ℂ)) ⬝ᵥ
            M.mulVec (c₁ • (Pi.single a (1 : ℂ) : Fin D → ℂ) + c₂ • (Pi.single b (1 : ℂ) : Fin D → ℂ)) =
          star c₁ * c₂ * M a b + star c₂ * c₁ * M b a := by
        intro c₁ c₂
        let ea : Fin D → ℂ := Pi.single a (1 : ℂ)
        let eb : Fin D → ℂ := Pi.single b (1 : ℂ)
        have hrow : ∀ x : Fin D,
            M.mulVec (c₁ • (Pi.single a (1 : ℂ) : Fin D → ℂ) + c₂ • (Pi.single b (1 : ℂ) : Fin D → ℂ)) x =
            c₁ * M x a + c₂ * M x b := by
          intro x
          simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, mul_add, sum_add_distrib]
          congr 1
          · rw [sum_eq_single a]
            · simp [mul_comm]
            · intro y _ hya; simp [hya]
            · simp
          · rw [sum_eq_single b]
            · simp [mul_comm]
            · intro y _ hyb; simp [hyb]
            · simp
        simp only [dotProduct, Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [hrow]
        have hsum : ∑ x : Fin D,
            star (c₁ * (Pi.single a (1 : ℂ) : Fin D → ℂ) x + c₂ * (Pi.single b (1 : ℂ) : Fin D → ℂ) x) *
              (c₁ * M x a + c₂ * M x b) =
            star c₁ * (c₁ * M a a + c₂ * M a b) + star c₂ * (c₁ * M b a + c₂ * M b b) := by
          simp only [star_add, add_mul, sum_add_distrib, Pi.single_apply]
          congr 1
          · rw [sum_eq_single a]
            · simp
            · intro x _ hxa; simp [hxa]
            · simp
          · rw [sum_eq_single b]
            · simp
            · intro x _ hxb; simp [hxb]
            · simp
        rw [hsum, hdiag a, hdiag b]
        ring
      have e1 : M a b + M b a = 0 := by
        have := hexp 1 1
        simp only [one_smul, star_one, one_mul, mul_one] at this
        rw [← this]; exact h1
      have e2 : Complex.I * M a b - Complex.I * M b a = 0 := by
        have := hexp 1 Complex.I
        simp only [one_smul, star_one, one_mul, mul_one, Complex.star_def, Complex.conj_I] at this
        have h' : Complex.I * M a b - Complex.I * M b a =
            Complex.I * M a b + (-Complex.I) * M b a := by ring
        rw [h', ← this]; exact h2
      have h2' : M a b - M b a = 0 := by
        have hI : Complex.I * (M a b - M b a) = 0 := by linear_combination e2
        exact (mul_eq_zero.mp hI).resolve_left Complex.I_ne_zero
      change M a b = 0
      linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * h2'
  exact sub_eq_zero.mp hM_zero

/-- The real circuit induces a single fixed POVM `F : C.Out → Mat (Fin D)` on the program register
satisfying `realProb W ψ o = (F o * σ).trace.re` for every state `σ` with purification `ψ`. -/
theorem QueryCircuit.induced_program_povm {d s D m : ℕ} [NeZero m] (C : QueryCircuit d s)
    {W : Mat ((Fin d × Fin D) × Fin m)} (hW : Wᴴ * W = 1) :
    ∃ F : C.Out → Mat (Fin D),
      (∀ o, (F o).PosSemidef) ∧
      ∑ o, F o = 1 ∧
      ∀ (σ : Mat (Fin D)) (ψ : Fin D × Fin D → ℂ),
        (∀ x y : Fin D, ∑ k : Fin D, ψ (x, k) * star (ψ (y, k)) = σ x y) →
        ∀ o : C.Out, C.realProb W ψ o = (F o * σ).trace.re := by
  let L := C.realMatrix W
  let L_o : C.Out → Matrix (C.Rem × Fin D × Fin m) (Fin D) ℂ :=
    fun o => Matrix.of fun ⟨r0, x, j⟩ x₀ => L ((o, r0), x, j) x₀
  let F : C.Out → Mat (Fin D) := fun o => (L_o o)ᴴ * L_o o
  refine ⟨F, fun o => posSemidef_conjTranspose_mul_self (L_o o), ?_, ?_⟩
  · ext x₁ x₂
    rw [Matrix.sum_apply]
    have hL := congrFun (congrFun (C.realMatrix_isometry hW) x₁) x₂
    rw [← hL]
    simp only [F, L_o, L, mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type]
  · intro σ ψ hψ o
    unfold QueryCircuit.realProb
    have heq : ∀ (r0 : C.Rem) (x : Fin D) (j : Fin m),
        ∑ k : Fin D, ‖C.realFinal W ψ ((o, r0), x, j, k)‖ ^ 2 =
        (∑ x₁ : Fin D, ∑ x₂ : Fin D,
          star (L ((o, r0), x, j) x₁) * L ((o, r0), x, j) x₂ * σ x₂ x₁).re := by
      intro r0 x j
      have hC : ((∑ k : Fin D, ‖C.realFinal W ψ ((o, r0), x, j, k)‖ ^ 2 : ℝ) : ℂ) =
          ∑ x₁ : Fin D, ∑ x₂ : Fin D,
            star (L ((o, r0), x, j) x₁) * L ((o, r0), x, j) x₂ * σ x₂ x₁ := by
        push_cast
        simp_rw [← Complex.conj_mul', C.realFinal_eq_realMatrix]
        calc
          ∑ k : Fin D, starRingEnd ℂ (∑ x₁, L ((o, r0), x, j) x₁ * ψ (x₁, k)) *
              (∑ x₂, L ((o, r0), x, j) x₂ * ψ (x₂, k))
            = ∑ k : Fin D, ∑ x₁ : Fin D, ∑ x₂ : Fin D,
                star (L ((o, r0), x, j) x₁) * L ((o, r0), x, j) x₂ *
                  (ψ (x₂, k) * star (ψ (x₁, k))) := by
              refine sum_congr rfl fun k _ => ?_
              rw [map_sum, sum_mul]
              refine sum_congr rfl fun x₁ _ => ?_
              rw [map_mul, mul_sum]
              refine sum_congr rfl fun x₂ _ => by simp only [Complex.star_def]; ring
          _ = ∑ x₁ : Fin D, ∑ x₂ : Fin D,
                star (L ((o, r0), x, j) x₁) * L ((o, r0), x, j) x₂ *
                  (∑ k : Fin D, ψ (x₂, k) * star (ψ (x₁, k))) := by
              rw [sum_comm]
              refine sum_congr rfl fun x₁ _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun x₂ _ => by rw [mul_sum]
          _ = ∑ x₁ : Fin D, ∑ x₂ : Fin D,
                star (L ((o, r0), x, j) x₁) * L ((o, r0), x, j) x₂ * σ x₂ x₁ := by
              simp_rw [hψ]
      rw [← Complex.ofReal_re (∑ k : Fin D, ‖C.realFinal W ψ ((o, r0), x, j, k)‖ ^ 2), hC]
    simp_rw [heq, ← Complex.re_sum]
    congr 1
    simp only [trace, diag_apply, F, L_o, mul_apply, conjTranspose_apply, of_apply,
      Fintype.sum_prod_type]
    -- Reorder sums: (r0, x, j, x₁, x₂) ↔ (x₁, x₂, r0, x, j)
    trans ∑ x₁ : Fin D, ∑ x₂ : Fin D,
        (∑ r0 : C.Rem, ∑ x : Fin D, ∑ j : Fin m,
          star (L ((o, r0), x, j) x₁) * L ((o, r0), x, j) x₂) * σ x₂ x₁
    · conv_lhs =>
        arg 2; ext r0; arg 2; ext x; rw [sum_comm]
      conv_lhs =>
        arg 2; ext r0; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun x₁ _ => ?_
      conv_lhs =>
        arg 2; ext r0; arg 2; ext x; rw [sum_comm]
      conv_lhs =>
        arg 2; ext r0; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun x₂ _ => by
        rw [sum_mul]; refine sum_congr rfl fun r0 _ => ?_
        rw [sum_mul]; refine sum_congr rfl fun x _ => ?_
        rw [sum_mul]
    · refine sum_congr rfl fun x₁ _ => sum_congr rfl fun x₂ _ => rfl

/-- Single-use Holevo-style dimension bound: for any POVM `F` on `Fin D`, states `σ_i`,
and pairwise disjoint acceptance regions `S_i`, `∑ i, ∑ o ∈ S_i, Tr(F_o σ_i) ≤ D`. -/
theorem povm_disjoint_trace_le_dim {D : ℕ} {Out I : Type*} [Fintype Out] [DecidableEq Out]
    [Fintype I] [DecidableEq I]
    {F : Out → Mat (Fin D)} (hF_pos : ∀ o, (F o).PosSemidef) (hF_sum : ∑ o, F o = 1)
    (σ : I → Mat (Fin D)) (hσ : ∀ i, IsState (σ i))
    (S : I → Finset Out) (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∑ i : I, ∑ o ∈ S i, (F o * σ i).trace.re ≤ (D : ℝ) := by
  -- First show: for any PSD A and state σ, Re Tr(A σ) ≤ Re Tr(A)
  have htr_le : ∀ (A σ0 : Mat (Fin D)), A.PosSemidef → IsState σ0 →
      (A * σ0).trace.re ≤ A.trace.re := by
    intro A σ0 hA hσ0
    -- Write I - σ0 = PSD (since σ0 is PSD with eigenvalues ≤ ∑ eigenvalues = trace = 1)
    have hle1 : (1 - σ0).PosSemidef := by
      let hH := hσ0.1.isHermitian
      let U : Mat (Fin D) := hH.eigenvectorUnitary
      let lam : Fin D → ℝ := hH.eigenvalues
      have hlam_nn : ∀ k, 0 ≤ lam k := hσ0.1.eigenvalues_nonneg
      have htr : ∑ k, lam k = 1 := by
        have h1 := hH.trace_eq_sum_eigenvalues
        rw [hσ0.2] at h1
        exact (Complex.ofReal_injective (by push_cast; exact h1)).symm
      have hlam_le : ∀ k, lam k ≤ 1 := fun k => by
        rw [← htr]
        exact single_le_sum (f := lam) (fun j _ => hlam_nn j) (mem_univ k)
      have hU_r : U * Uᴴ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose] using
          (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property)
      have hspec : σ0 = U * diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
        simpa [U, lam, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
      have hdiff : 1 - σ0 = U * diagonal (fun k => ((1 - lam k : ℝ) : ℂ)) * Uᴴ := by
        calc
          1 - σ0 = U * 1 * Uᴴ - U * diagonal (fun k => (lam k : ℂ)) * Uᴴ := by
            rw [mul_one, hU_r, hspec]
          _ = U * (1 - diagonal (fun k => (lam k : ℂ))) * Uᴴ := by
            rw [← sub_mul, ← mul_sub]
          _ = U * diagonal (fun k => ((1 - lam k : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext a b
            by_cases h : a = b
            · subst h; simp
            · simp [h]
      rw [hdiff]
      have hd_psd : (diagonal (fun k : Fin D => ((1 - lam k : ℝ) : ℂ))).PosSemidef := by
        rw [posSemidef_diagonal_iff]
        intro k
        have : (0 : ℝ) ≤ 1 - lam k := sub_nonneg.mpr (hlam_le k)
        exact_mod_cast this
      exact hd_psd.mul_mul_conjTranspose_same U
    -- Now Tr(A * (1 - σ0)) ≥ 0 because A and 1 - σ0 are PSD
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hle1.nonneg
    rw [Matrix.star_eq_conjTranspose] at hB
    have hnn : 0 ≤ (A * (1 - σ0)).trace.re := by
      rw [hB, ← mul_assoc, trace_mul_cycle]
      exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same B).trace_nonneg).1
    rw [mul_sub, mul_one, trace_sub, Complex.sub_re] at hnn
    linarith
  calc
    ∑ i : I, ∑ o ∈ S i, (F o * σ i).trace.re
      ≤ ∑ i : I, ∑ o ∈ S i, (F o).trace.re :=
        sum_le_sum fun i _ => sum_le_sum fun o _ => htr_le (F o) (σ i) (hF_pos o) (hσ i)
    _ = ∑ o ∈ univ.biUnion S, (F o).trace.re := by
        rw [sum_biUnion]
        intro i _ j _ hij; exact hdisj i j hij
    _ ≤ ∑ o : Out, (F o).trace.re :=
        sum_le_univ_sum_of_nonneg fun o => (Complex.nonneg_iff.mp (hF_pos o).trace_nonneg).1
    _ = (∑ o : Out, F o).trace.re := by rw [← Complex.re_sum, ← trace_sum]
    _ = (1 : Mat (Fin D)).trace.re := by rw [hF_sum]
    _ = (D : ℝ) := by simp [trace]

/-- **Master One-Use Lower Bound**: if an `s`-query circuit distinguishes `|I|` rank-`r`
projective measurements with ideal success probability `≥ a` on pairwise disjoint acceptance
regions `S_i`, then every `D`-dimensional `δ`-accurate universal programmable detector obeys
`|I| * (a - 2 s √(2 m δ)) ≤ D`. -/
theorem one_use_dimension_bound {d D s m : ℕ} [NeZero m] {r : Fin m → ℕ} {δ a : ℝ}
    (hδ : 0 ≤ δ) (huniv : IsUniversalProgram d D r δ)
    (z : Fin m → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (C : QueryCircuit d s)
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Fin m → Mat (Fin d)) (hP : ∀ i, IsProjMeas r (P i))
    (S : I → Finset C.Out) (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hsucc : ∀ i, a ≤ ∑ o ∈ S i, C.idealProb (phaseUnitary z (P i)) o) :
    (Fintype.card I : ℝ) * (a - 2 * (s : ℝ) * Real.sqrt (2 * (m : ℝ) * δ)) ≤ (D : ℝ) := by
  obtain ⟨T, hT, hprog⟩ := huniv
  obtain ⟨W, hWl, _, hW_comp⟩ := povm_unitary_dilation T hT z hz
  obtain ⟨F, hF_pos, hF_sum, hF_eq⟩ := C.induced_program_povm hWl
  choose σ hσ hacc using fun i => hprog (P i) (hP i)
  choose ψ hψ_norm hψ_pur using fun i => purify_state (hσ i)
  have hreal_lb : ∀ i : I,
      a - 2 * (s : ℝ) * Real.sqrt (2 * (m : ℝ) * δ) ≤ ∑ o ∈ S i, (F o * σ i).trace.re := by
    intro i
    have hdiff := C.event_prob_diff hδ hT (hP i) (hσ i) hWl hW_comp (hψ_norm i) (hψ_pur i)
      hz (hacc i) (S i)
    have hprob_eq : ∑ o ∈ S i, C.realProb W (ψ i) o = ∑ o ∈ S i, (F o * σ i).trace.re :=
      sum_congr rfl fun o _ => hF_eq (σ i) (ψ i) (hψ_pur i) o
    rw [hprob_eq] at hdiff
    have ha := hsucc i
    have hab := (abs_le.mp hdiff).1
    linarith
  calc
    (Fintype.card I : ℝ) * (a - 2 * (s : ℝ) * Real.sqrt (2 * (m : ℝ) * δ))
      = ∑ _i : I, (a - 2 * (s : ℝ) * Real.sqrt (2 * (m : ℝ) * δ)) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ i : I, ∑ o ∈ S i, (F o * σ i).trace.re := sum_le_sum fun i _ => hreal_lb i
    _ ≤ (D : ℝ) := povm_disjoint_trace_le_dim hF_pos hF_sum σ hσ S hdisj

end ProgMeas
