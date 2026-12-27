import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Programmable Quantum Measurements — Basic Definitions & Spectral Lemmas

Formalizes the universal programmable quantum measurement problem from
`studies/frontiers/PROGRAMMING.md`:
- Yoshida, Soeda & Murao (2024, arXiv:2401.10137, pp. 29–30) binary rank-`k` conjecture
- Pérez-García (2006, quant-ph/0602084) rank-1 projective exponent `d(d-1)/2`
- All binary POVMs exponent `⌊d^2/4⌋`
- General rank-`(r₁, …, rₘ)` projective measurements exponent `(d^2 - ∑ rⱼ^2) / 2`.
-/

noncomputable section
open Matrix Finset
open scoped ComplexOrder MatrixOrder RealInnerProductSpace Kronecker

namespace ProgMeas

abbrev Mat (n : Type*) := Matrix n n ℂ
abbrev Vec (n : Type*) := EuclideanSpace ℂ n

/-- A finite-dimensional quantum state (density matrix). -/
def IsState {n : Type*} [Fintype n] [DecidableEq n] (ρ : Mat n) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- An `m`-outcome POVM on `n`. -/
def IsPOVM {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ} (E : Fin m → Mat n) : Prop :=
  (∀ j, (E j).PosSemidef) ∧ ∑ j, E j = 1

/-- An ordered family of orthogonal projections resolving the identity with ranks `r`. -/
def IsProjMeas {d m : ℕ} (r : Fin m → ℕ) (P : Fin m → Mat (Fin d)) : Prop :=
  (∀ j, (P j).IsHermitian) ∧
  (∀ j, P j * P j = P j) ∧
  (∀ i j, i ≠ j → P i * P j = 0) ∧
  ∑ j, P j = 1 ∧
  (∀ j, (P j).trace = (r j : ℂ))

/-- Real manifold dimension `q = d^2 - ∑ rⱼ^2` of the flag manifold `U(d) / ∏ U(rⱼ)`. -/
def paramDim (d : ℕ) {m : ℕ} (r : Fin m → ℕ) : ℕ :=
  d ^ 2 - ∑ j, (r j) ^ 2

/-- Total variation distance between two finite outcome distributions. -/
def tvDist {m : ℕ} (p q : Fin m → ℝ) : ℝ :=
  (1 / 2) * ∑ j, |p j - q j|

/-- Partial trace over the program register: `(inducedEffect T σ) a b = ∑ x y, T (a,x) (b,y) * σ y x`. -/
def inducedEffect {n p : Type*} [Fintype p]
    (T : Mat (n × p)) (σ : Mat p) : Mat n :=
  Matrix.of fun a b => ∑ x : p, ∑ y : p, T (a, x) (b, y) * σ y x

/-- A `D`-dimensional universal programmable detector for rank-`r` projective measurements
at worst-case total variation error `δ`. -/
def IsUniversalProgram (d D : ℕ) {m : ℕ} (r : Fin m → ℕ) (δ : ℝ) : Prop :=
  ∃ T : Fin m → Mat (Fin d × Fin D),
    IsPOVM T ∧
    ∀ P : Fin m → Mat (Fin d), IsProjMeas r P →
      ∃ σ : Mat (Fin D), IsState σ ∧
        ∀ ρ : Mat (Fin d), IsState ρ →
          tvDist (fun j => (T j * (ρ ⊗ₖ σ)).trace.re)
                 (fun j => (P j * ρ).trace.re) ≤ δ

/-- A `D`-dimensional universal programmable detector for all binary POVMs `(E, 1 - E)`. -/
def IsUniversalBinaryPOVM (d D : ℕ) (δ : ℝ) : Prop :=
  ∃ T : Fin 2 → Mat (Fin d × Fin D),
    IsPOVM T ∧
    ∀ E : Fin 2 → Mat (Fin d), IsPOVM E →
      ∃ σ : Mat (Fin D), IsState σ ∧
        ∀ ρ : Mat (Fin d), IsState ρ →
          tvDist (fun j => (T j * (ρ ⊗ₖ σ)).trace.re)
                 (fun j => (E j * ρ).trace.re) ≤ δ

/-! ### Classical programs -/

/-- A classical program state: a density matrix that is diagonal in the fixed computational
basis of the program register, i.e. a probability distribution over `D` classical labels. -/
def IsClassicalState {D : ℕ} (σ : Mat (Fin D)) : Prop :=
  IsState σ ∧ ∀ p q : Fin D, p ≠ q → σ p q = 0

/-- Classical-program variant of `IsUniversalProgram`: one fixed joint POVM, and every target
is reached by a classical program state. -/
def IsUniversalClassicalProgram (d D : ℕ) {m : ℕ} (r : Fin m → ℕ) (δ : ℝ) : Prop :=
  ∃ T : Fin m → Mat (Fin d × Fin D),
    IsPOVM T ∧
    ∀ P : Fin m → Mat (Fin d), IsProjMeas r P →
      ∃ σ : Mat (Fin D), IsClassicalState σ ∧
        ∀ ρ : Mat (Fin d), IsState ρ →
          tvDist (fun j => (T j * (ρ ⊗ₖ σ)).trace.re)
                 (fun j => (P j * ρ).trace.re) ≤ δ

/-- Classical-program variant of `IsUniversalBinaryPOVM`. -/
def IsUniversalClassicalBinaryPOVM (d D : ℕ) (δ : ℝ) : Prop :=
  ∃ T : Fin 2 → Mat (Fin d × Fin D),
    IsPOVM T ∧
    ∀ E : Fin 2 → Mat (Fin d), IsPOVM E →
      ∃ σ : Mat (Fin D), IsClassicalState σ ∧
        ∀ ρ : Mat (Fin d), IsState ρ →
          tvDist (fun j => (T j * (ρ ⊗ₖ σ)).trace.re)
                 (fun j => (E j * ρ).trace.re) ≤ δ

/-- A classical-program universal detector is in particular a universal detector. -/
theorem IsUniversalClassicalProgram.toUniversal {d D m : ℕ} {r : Fin m → ℕ} {δ : ℝ}
    (h : IsUniversalClassicalProgram d D r δ) : IsUniversalProgram d D r δ := by
  obtain ⟨T, hT, hP⟩ := h
  refine ⟨T, hT, fun P hPm => ?_⟩
  obtain ⟨σ, hσ, hclose⟩ := hP P hPm
  exact ⟨σ, hσ.1, hclose⟩

/-- A classical-program universal binary-POVM detector is in particular a universal one. -/
theorem IsUniversalClassicalBinaryPOVM.toUniversal {d D : ℕ} {δ : ℝ}
    (h : IsUniversalClassicalBinaryPOVM d D δ) : IsUniversalBinaryPOVM d D δ := by
  obtain ⟨T, hT, hE⟩ := h
  refine ⟨T, hT, fun E hEm => ?_⟩
  obtain ⟨σ, hσ, hclose⟩ := hE E hEm
  exact ⟨σ, hσ.1, hclose⟩

/-! ### Dimension formulas for `paramDim` -/

theorem sum_sq_le_sq_sum {m : ℕ} (r : Fin m → ℕ) :
    ∑ j, (r j) ^ 2 ≤ (∑ j, r j) ^ 2 := by
  have h : (∑ j, r j) ^ 2 = ∑ j, ∑ k, r j * r k := by
    rw [sq, sum_mul]
    exact sum_congr rfl fun j _ => mul_sum _ _ _
  rw [h]
  refine sum_le_sum fun j _ => ?_
  calc (r j) ^ 2 = r j * r j := sq (r j)
    _ ≤ ∑ k, r j * r k :=
      single_le_sum (f := fun k => r j * r k) (fun _ _ => Nat.zero_le _) (mem_univ j)

theorem paramDim_eq_twice_cross {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d) :
    paramDim d r = ∑ j, ∑ k, if j ≠ k then r j * r k else 0 := by
  unfold paramDim
  have h1 : d ^ 2 = (∑ j, (r j) ^ 2) + ∑ j, ∑ k, if j ≠ k then r j * r k else 0 := by
    rw [← hsum, sq, sum_mul]
    simp_rw [mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have hsplit : ∑ k : Fin m, r j * r k =
        (∑ k : Fin m, if j = k then r j * r k else 0) +
        (∑ k : Fin m, if j ≠ k then r j * r k else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      by_cases hjk : j = k <;> simp [hjk]
    rw [hsplit]
    have hdiag : (∑ k : Fin m, if j = k then r j * r k else 0) = (r j) ^ 2 := by
      rw [sum_eq_single j]
      · simp [sq]
      · intro k _ hkj; simp [Ne.symm hkj]
      · simp
    rw [hdiag]
  omega

theorem paramDim_even {d m : ℕ} (r : Fin m → ℕ) (hsum : ∑ j, r j = d) :
    Even (paramDim d r) := by
  have h2 : ∑ j : Fin m, ∑ k : Fin m, (if j ≠ k then r j * r k else 0) =
      2 * ∑ j : Fin m, ∑ k : Fin m, (if j < k then r j * r k else 0) := by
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
  rw [paramDim_eq_twice_cross r hsum, h2]
  exact ⟨∑ j, ∑ k, if j < k then r j * r k else 0, two_mul _⟩

/-- Yoshida–Soeda–Murao binary rank-`k` exponent: `q = 2 k (d - k)`. -/
theorem paramDim_binary (d k : ℕ) (hk : k ≤ d) :
    paramDim d ![k, d - k] = 2 * k * (d - k) := by
  unfold paramDim
  simp [Fin.sum_univ_two]
  have h : d = k + (d - k) := (Nat.add_sub_cancel' hk).symm
  have hsq : d ^ 2 = k ^ 2 + (d - k) ^ 2 + 2 * k * (d - k) := by
    conv_lhs => rw [h]
    ring
  omega

/-- Pérez-García labelled rank-1 exponent: `q = d (d - 1)`. -/
theorem paramDim_rankOne (d : ℕ) :
    paramDim d (fun _ : Fin d => 1) = d * (d - 1) := by
  unfold paramDim
  simp only [one_pow, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  cases d with
  | zero => simp
  | succ n =>
    have h1 : n + 1 - 1 = n := by omega
    rw [h1]
    have h2 : (n + 1) ^ 2 = (n + 1) * n + (n + 1) := by ring
    omega

/-- Maximum of `k (d - k)` over `k ≤ d` is `d^2 / 4`. -/
theorem binary_exponent_le (d k : ℕ) (hk : k ≤ d) :
    k * (d - k) ≤ d ^ 2 / 4 := by
  have h : 4 * (k * (d - k)) ≤ d ^ 2 := by
    have hdiff : (k : ℤ) ^ 2 + ((d - k : ℕ) : ℤ) ^ 2 ≥ 2 * (k : ℤ) * ((d - k : ℕ) : ℤ) := by
      nlinarith [sq_nonneg ((k : ℤ) - ((d - k : ℕ) : ℤ))]
    have hsq : (d : ℤ) ^ 2 = (k : ℤ) ^ 2 + ((d - k : ℕ) : ℤ) ^ 2 +
        2 * (k : ℤ) * ((d - k : ℕ) : ℤ) := by
      have hd' : (d : ℤ) = (k : ℤ) + ((d - k : ℕ) : ℤ) := by omega
      rw [hd']; ring
    have h4 : 4 * ((k : ℤ) * ((d - k : ℕ) : ℤ)) ≤ (d : ℤ) ^ 2 := by linarith
    exact_mod_cast h4
  omega

theorem binary_exponent_attained (d : ℕ) :
    (d / 2) * (d - d / 2) = d ^ 2 / 4 := by
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m) / 2 = m := by omega
    have h2 : m + m - m = m := by omega
    have h3 : (m + m) ^ 2 / 4 = m * m := by
      have : (m + m) ^ 2 = 4 * (m * m) := by ring
      omega
    rw [h1, h2, h3]
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : 2 * m + 1 - m = m + 1 := by omega
    have h3 : (2 * m + 1) ^ 2 / 4 = m * (m + 1) := by
      have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
      omega
    rw [h1, h2, h3]

/-! ### Basic Matrix & Trace Properties -/

theorem isProjMeas_posSemidef {d m : ℕ} {r : Fin m → ℕ} {P : Fin m → Mat (Fin d)}
    (hP : IsProjMeas r P) (j : Fin m) : (P j).PosSemidef := by
  have hh := hP.1 j
  have hi := hP.2.1 j
  have heq : P j = (P j)ᴴ * P j := by rw [hh.eq, hi]
  rw [heq]
  exact posSemidef_conjTranspose_mul_self (P j)

theorem isProjMeas_isPOVM {d m : ℕ} {r : Fin m → ℕ} {P : Fin m → Mat (Fin d)}
    (hP : IsProjMeas r P) : IsPOVM P :=
  ⟨isProjMeas_posSemidef hP, hP.2.2.2.1⟩

/-- Trace identity for partial trace `inducedEffect`. -/
theorem trace_mul_kron {n p : Type*} [Fintype n] [Fintype p]
    (T : Mat (n × p)) (ρ : Mat n) (σ : Mat p) :
    (T * (ρ ⊗ₖ σ)).trace = (inducedEffect T σ * ρ).trace := by
  simp only [trace, diag_apply, mul_apply, inducedEffect, of_apply, kroneckerMap_apply]
  rw [Fintype.sum_prod_type]
  calc
    ∑ a : n, ∑ x : p, ∑ q : n × p, T (a, x) q * (ρ q.1 a * σ q.2 x)
      = ∑ a : n, ∑ x : p, ∑ b : n, ∑ y : p, T (a, x) (b, y) * (ρ b a * σ y x) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => Fintype.sum_prod_type _
    _ = ∑ a : n, ∑ b : n, (∑ x : p, ∑ y : p, T (a, x) (b, y) * σ y x) * ρ b a := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun y _ => ?_
        ring

/-- `inducedEffect` preserves positive semidefiniteness. -/
theorem inducedEffect_posSemidef {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    {T : Mat (n × p)} {σ : Mat p} (hT : T.PosSemidef) (hσ : σ.PosSemidef) :
    (inducedEffect T σ).PosSemidef := by
  classical
  -- Decompose σ = Bᴴ * B (actually σ = B * Bᴴ since PosSemidef)
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.nonneg
  rw [Matrix.star_eq_conjTranspose] at hB
  -- First show IsHermitian
  have hH : (inducedEffect T σ).IsHermitian := by
    ext a b
    simp only [conjTranspose_apply, inducedEffect, of_apply, star_sum, star_mul']
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    have hT' : star (T (b, y) (a, x)) = T (a, x) (b, y) := by
      have := congrFun (congrFun hT.isHermitian.eq (a, x)) (b, y)
      simpa [conjTranspose_apply] using this
    have hσ' : star (σ x y) = σ y x := by
      have := congrFun (congrFun hσ.isHermitian.eq y) x
      simpa [conjTranspose_apply] using this
    rw [hT', hσ', mul_comm]
  refine ⟨hH, fun v => ?_⟩
  -- Express vᴴ (inducedEffect T σ) v = ∑ k, w_kᴴ T w_k where w_k (a, x) = v a * star (B k x)
  have hexp : star v ⬝ᵥ (inducedEffect T σ).mulVec v =
      ∑ k : p, star (fun q : n × p => v q.1 * star (B k q.2)) ⬝ᵥ
        T.mulVec (fun q : n × p => v q.1 * star (B k q.2)) := by
    simp only [dotProduct, mulVec, inducedEffect, of_apply, Pi.star_apply, hB, mul_apply,
      conjTranspose_apply]
    have hL :
        ∑ a : n, star (v a) * ∑ b : n,
            (∑ x : p, ∑ y : p, T (a, x) (b, y) * ∑ k : p, star (B k y) * B k x) * v b =
        ∑ k : p, ∑ a : n, ∑ x : p, ∑ b : n, ∑ y : p,
            star (v a) * B k x * (T (a, x) (b, y) * (v b * star (B k y))) := by
      have step1 :
          ∑ a : n, star (v a) * ∑ b : n,
              (∑ x : p, ∑ y : p, T (a, x) (b, y) * ∑ k : p, star (B k y) * B k x) * v b =
          ∑ a : n, ∑ b : n, ∑ x : p, ∑ y : p, ∑ k : p,
              star (v a) * B k x * (T (a, x) (b, y) * (v b * star (B k y))) := by
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum, sum_mul, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        ring
      rw [step1]
      trans ∑ k : p, ∑ a : n, ∑ b : n, ∑ x : p, ∑ y : p,
          star (v a) * B k x * (T (a, x) (b, y) * (v b * star (B k y)))
      · conv_lhs =>
          arg 2; ext a; arg 2; ext b; arg 2; ext x
          rw [sum_comm]
        conv_lhs =>
          arg 2; ext a; arg 2; ext b
          rw [sum_comm]
        conv_lhs =>
          arg 2; ext a
          rw [sum_comm]
        rw [sum_comm]
      · refine sum_congr rfl fun k _ => sum_congr rfl fun a _ => ?_
        rw [sum_comm]
    rw [hL]
    refine sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [star_mul', star_star, mul_assoc, mul_left_comm, mul_comm]
  rw [hexp]
  exact Finset.sum_nonneg fun k _ => hT.2 _

theorem inducedEffect_sum {n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    {m : ℕ} {T : Fin m → Mat (n × p)} {σ : Mat p}
    (hT : ∑ j, T j = 1) (hσ : σ.trace = 1) :
    ∑ j, inducedEffect (T j) σ = 1 := by
  ext a b
  rw [Matrix.sum_apply]
  simp only [inducedEffect, of_apply]
  calc
    ∑ j : Fin m, ∑ x : p, ∑ y : p, T j (a, x) (b, y) * σ y x
      = ∑ x : p, ∑ y : p, (∑ j : Fin m, T j (a, x) (b, y)) * σ y x := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_mul]
    _ = ∑ x : p, ∑ y : p, (1 : Mat (n × p)) (a, x) (b, y) * σ y x := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        have h := congrFun (congrFun hT (a, x)) (b, y)
        rw [Matrix.sum_apply] at h
        rw [h]
    _ = (1 : Mat n) a b := by
        by_cases hab : a = b
        · subst hab
          simp only [one_apply_eq]
          calc
            ∑ x : p, ∑ y : p, (1 : Mat (n × p)) (a, x) (a, y) * σ y x
              = ∑ x : p, σ x x := by
                refine sum_congr rfl fun x _ => ?_
                rw [sum_eq_single x]
                · simp
                · intro y _ hyx; simp [hyx.symm]
                · simp
            _ = σ.trace := rfl
            _ = 1 := hσ
        · simp only [one_apply_ne hab]
          refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
          have hne : (a, x) ≠ (b, y) := fun h => hab (Prod.mk.inj h).1
          simp [one_apply_ne hne]

/-! ### Pure state projectors and operator norm for Hermitian matrices -/

/-- Rank-1 projector `|v⟩⟨v|` for a vector `v : n → ℂ`. -/
def ketBra {n : Type*} (v : n → ℂ) : Mat n :=
  Matrix.of fun i j => v i * star (v j)

theorem ketBra_posSemidef {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    (ketBra v).PosSemidef := by
  have hH : (ketBra v).IsHermitian := by
    ext i j; simp [ketBra, mul_comm]
  refine ⟨hH, fun x => ?_⟩
  have heq : star x ⬝ᵥ (ketBra v).mulVec x =
      star (∑ j, star (v j) * x j) * (∑ j, star (v j) * x j) := by
    simp only [dotProduct, mulVec, ketBra, of_apply, Pi.star_apply, star_sum, star_mul', star_star]
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [heq]
  exact star_mul_self_nonneg _

theorem ketBra_trace {n : Type*} [Fintype n] (v : n → ℂ) :
    (ketBra v).trace = ∑ i, star (v i) * v i := by
  simp only [trace, diag_apply, ketBra, of_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem ketBra_isState {n : Type*} [Fintype n] [DecidableEq n] {v : n → ℂ}
    (hv : ∑ i, star (v i) * v i = 1) : IsState (ketBra v) :=
  ⟨ketBra_posSemidef v, by rw [ketBra_trace, hv]⟩

theorem trace_mul_ketBra {n : Type*} [Fintype n] (A : Mat n) (v : n → ℂ) :
    (A * ketBra v).trace = star v ⬝ᵥ A.mulVec v := by
  simp only [trace, diag_apply, mul_apply, ketBra, of_apply, dotProduct, mulVec, Pi.star_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

/-- A Hermitian matrix whose expectation on every unit vector has absolute value `≤ δ`
satisfies `‖H *ᵥ v‖₂ ≤ δ * ‖v‖₂` (squared Euclidean norm form). -/
theorem hermitian_norm_sq_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : Mat n} (hH : H.IsHermitian) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ u : n → ℂ, (∑ i, star (u i) * u i = 1) →
      |(star u ⬝ᵥ H.mulVec u).re| ≤ δ)
    (v : n → ℂ) :
    ∑ i, ‖(H.mulVec v) i‖ ^ 2 ≤ δ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  -- Use the spectral theorem: H = U * D * Uᴴ
  let U : Mat n := hH.eigenvectorUnitary
  let lam : n → ℝ := hH.eigenvalues
  have hU_mul : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property)
  have hU_mul' : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property)
  have hspec : H = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  -- Every eigenvalue satisfies |lam k| ≤ δ
  have hlam : ∀ k : n, |lam k| ≤ δ := by
    intro k
    let u : n → ℂ := fun i => U i k
    have hu : ∑ i, star (u i) * u i = 1 := by
      have hkk := congrFun (congrFun hU_mul k) k
      simpa [u, mul_apply, conjTranspose_apply] using hkk
    have hval : star u ⬝ᵥ H.mulVec u = (lam k : ℂ) := by
      have hUu : Uᴴ.mulVec u = Pi.single k 1 := by
        ext j
        have hjk := congrFun (congrFun hU_mul j) k
        simp only [u, mulVec, dotProduct, mul_apply, conjTranspose_apply, one_apply] at hjk ⊢
        by_cases h : j = k
        · subst h; simpa using hjk
        · simp only [Pi.single_eq_of_ne h]
          simpa [h] using hjk
      have hHu : H.mulVec u = (lam k : ℂ) • u := by
        rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, hUu]
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, u]
        rw [sum_eq_single k]
        · rw [sum_eq_single k]
          · simp [mul_comm]
          · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
          · simp
        · intro j _ hjk
          have hz : ∑ x, diagonal (fun i => (lam i : ℂ)) j x * (Pi.single k (1 : ℂ) : n → ℂ) x = 0 := by
            rw [sum_eq_single k]
            · simp [diagonal_apply_ne _ hjk]
            · intro x _ hxk; simp [Pi.single_eq_of_ne hxk]
            · simp
          rw [hz, mul_zero]
        · simp
      rw [hHu, dotProduct_smul, smul_eq_mul]
      have hdot : star u ⬝ᵥ u = 1 := hu
      rw [hdot, mul_one]
    have hb := hbound u hu
    rw [hval, Complex.ofReal_re] at hb
    exact hb
  -- Unitary preserves Euclidean norm squared
  have hnorm_U : ∀ w : n → ℂ, ∑ i, ‖(U.mulVec w) i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
    intro w
    have h1 : ((∑ i, ‖(U.mulVec w) i‖ ^ 2 : ℝ) : ℂ) = star (U.mulVec w) ⬝ᵥ (U.mulVec w) := by
      push_cast
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    have h2 : ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
      push_cast
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
    have h3 : star (U.mulVec w) ⬝ᵥ (U.mulVec w) = star w ⬝ᵥ w := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU_mul, vecMul_one]
    exact Complex.ofReal_injective (by rw [h1, h3, ← h2])
  have hnorm_Uh : ∀ w : n → ℂ, ∑ i, ‖(Uᴴ.mulVec w) i‖ ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
    intro w
    have h := hnorm_U (Uᴴ.mulVec w)
    rw [mulVec_mulVec, hU_mul', one_mulVec] at h
    exact h.symm
  -- Compute in eigenbasis
  let w := Uᴴ.mulVec v
  have hHv : H.mulVec v = U.mulVec (fun k => (lam k : ℂ) * w k) := by
    rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 1
    ext k
    simp [w, mulVec_diagonal]
  rw [hHv, hnorm_U, ← hnorm_Uh v]
  calc
    ∑ k : n, ‖(lam k : ℂ) * w k‖ ^ 2
      = ∑ k : n, (lam k) ^ 2 * ‖w k‖ ^ 2 := by
        refine sum_congr rfl fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    _ ≤ ∑ k : n, δ ^ 2 * ‖w k‖ ^ 2 := by
        refine sum_le_sum fun k _ => ?_
        have hsq : (lam k) ^ 2 ≤ δ ^ 2 := by
          nlinarith [hlam k, abs_nonneg (lam k), sq_abs (lam k)]
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = δ ^ 2 * ∑ k : n, ‖w k‖ ^ 2 := by rw [← mul_sum]

/-- Singleton event bound: if TV distance `≤ δ` on all states, then every outcome effect `E j`
is within `δ` of `P j` in expectation on every unit vector (and hence in operator norm). -/
theorem effect_expectation_close {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {E P : Fin m → Mat n} {δ : ℝ}
    (hE : ∑ j, E j = 1) (hP : ∑ j, P j = 1)
    (htv : ∀ ρ : Mat n, IsState ρ →
      tvDist (fun j => (E j * ρ).trace.re) (fun j => (P j * ρ).trace.re) ≤ δ)
    (j : Fin m) (u : n → ℂ) (hu : ∑ i, star (u i) * u i = 1) :
    |(star u ⬝ᵥ (E j - P j).mulVec u).re| ≤ δ := by
  let ρ := ketBra u
  have hρ : IsState ρ := ketBra_isState hu
  have h1 := htv ρ hρ
  unfold tvDist at h1
  -- For any real vector x with ∑ x = 0, |x j| ≤ (1/2) * ∑ k |x k|
  let x : Fin m → ℝ := fun k => (E k * ρ).trace.re - (P k * ρ).trace.re
  have hxsum : ∑ k, x k = 0 := by
    simp only [x, sum_sub_distrib, ← Complex.re_sum, ← trace_sum, ← sum_mul, hE, hP, one_mul,
      sub_self]
  have hsingle : |x j| ≤ (1 / 2) * ∑ k, |x k| := by
    have hrest : x j = -(∑ k ∈ univ.erase j, x k) := by
      have := add_sum_erase univ x (mem_univ j)
      linarith
    have h1' : |x j| ≤ ∑ k ∈ univ.erase j, |x k| := by
      rw [hrest, abs_neg]
      exact abs_sum_le_sum_abs _ _
    have htot : ∑ k, |x k| = |x j| + ∑ k ∈ univ.erase j, |x k| :=
      (add_sum_erase univ (fun k => |x k|) (mem_univ j)).symm
    linarith
  have hxj : x j = (star u ⬝ᵥ (E j - P j).mulVec u).re := by
    simp only [x, ρ, ← trace_mul_ketBra, sub_mul, trace_sub, Complex.sub_re]
  rw [← hxj]
  exact hsingle.trans h1

/-- Operator-norm error `‖(E j - P j) v‖₂ ≤ δ ‖v‖₂` directly from worst-case TV error `≤ δ`. -/
theorem effect_op_close {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    {E P : Fin m → Mat n} {δ : ℝ} (hδ : 0 ≤ δ)
    (hEH : ∀ j, (E j).IsHermitian) (hPH : ∀ j, (P j).IsHermitian)
    (hE : ∑ j, E j = 1) (hP : ∑ j, P j = 1)
    (htv : ∀ ρ : Mat n, IsState ρ →
      tvDist (fun j => (E j * ρ).trace.re) (fun j => (P j * ρ).trace.re) ≤ δ)
    (j : Fin m) (v : n → ℂ) :
    ∑ i, ‖((E j - P j).mulVec v) i‖ ^ 2 ≤ δ ^ 2 * ∑ i, ‖v i‖ ^ 2 := by
  refine hermitian_norm_sq_le ((hEH j).sub (hPH j)) hδ ?_ v
  exact effect_expectation_close hE hP htv j

end ProgMeas
