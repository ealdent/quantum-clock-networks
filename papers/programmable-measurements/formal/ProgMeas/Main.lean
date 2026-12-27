import ProgMeas.UpperBound

/-!
# Programmable Quantum Measurements — Flagship Theorems & Axiom Audit

Self-contained Lean 4.24.0 formalization of `studies/frontiers/PROGRAMMING.md`:

1. `projective_scaling`: Universal programming of rank-`(r_1, ..., r_m)` projective measurements
   requires and achieves program dimension `D = Θ(δ^{-q/2})` where `q = d² - ∑ r_j²`.
2. `yoshida_soeda_murao_conjecture`: Proves the fixed-dimension scaling conjectured by Yoshida, Soeda, and Murao
   (arXiv:2401.10137, pp. 29–30) for binary rank-`k` projective measurements: `D = Θ(δ^{-k(d-k)})`.
3. `perez_garcia_projective`: Determines the exact exponent `d(d-1)/2` for complete rank-1
   projective measurements (Pérez-García 2006, quant-ph/0602084): `D = Θ(δ^{-d(d-1)/2})`.
4. `binary_povm_scaling`: Exact program-dimension scaling `D = Θ(δ^{-⌊d²/4⌋})` for the class of
   all binary POVMs on `ℂ^d`.
5. `projective_scaling_classical` and `binary_povm_scaling_classical`: the same two-sided
   statements with the upper bounds attained by classical program states (diagonal in the
   computational basis of the program register), while the lower bounds allow arbitrary
   quantum program states.
-/

noncomputable section
open Finset

namespace ProgMeas

/-- **General Rank-`(r₁, …, rₘ)` Projective Measurements**:
exact matching lower and upper bounds `D = Θ(δ^{-q/2})` where `q = d² - ∑ r_j²`. -/
theorem projective_scaling {d m : ℕ} [NeZero m] (r : Fin m → ℕ)
    (hsum : ∑ j, r j = d) :
    ∃ (c C δ₀ : ℝ), 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ (D : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₀ → IsUniversalProgram d D r δ →
        c ≤ (D : ℝ) * (Real.sqrt δ) ^ paramDim d r) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) * (Real.sqrt δ) ^ paramDim d r ≤ C ∧
          IsUniversalProgram d D r δ) := by
  obtain ⟨c, δ₀, hc, hδ₀, hlb⟩ := universal_lower_bound r hsum
  obtain ⟨C, hC, hub⟩ := universal_upper_bound r hsum
  refine ⟨c, C, min δ₀ 1, hc, hC, lt_min hδ₀ zero_lt_one, min_le_right _ _, ?_, hub⟩
  intro D δ hδ0 hδle huniv
  exact hlb D δ hδ0 (hδle.trans (min_le_left _ _)) huniv

/-- **Fixed-dimension scaling in Yoshida–Soeda–Murao (arXiv:2401.10137v3, pp. 29–30)**:
universal programming of binary rank-`k` projective measurements on `ℂ^d` (`0 < k < d`)
has `D = Θ(δ^{-k(d-k)})` for fixed d and k. The leading constant remains open. -/
theorem yoshida_soeda_murao_conjecture {d k : ℕ} (_hk0 : 0 < k) (hkd : k < d) :
    ∃ (c C δ₀ : ℝ), 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ (D : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₀ → IsUniversalProgram d D ![k, d - k] δ →
        c ≤ (D : ℝ) * δ ^ (k * (d - k))) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) * δ ^ (k * (d - k)) ≤ C ∧
          IsUniversalProgram d D ![k, d - k] δ) := by
  have hsum : ∑ j : Fin 2, (![k, d - k] : Fin 2 → ℕ) j = d := by
    rw [Fin.sum_univ_two]; simp; omega
  have hq_eq : paramDim d ![k, d - k] = 2 * (k * (d - k)) := by
    rw [paramDim_binary d k hkd.le, mul_assoc]
  obtain ⟨c, C, δ₀, hc, hC, hδ₀, hδ1, hlb, hub⟩ := projective_scaling ![k, d - k] hsum
  refine ⟨c, C, δ₀, hc, hC, hδ₀, hδ1, ?_, ?_⟩
  · intro D δ hδ0 hδle huniv
    have h := hlb D δ hδ0 hδle huniv
    rwa [hq_eq, pow_mul, Real.sq_sqrt hδ0.le] at h
  · intro δ hδ0 hδle
    obtain ⟨D, hD1, hDle, huniv⟩ := hub δ hδ0 hδle
    refine ⟨D, hD1, ?_, huniv⟩
    rwa [hq_eq, pow_mul, Real.sq_sqrt hδ0.le] at hDle

/-- **Pérez-García (2006, quant-ph/0602084) Complete Projective Measurements**:
universal programming of rank-1 complete projective measurements on `ℂ^d` (`d ≥ 2`)
has exact program-dimension scaling `D = Θ(δ^{-d(d-1)/2})`. -/
theorem perez_garcia_projective {d : ℕ} (hd : 2 ≤ d) :
    ∃ (c C δ₀ : ℝ), 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ (D : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₀ → IsUniversalProgram d D (fun _ : Fin d => 1) δ →
        c ≤ (D : ℝ) * δ ^ (d * (d - 1) / 2)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) * δ ^ (d * (d - 1) / 2) ≤ C ∧
          IsUniversalProgram d D (fun _ : Fin d => 1) δ) := by
  haveI : NeZero d := ⟨by omega⟩
  have hsum : ∑ _j : Fin d, (1 : ℕ) = d := by simp
  have hq_eq : paramDim d (fun _ : Fin d => 1) = 2 * (d * (d - 1) / 2) := by
    rw [paramDim_rankOne d]
    have heven : Even (d * (d - 1)) := by
      rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
    obtain ⟨t, ht⟩ := heven; omega
  obtain ⟨c, C, δ₀, hc, hC, hδ₀, hδ1, hlb, hub⟩ :=
    projective_scaling (fun _ : Fin d => 1) hsum
  refine ⟨c, C, δ₀, hc, hC, hδ₀, hδ1, ?_, ?_⟩
  · intro D δ hδ0 hδle huniv
    have h := hlb D δ hδ0 hδle huniv
    rwa [hq_eq, pow_mul, Real.sq_sqrt hδ0.le] at h
  · intro δ hδ0 hδle
    obtain ⟨D, hD1, hDle, huniv⟩ := hub δ hδ0 hδle
    refine ⟨D, hD1, ?_, huniv⟩
    rwa [hq_eq, pow_mul, Real.sq_sqrt hδ0.le] at hDle

/-- **All Binary POVMs**:
universal programming of all binary POVMs on `ℂ^d` (`d ≥ 2`) has exact program-dimension
scaling `D = Θ(δ^{-⌊d²/4⌋})`. -/
theorem binary_povm_scaling {d : ℕ} (hd : 2 ≤ d) :
    ∃ (c C δ₀ : ℝ), 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ (D : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₀ → IsUniversalBinaryPOVM d D δ →
        c ≤ (D : ℝ) * δ ^ (d ^ 2 / 4)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) * δ ^ (d ^ 2 / 4) ≤ C ∧
          IsUniversalBinaryPOVM d D δ) := by
  obtain ⟨c, δ₀, hc, hδ₀, hlb⟩ := binary_povm_lower_bound d hd
  obtain ⟨C, hC, hub⟩ := binary_povm_upper_bound d
  refine ⟨c, C, min δ₀ 1, hc, hC, lt_min hδ₀ zero_lt_one, min_le_right _ _, ?_, hub⟩
  intro D δ hδ0 hδle huniv
  exact hlb D δ hδ0 (hδle.trans (min_le_left _ _)) huniv

/-- **Classical programs suffice for projective measurements**:
the lower bound of `projective_scaling` holds for arbitrary quantum program states, and the
matching upper bound is attained by a detector all of whose program states are classical
(diagonal in the computational basis of the program register). -/
theorem projective_scaling_classical {d m : ℕ} [NeZero m] (r : Fin m → ℕ)
    (hsum : ∑ j, r j = d) :
    ∃ (c C δ₀ : ℝ), 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ (D : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₀ → IsUniversalProgram d D r δ →
        c ≤ (D : ℝ) * (Real.sqrt δ) ^ paramDim d r) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) * (Real.sqrt δ) ^ paramDim d r ≤ C ∧
          IsUniversalClassicalProgram d D r δ) := by
  obtain ⟨c, δ₀, hc, hδ₀, hlb⟩ := universal_lower_bound r hsum
  obtain ⟨C, hC, hub⟩ := universal_classical_upper_bound r hsum
  refine ⟨c, C, min δ₀ 1, hc, hC, lt_min hδ₀ zero_lt_one, min_le_right _ _, ?_, hub⟩
  intro D δ hδ0 hδle huniv
  exact hlb D δ hδ0 (hδle.trans (min_le_left _ _)) huniv

/-- **Classical programs suffice for all binary POVMs**:
the lower bound of `binary_povm_scaling` holds for arbitrary quantum program states, and the
matching upper bound is attained by a detector all of whose program states are classical. -/
theorem binary_povm_scaling_classical {d : ℕ} (hd : 2 ≤ d) :
    ∃ (c C δ₀ : ℝ), 0 < c ∧ 0 < C ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      (∀ (D : ℕ) (δ : ℝ), 0 < δ → δ ≤ δ₀ → IsUniversalBinaryPOVM d D δ →
        c ≤ (D : ℝ) * δ ^ (d ^ 2 / 4)) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        ∃ D : ℕ, 1 ≤ D ∧ (D : ℝ) * δ ^ (d ^ 2 / 4) ≤ C ∧
          IsUniversalClassicalBinaryPOVM d D δ) := by
  obtain ⟨c, δ₀, hc, hδ₀, hlb⟩ := binary_povm_lower_bound d hd
  obtain ⟨C, hC, hub⟩ := binary_povm_classical_upper_bound d
  refine ⟨c, C, min δ₀ 1, hc, hC, lt_min hδ₀ zero_lt_one, min_le_right _ _, ?_, hub⟩
  intro D δ hδ0 hδle huniv
  exact hlb D δ hδ0 (hδle.trans (min_le_left _ _)) huniv


end ProgMeas
