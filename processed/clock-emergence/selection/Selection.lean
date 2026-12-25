import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-!
Labels carry no chronological structure. The two rounding theorems take, respectively,
a numerical joint-error witness and two separated families of response vectors.
See README.md for the physical reduction to these inputs.
-/

noncomputable section
open Finset Matrix
namespace ClockSelection

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem fill (u : ℝ) (v : I → ℝ) (hu : 0 ≤ u) (h : u ≤ ∑ i, v i) :
    (∑ i, u * v i / (∑ k, v k)) = u := by
  rw [← sum_div, ← mul_sum]
  by_cases e : (∑ i, v i) = 0
  · have : u = 0 := le_antisymm (h.trans e.le) hu
    simp [this]
  exact mul_div_cancel_right₀ _ e

private theorem complete (b : I → I → ℝ) (pos : ∀ i j, 0 ≤ b i j)
    (row : ∀ i, ∑ j, b i j ≤ 1) (col : ∀ j, ∑ i, b i j ≤ 1) :
    ∃ D ∈ doublyStochastic ℝ I, ∀ i j, b i j ≤ D i j := by
  let r i := 1 - ∑ j, b i j
  let s j := 1 - ∑ i, b i j
  have hr i : 0 ≤ r i := sub_nonneg.mpr (row i)
  have hs j : 0 ≤ s j := sub_nonneg.mpr (col j)
  have eq : (∑ i, r i) = ∑ j, s j := by
    dsimp [r, s]
    rw [sum_sub_distrib, sum_sub_distrib, sum_comm (f := b)]
  let D : Matrix I I ℝ := of fun i j => b i j + r i * s j / (∑ k, s k)
  have dom i j : b i j ≤ D i j := by
    exact le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (hr i) (hs j)) (sum_nonneg fun k _ => hs k))
  refine ⟨D, mem_doublyStochastic_iff_sum.mpr
    ⟨fun i j => (pos i j).trans (dom i j), ?_, ?_⟩, dom⟩
  · intro i
    have h : r i ≤ (∑ j, s j) := eq ▸ single_le_sum (f := r) (fun k _ => hr k) (mem_univ i)
    simp only [D, of_apply, sum_add_distrib, fill _ _ (hr i) h]
    exact add_sub_cancel _ _
  · intro j
    have h : s j ≤ (∑ i, r i) := eq.symm ▸ single_le_sum (f := s) (fun k _ => hs k) (mem_univ j)
    simp only [D, of_apply, sum_add_distrib, ← eq, mul_comm _ (s j), fill _ _ (hs j) h]
    exact add_sub_cancel _ _

def score (w : I → I → ℝ) (σ : Equiv.Perm I) : ℝ := ∑ i, w i (σ i)
def mass (w : I → I → ℝ) : ℝ := ∑ i, ∑ j, w i j

private theorem round_DS (w : I → I → ℝ) {D : Matrix I I ℝ} (hD : D ∈ doublyStochastic ℝ I) :
    ∃ σ : Equiv.Perm I, (∑ i, ∑ j, w i j * D i j) ≤ score w σ := by
  obtain ⟨v, hv, hv1, hvD⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  obtain ⟨σ, _, hσ⟩ := exists_max_image univ (score w) univ_nonempty
  refine ⟨σ, ?_⟩
  have line (i : I) : ∑ j, w i j * D i j = ∑ π, v π * w i (π i) := by
    rw [← hvD]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun π _ => ?_
    simp [Equiv.toPEquiv_apply, mul_comm]
  simp_rw [line]
  rw [sum_comm]
  calc
    _ = ∑ π, v π * score w π := by simp only [score, mul_sum]
    _ ≤ ∑ π, v π * score w σ :=
      sum_le_sum fun π h => mul_le_mul_of_nonneg_left (hσ π h) (hv π)
    _ = _ := by rw [← sum_mul, hv1, one_mul]

omit [DecidableEq I] in
private theorem cap (c : I → ℝ) (h : ∀ s : Finset I, ∑ i ∈ s, (1 - c i) ≤ 1) :
    (∑ i, max 0 (1 - c i)) ≤ 1 := by
  refine le_trans ?_ (h (univ.filter (fun i => 0 < 1 - c i)))
  rw [sum_filter]
  exact sum_le_sum fun i _ => by
    split
    · rename_i h
      exact (max_eq_right h.le).le
    · rename_i h
      exact (max_eq_left (le_of_not_gt h)).le

theorem rounding (w c : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (row : ∀ i (s : Finset I), ∑ j ∈ s, (1 - c i j) ≤ 1)
    (col : ∀ j (s : Finset I), ∑ i ∈ s, (1 - c i j) ≤ 1) :
    ∃ σ : Equiv.Perm I, mass w - score w σ ≤ ∑ i, ∑ j, w i j * c i j := by
  obtain ⟨D, hD, dom⟩ := complete (fun i j => max 0 (1 - c i j)) (fun _ _ => le_max_left _ _)
    (fun i => cap _ (row i)) (fun j => cap _ (col j))
  obtain ⟨σ, hσ⟩ := round_DS w hD
  have low : mass w - (∑ i, ∑ j, w i j * c i j) ≤ ∑ i, ∑ j, w i j * D i j := by
    unfold mass
    simp only [← sum_sub_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    simpa only [mul_sub, mul_one] using
      mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) (dom i j)) (hw i j)
  exact ⟨σ, sub_le_comm.mp (low.trans hσ)⟩

def K : ℝ := 1 + Real.sqrt 2 / 2

private theorem parabola (x : ℝ) :
    1 - K * (1 - x) ≤ ((1 + Real.sqrt 2) / 2) * x ^ 2 - (Real.sqrt 2 - 1) / 4 := by
  have sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h := mul_nonneg (show 0 ≤ 1 + Real.sqrt 2 by positivity) (sq_nonneg (x - Real.sqrt 2/2))
  unfold K
  linarith [congrArg (fun z : ℝ => z * x) sq, congrArg (fun z : ℝ => z * Real.sqrt 2) sq]

omit [DecidableEq I] in
theorem overlap_cap (c : I → ℝ) (h : (∑ i, (c i)^2) ≤ 1) (s : Finset I) :
    ∑ i ∈ s, (1 - K * (1 - c i)) ≤ 1 := by
  have hs : ∑ i ∈ s, (c i)^2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => sq_nonneg _)).trans h
  rcases lt_trichotomy s.card 1 with h0 | h1 | h2
  · have q : s = ∅ := card_eq_zero.mp (by omega)
    simp [q]
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
    simp only [sum_singleton] at *
    have hi : 0 ≤ 1 - c i := by nlinarith [sq_nonneg (c i - 1)]
    exact sub_le_self _ (mul_nonneg (by unfold K; positivity) hi)
  have hcard : (2 : ℝ) ≤ s.card := by exact_mod_cast h2
  have hsqrt : 0 ≤ Real.sqrt 2 - 1 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  refine le_trans (sum_le_sum (s := s) (fun i _ => parabola (c i))) ?_
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 + Real.sqrt 2 by positivity),
    mul_le_mul_of_nonneg_right hcard hsqrt]

theorem rank_one_rounding (w c : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (row : ∀ i, ∑ j, c i j ^ 2 ≤ 1) (col : ∀ j, ∑ i, c i j ^ 2 ≤ 1)
    (δ : ℝ) (h : ∑ i, ∑ j, w i j * (1 - c i j) ≤ δ) :
    ∃ σ : Equiv.Perm I, mass w - score w σ ≤ K * δ := by
  obtain ⟨σ, hs⟩ := rounding w (fun i j => K * (1 - c i j)) hw
    (fun i => overlap_cap _ (row i)) (fun j => overlap_cap _ (col j))
  refine ⟨σ, hs.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h
    (show 0 ≤ K by unfold K; positivity)))⟩
  simp only [mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by exact (mul_left_comm _ _ _).le

section Profiles
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
omit [Fintype I] [DecidableEq I] in
theorem simplex (v : I → H) (s : Finset I)
    (sep : ∀ i j, i ≠ j → 1 ≤ ‖v i - v j‖ ^ 2) :
    ∑ i ∈ s, (1 - 2 * ‖v i‖ ^ 2) ≤ 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp
  have n : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr h
  have lo : (s.card : ℝ) * (s.card - 1 : ℝ) ≤ ∑ i ∈ s, ∑ j ∈ s, ‖v i - v j‖ ^ 2 := by
    calc
      _ = ∑ i ∈ s, ((s.card : ℝ) - 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        calc
          _ = ∑ j ∈ s, (1 - if i = j then 1 else 0 : ℝ) := by
            rw [sum_sub_distrib, sum_ite_eq, if_pos hi, sum_const, nsmul_eq_mul, mul_one]
          _ ≤ _ := by
            refine sum_le_sum fun j _ => ?_
            by_cases hij : i = j
            · simp [hij]
            · simpa [hij] using sep i j hij
  have identity : ∑ i ∈ s, ∑ j ∈ s, ‖v i - v j‖ ^ 2 =
      2 * s.card * (∑ i ∈ s, ‖v i‖ ^ 2) - 2 * ‖∑ i ∈ s, v i‖ ^ 2 := by
    simp only [norm_sub_sq_real, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
    ring
  rw [identity] at lo
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  apply le_of_mul_le_mul_left _ n
  nlinarith [sq_nonneg ‖∑ i ∈ s, v i‖]

/-- Scale both profile families so the minimum within-family distance is at least one. -/
theorem profile_rounding (w : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (r t : I → H) (hr : ∀ i j, i ≠ j → 1 ≤ ‖r i - r j‖ ^ 2)
    (ht : ∀ i j, i ≠ j → 1 ≤ ‖t i - t j‖ ^ 2) :
    ∃ σ : Equiv.Perm I, mass w - score w σ ≤ 2 * ∑ i, ∑ j, w i j * ‖r i - t j‖ ^ 2 := by
  have row (i : I) (s : Finset I) : ∑ j ∈ s, (1 - 2 * ‖r i - t j‖ ^ 2) ≤ 1 := by
    simp_rw [norm_sub_rev (r i)]
    apply simplex (fun j => t j - r i)
    simpa only [sub_sub_sub_cancel_right] using ht
  have col (j : I) (s : Finset I) : ∑ i ∈ s, (1 - 2 * ‖r i - t j‖ ^ 2) ≤ 1 := by
    apply simplex (fun i => r i - t j)
    simpa only [sub_sub_sub_cancel_right] using hr
  obtain ⟨σ, hs⟩ := rounding w (fun i j => 2 * ‖r i - t j‖ ^ 2) hw row col
  refine ⟨σ, hs.trans ?_⟩
  simp only [mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by exact (mul_left_comm _ _ _).le
end Profiles


section Readouts
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : Type*} [Fintype A]

/-- Two rank-one outcomes tested on the same unnormalized quantum branch. -/
theorem two_outcomes (p q x : E) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖inner ℂ p x‖^2 + ‖inner ℂ q x‖^2 ≤ (1 + ‖inner ℂ p q‖) * ‖x‖^2 := by
  let a := inner ℂ p x
  let b := inner ℂ q x
  let z := a • p + b • q
  let S := ‖a‖^2 + ‖b‖^2
  change S ≤ _
  have id : inner ℂ z x = (S : ℂ) := by
    dsimp [z, S, a, b]
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_mul,
      RCLike.conj_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
    rfl
  have hS : S ≤ ‖z‖ * ‖x‖ := by
    have h := (Complex.re_le_norm (inner ℂ z x)).trans (norm_inner_le_norm _ _)
    rwa [id, Complex.ofReal_re] at h
  have hZ : ‖z‖^2 ≤ (1 + ‖inner ℂ p q‖) * S := by
    have h := RCLike.re_le_norm (inner ℂ (a • p) (b • q))
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj] at h
    dsimp [z, S]
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, hp, hq, mul_one, mul_one,
      inner_smul_left, inner_smul_right]
    linarith [mul_nonneg (norm_nonneg (inner ℂ p q)) (sq_nonneg (‖a‖ - ‖b‖))]
  have h0 : 0 ≤ S := by unfold S; positivity
  rcases eq_or_lt_of_le h0 with eq | pos
  · rw [← eq]
    positivity
  apply le_of_mul_le_mul_left _ pos
  have h := pow_le_pow_left₀ h0 hS 2
  rw [mul_pow] at h
  linarith [mul_le_mul_of_nonneg_right hZ (sq_nonneg ‖x‖)]

def reports (x : I → I → A → E) (i j : I) : ℝ := ∑ a, ‖x i j a‖ ^ 2

def miss (P Q : OrthonormalBasis I ℂ E) (x : I → I → A → E) : ℝ :=
  ∑ i, ∑ j, ∑ a, ((‖x i j a‖ ^ 2 - ‖inner ℂ (P i) (x i j a)‖ ^ 2) +
                    (‖x i j a‖ ^ 2 - ‖inner ℂ (Q j) (x i j a)‖ ^ 2))

/-- The labels i and j are the *reports* on two disjoint fragments. The x i j a
    can be any subnormalized pure-state decomposition of the corresponding clock blocks. -/
theorem record_matching (P Q : OrthonormalBasis I ℂ E) (x : I → I → A → E) :
    ∃ σ : Equiv.Perm I, mass (reports x) - score (reports x) σ ≤ K * miss P Q x := by
  refine rank_one_rounding (reports x) (fun i j => ‖inner ℂ (P i) (Q j)‖)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ?_ ?_ _ ?_
  · intro i
    simp_rw [← inner_conj_symm (P i) (Q _), RCLike.norm_conj]
    rw [Q.sum_sq_norm_inner_right, P.norm_eq_one, one_pow]
  · intro j
    rw [P.sum_sq_norm_inner_right, Q.norm_eq_one, one_pow]
  · unfold miss reports
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [sum_mul]
    exact sum_le_sum fun a _ => by
      linarith [two_outcomes (P i) (Q j) (x i j a) (P.norm_eq_one i) (Q.norm_eq_one j)]

end Readouts

#print axioms rounding
#print axioms rank_one_rounding
#print axioms two_outcomes
#print axioms record_matching
#print axioms profile_rounding

end ClockSelection
