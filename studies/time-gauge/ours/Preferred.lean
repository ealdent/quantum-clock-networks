import Unasked

/- **Which of the many possible hands of a clock is the right one.** A clock has several steps, one for each pair of its levels that differ by the rate. A hand is a sum of these steps, and each step can be given a number of size one of its own. For a single clock all these hands are equally good. In a crowd they are not: what the crowd shows fixes the number of every step that takes part, and a rival choice agrees less by an amount that is given exactly. No time and no law of change is used on this page. -/
namespace Preferred
open scoped InnerProductSpace ComplexConjugate
open Accord Unasked

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι] {α : Type*} [Fintype α]

omit [Fintype ι] in
/-- **For one clock every choice is as good.** If the steps `b i k` of clock `i` take the state to orthogonal states, as steps between different levels do, then all hands of this clock with numbers of size one do equally much to the state. -/
theorem alone (b : ι → α → V →L[ℂ] V) (Ψ : V) (i : ι) (orth : ∀ k l, k ≠ l → ⟪b i k Ψ, b i l Ψ⟫_ℂ = 0) (g : ι → α → ℂ) (hg : ∀ k, ‖g i k‖ = 1) :
    ‖mix b g i Ψ‖ ^ 2 = ∑ k, ‖b i k Ψ‖ ^ 2 := by
  have e : ⟪mix b g i Ψ, mix b g i Ψ⟫_ℂ = ∑ k, ((‖b i k Ψ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [mix, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← mul_assoc, Complex.conj_mul', hg]
      push_cast
      simp
    · intro l _ hl
      rw [inner_smul_left, inner_smul_right, orth k l hl.symm]
      simp
    · exact fun h => absurd (Finset.mem_univ k) h
  have h := congrArg Complex.re e
  rw [← Complex.ofReal_sum, Complex.ofReal_re] at h
  rw [← h]
  exact (@inner_self_eq_norm_sq ℂ V _ _ _ _).symm

/-- The numbers `g` fit what their own hands show: every step of every clock is turned so that it agrees with the average hand as well as it can. -/
def Fits (b : ι → α → V →L[ℂ] V) (g : ι → α → ℂ) (Ψ : V) : Prop := ∀ i k, g i k * ⟪mean (mix b g) Ψ, b i k Ψ⟫_ℂ = ‖⟪mean (mix b g) Ψ, b i k Ψ⟫_ℂ‖

/-- How much step `k` of clock `i` takes part in what the hands with the numbers `g` show. -/
noncomputable def part (b : ι → α → V →L[ℂ] V) (g : ι → α → ℂ) (Ψ : V) (i : ι) (k : α) : ℝ := ‖⟪mean (mix b g) Ψ, b i k Ψ⟫_ℂ‖

theorem unit_of {g z : ℂ} (h : g * z = ‖z‖) (hz : z ≠ 0) : ‖g‖ = 1 := by
  have := congrArg norm h
  rw [norm_mul, Complex.norm_real, norm_norm] at this
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hz) (by rw [this, one_mul])

theorem term {g₀ z g : ℂ} (h : g₀ * z = ‖z‖) (hg : ‖g‖ = 1) : (g * conj g₀ * ‖z‖).re = ‖z‖ - ‖z‖ / 2 * ‖g - g₀‖ ^ 2 := by
  rcases eq_or_ne z 0 with e | e
  · simp [e]
  have u := unit_of h e
  have n : ‖g - g₀‖ ^ 2 = 2 - 2 * (g * conj g₀).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm, hg, u]
    ring
  rw [Complex.re_mul_ofReal, n]
  ring

theorem back {g₀ z : ℂ} (h : g₀ * z = ‖z‖) : z = conj g₀ * ‖z‖ := by
  rcases eq_or_ne z 0 with e | e
  · simp [e]
  have u := unit_of h e
  have uu : conj g₀ * g₀ = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, u]; simp
  rw [← h, ← mul_assoc, uu, one_mul]

/-- What the best hands and any rival hands have in common, written with the numbers of the steps. -/
theorem cross (b : ι → α → V →L[ℂ] V) (g₀ g : ι → α → ℂ) (Ψ : V) (fit : Fits b g₀ Ψ) :
    ⟪mean (mix b g₀) Ψ, mean (mix b g) Ψ⟫_ℂ = (Fintype.card ι : ℂ)⁻¹ * ∑ i, ∑ k, g i k * conj (g₀ i k) * (part b g₀ Ψ i k : ℂ) := by
  rw [← shown_eq, shown]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mix, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [back (fit i k)]
  rw [part, mul_assoc]

/-- **How much a rival choice has in common with the best one.** Let the numbers `g₀` fit what their hands show, and let `g` be any other numbers of size one. Then what the two choices show has in common the agreement of the first, less half the average over the clocks of the squared distances of the numbers, each step weighted with how much it takes part. -/
theorem overlap (b : ι → α → V →L[ℂ] V) (g₀ g : ι → α → ℂ) (Ψ : V) (fit : Fits b g₀ Ψ) (hg : ∀ i k, ‖g i k‖ = 1) :
    (⟪mean (mix b g₀) Ψ, mean (mix b g) Ψ⟫_ℂ).re = accord (mix b g₀) Ψ - (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ k, part b g₀ Ψ i k / 2 * ‖g i k - g₀ i k‖ ^ 2 := by
  have inv : ((Fintype.card ι : ℂ)⁻¹) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have own : accord (mix b g₀) Ψ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ k, part b g₀ Ψ i k := by
    have c := congrArg Complex.re (cross b g₀ g₀ Ψ fit)
    rw [inner_self_eq_norm_sq_to_K, inv, Complex.re_ofReal_mul, Complex.re_sum] at c
    have c' : ‖mean (mix b g₀) Ψ‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (∑ k, g₀ i k * conj (g₀ i k) * (part b g₀ Ψ i k : ℂ)).re := by
      rw [← c]
      norm_cast
    rw [← mean_sq, c']
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases eq_or_ne ⟪mean (mix b g₀) Ψ, b i k Ψ⟫_ℂ 0 with e | e
    · simp [part, e]
    · have u := unit_of (fit i k) e
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, u]
      simp
  have c := congrArg Complex.re (cross b g₀ g Ψ fit)
  rw [inv, Complex.re_ofReal_mul, Complex.re_sum] at c
  rw [c, own, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => term (fit i k) (hg i k)

/-- **A rival choice of hands is worse by the distance of its numbers, unless it shows something else.** Let the numbers `g₀` fit what their hands show, and let `g` be any other numbers of size one. The pairs of the rival hands agree as the pairs of the first hands do, less the average over the clocks of the squared distances of the numbers, each step weighted with how much it takes part, plus the squared distance of what the two choices show. -/
theorem rival (b : ι → α → V →L[ℂ] V) (g₀ g : ι → α → ℂ) (Ψ : V) (fit : Fits b g₀ Ψ) (hg : ∀ i k, ‖g i k‖ = 1) :
    accord (mix b g) Ψ = accord (mix b g₀) Ψ - (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ k, part b g₀ Ψ i k * ‖g i k - g₀ i k‖ ^ 2 + ‖mean (mix b g) Ψ - mean (mix b g₀) Ψ‖ ^ 2 := by
  have o := overlap b g₀ g Ψ fit hg
  have e := @norm_sub_sq ℂ V _ _ _ (mean (mix b g) Ψ) (mean (mix b g₀) Ψ)
  have s : RCLike.re ⟪mean (mix b g) Ψ, mean (mix b g₀) Ψ⟫_ℂ = (⟪mean (mix b g₀) Ψ, mean (mix b g) Ψ⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [s, o, mean_sq, mean_sq] at e
  have t : ∑ i, ∑ k, part b g₀ Ψ i k / 2 * ‖g i k - g₀ i k‖ ^ 2 = (∑ i, ∑ k, part b g₀ Ψ i k * ‖g i k - g₀ i k‖ ^ 2) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [t] at e
  rw [e]
  ring

/-- **If a rival shows the same, it is the same.** Let the numbers `g₀` fit what their hands show. If other numbers of size one give hands that show the same, up to one number `s` for all clocks, then they are `s` times the first numbers on every step that takes part. So what a crowd shows leaves only one zero point free, for all clocks together. -/
theorem unique (b : ι → α → V →L[ℂ] V) (g₀ g : ι → α → ℂ) (Ψ : V) (fit : Fits b g₀ Ψ) (hg : ∀ i k, ‖g i k‖ = 1) {s : ℂ} (hs : ‖s‖ = 1)
    (same : mean (mix b g) Ψ = s • mean (mix b g₀) Ψ) (i : ι) (k : α) (takes : part b g₀ Ψ i k ≠ 0) : g i k = s * g₀ i k := by
  haveI : Nonempty ι := ⟨i⟩
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have s0 : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
  have m : mean (mix b fun i k => s⁻¹ * g i k) Ψ = mean (mix b g₀) Ψ := by
    have : mix b (fun i k => s⁻¹ * g i k) = fun i => s⁻¹ • mix b g i := funext fun i => mix_smul b g (fun _ => s⁻¹) i
    rw [this, mean_apply]
    simp only [ContinuousLinearMap.smul_apply, ← Finset.smul_sum]
    rw [smul_comm, ← mean_apply, same, smul_smul, inv_mul_cancel₀ s0, one_smul]
  have r := rival b g₀ (fun i k => s⁻¹ * g i k) Ψ fit fun i k => by rw [norm_mul, norm_inv, hs, hg]; simp
  rw [m, sub_self, norm_zero, ← mean_sq, ← mean_sq, m] at r
  have z : ∑ i, ∑ k, part b g₀ Ψ i k * ‖s⁻¹ * g i k - g₀ i k‖ ^ 2 = 0 := by
    have : (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∑ k, part b g₀ Ψ i k * ‖s⁻¹ * g i k - g₀ i k‖ ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (inv_pos.mpr p).ne'
  have n : ∀ i k, 0 ≤ part b g₀ Ψ i k * ‖s⁻¹ * g i k - g₀ i k‖ ^ 2 := fun i k => mul_nonneg (norm_nonneg _) (by positivity)
  have z1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun k _ => n i k).mp z i (Finset.mem_univ i)
  have z2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => n i k).mp z1 k (Finset.mem_univ k)
  have z3 : s⁻¹ * g i k - g₀ i k = 0 := by
    have := (mul_eq_zero.mp z2).resolve_left takes
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have : s⁻¹ * g i k = g₀ i k := sub_eq_zero.mp z3
  rw [← this, ← mul_assoc, mul_inv_cancel₀ s0, one_mul]

/-- **The best choice fits.** If no numbers of size at most one give hands whose pairs agree better than those with the numbers `g₀`, then `g₀` fits what its hands show. So the three theorems above hold for every best choice. -/
theorem fits_of_top (b : ι → α → V →L[ℂ] V) (g₀ : ι → α → ℂ) (Ψ : V) (h0 : ∀ i k, ‖g₀ i k‖ ≤ 1)
    (top : ∀ g : ι → α → ℂ, (∀ i k, ‖g i k‖ ≤ 1) → accord (mix b g) Ψ ≤ accord (mix b g₀) Ψ) : Fits b g₀ Ψ := fun i k => by
  classical
  haveI : Nonempty ι := ⟨i⟩
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟪mean (mix b g₀) Ψ, b i k Ψ⟫_ℂ := ⟨_, rfl⟩
  rw [← hz]
  obtain ⟨g, hgd⟩ : ∃ g : ι → α → ℂ, g = fun j l => g₀ j l + if j = i ∧ l = k then toward z - g₀ i k else 0 := ⟨_, rfl⟩
  have small : ∀ j l, ‖g j l‖ ≤ 1 := fun j l => by
    rw [hgd]
    by_cases e : j = i ∧ l = k
    · obtain ⟨rfl, rfl⟩ := e
      simp [toward_norm]
    · simp only [if_neg e, add_zero]
      exact h0 j l
  have t := top g small
  have e : mean (mix b g) Ψ = mean (mix b g₀) Ψ + (Fintype.card ι : ℂ)⁻¹ • ((toward z - g₀ i k) • b i k Ψ) := by
    rw [mean_apply, mean_apply, ← smul_add]
    congr 1
    have s1 : ∀ j, mix b g j Ψ = mix b g₀ j Ψ + (if j = i then (toward z - g₀ i k) • b i k Ψ else 0) := fun j => by
      simp only [hgd, mix, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, add_smul, Finset.sum_add_distrib]
      by_cases e : j = i
      · subst e
        simp [ite_smul]
      · simp [e]
    rw [Finset.sum_congr rfl fun j _ => s1 j, Finset.sum_add_distrib]
    simp
  rw [← mean_sq, ← mean_sq, e, @norm_add_sq ℂ] at t
  have r : RCLike.re ⟪mean (mix b g₀) Ψ, (Fintype.card ι : ℂ)⁻¹ • ((toward z - g₀ i k) • b i k Ψ)⟫_ℂ = (Fintype.card ι : ℝ)⁻¹ * (‖z‖ - (g₀ i k * z).re) := by
    rw [inner_smul_right, inner_smul_right, ← hz, sub_mul, toward_mul, show ((Fintype.card ι : ℂ)⁻¹) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    simp
  rw [r] at t
  have q : 0 ≤ ‖(Fintype.card ι : ℂ)⁻¹ • ((toward z - g₀ i k) • b i k Ψ)‖ ^ 2 := by positivity
  have l1 : (Fintype.card ι : ℝ)⁻¹ * (‖z‖ - (g₀ i k * z).re) ≤ 0 := by linarith
  have l2 : ‖z‖ ≤ (g₀ i k * z).re := by linarith [nonpos_of_mul_nonpos_right l1 (inv_pos.mpr p)]
  have l3 : ‖g₀ i k * z‖ ≤ ‖z‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (h0 i k)
  have l4 := Complex.sq_norm (g₀ i k * z)
  rw [Complex.normSq_apply] at l4
  have l5 : ‖g₀ i k * z‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) l3 2
  have re : (g₀ i k * z).re = ‖z‖ := by nlinarith [norm_nonneg z, Complex.re_le_norm (g₀ i k * z)]
  have im : (g₀ i k * z).im = 0 := by nlinarith [norm_nonneg z, sq_nonneg (g₀ i k * z).im]
  exact Complex.ext (by simpa using re) (by simpa using im)

#print axioms alone
#print axioms unit_of
#print axioms term
#print axioms back
#print axioms cross
#print axioms overlap
#print axioms rival
#print axioms unique
#print axioms fits_of_top
end Preferred
