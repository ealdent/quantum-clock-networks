import Compared

/- **Corrections, zero points and a reference clock.** In general relativity clocks on different paths do not agree, and one corrects for height and speed. This page says what such corrections can and cannot do when only comparisons are given. -/
namespace Corrections
open scoped InnerProductSpace ComplexConjugate
open Compared Accord

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι] {u : ι → ι → V →L[ℂ] V}

omit [Fintype ι] in
/-- A comparison that loses nothing is undone by the reverse comparison. -/
theorem undo (back : ∀ i j x y, ⟪u i j x, y⟫_ℂ = ⟪x, u j i y⟫_ℂ) (keeps : ∀ i j w, ‖u i j w‖ = ‖w‖) (i j : ι) : u j i * u i j = 1 := by
  ext w
  refine ext_inner_left (𝕜 := ℂ) fun x => ?_
  have := (⟨(u i j).toLinearMap, keeps i j⟩ : V →ₗᵢ[ℂ] V).inner_map_map x w
  rw [ContinuousLinearMap.mul_apply, ← back, ContinuousLinearMap.one_apply]
  exact this

/-- **Loops that fail by numbers can always be corrected.** Let every comparison keep the length of every state, and let every loop of three clocks fail to close by a number only. Then there are numbers `θ i j` of size one, one for each pair, such that the corrected comparisons `θ i j • u i j` are sound and all their loops close. Nothing has to be asked of the numbers by which the loops fail. -/
theorem corrected [DecidableEq ι] (back : ∀ i j x y, ⟪u i j x, y⟫_ℂ = ⟪x, u j i y⟫_ℂ) (keeps : ∀ i j w, ‖u i j w‖ = ‖w‖)
    (numbers : ∀ i j k, ∃ c : ℂ, ‖c‖ = 1 ∧ u i j * u j k = c • u i k) :
    ∃ θ : ι → ι → ℂ, (∀ i j, ‖θ i j‖ = 1) ∧ Sound (fun i j => θ i j • u i j) ∧ ∀ i j k, (θ i j • u i j) * (θ j k • u j k) = θ i k • u i k := by
  rcases isEmpty_or_nonempty ι with e | ⟨⟨r⟩⟩
  · exact ⟨fun _ _ => 1, fun i => isEmptyElim i, ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, fun x => by simp [form]⟩, fun i => isEmptyElim i⟩
  choose c c1 hc using numbers
  have e : ∀ i j, c i r j • u i j = u i r * u r j := fun i j => (hc i r j).symm
  have cl : ∀ i j k, (c i r j • u i j) * (c j r k • u j k) = c i r k • u i k := fun i j k => by
    rw [e, e, e, mul_assoc, ← mul_assoc (u r j), undo back keeps j r, one_mul]
  refine ⟨fun i j => c i r j, fun i j => c1 i r j, ?_, cl⟩
  refine (lossless (fun i => ?_) (fun i j x y => ?_) (fun i j w => ?_)).mpr cl
  · rw [e, undo back keeps]
  · rw [e, e, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, back, back]
  · rw [ContinuousLinearMap.smul_apply, norm_smul, c1, one_mul, keeps]

omit [Fintype ι] in
/-- **The corrections are fixed up to the zero point of each clock.** Let two sets of comparisons have loops that close, and let them differ for each pair by a number of size one. Then there is one number of size one for each clock, its zero point, and the two sets differ by the zero points only. -/
theorem zero_points {v v' : ι → ι → V →L[ℂ] V} (back : ∀ i j x y, ⟪v i j x, y⟫_ℂ = ⟪x, v j i y⟫_ℂ) (back' : ∀ i j x y, ⟪v' i j x, y⟫_ℂ = ⟪x, v' j i y⟫_ℂ)
    (closes : ∀ i j k, v i j * v j k = v i k) (closes' : ∀ i j k, v' i j * v' j k = v' i k) {μ : ι → ι → ℂ} (hμ : ∀ i j, ‖μ i j‖ = 1) (differ : ∀ i j, v' i j = μ i j • v i j) :
    ∃ φ : ι → ℂ, (∀ i, ‖φ i‖ = 1) ∧ ∀ i j, v' i j = (conj (φ i) * φ j) • v i j := by
  rcases isEmpty_or_nonempty ι with e | ⟨⟨r⟩⟩
  · exact ⟨fun _ => 1, fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  refine ⟨fun j => μ r j, fun i => hμ r i, fun i j => ?_⟩
  ext w
  refine ext_inner_left (𝕜 := ℂ) fun x => ?_
  rw [← closes' i r j, ContinuousLinearMap.mul_apply, ← back', differ r i, differ r j, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    inner_smul_left, inner_smul_right, back, ← ContinuousLinearMap.mul_apply, closes, ContinuousLinearMap.smul_apply, inner_smul_right]
  ring

/-- **One clock as the reference.** Take any clock `r` and use its comparisons `u r j` as the hands of the clocks. These are operators on the states themselves. The agreement of these hands in pairs, in the sense of the page `Accord`, differs from the agreement of the comparisons by at most the average of what the comparisons with `r` lose in the state. If they lose nothing, the two are equal, and then every theorem of `Accord` holds for the comparisons. -/
theorem reference [DecidableEq ι] (h : Sound u) {Ψ : V} (hΨ : ‖Ψ‖ = 1) (r : ι) :
    |accord (fun j => u r j) Ψ - agreement u Ψ| ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ j, √(1 - ‖u r j Ψ‖ ^ 2) := by
  have t : ∀ i j, |(⟪u r i Ψ, u r j Ψ⟫_ℂ).re - (⟪Ψ, u i j Ψ⟫_ℂ).re| ≤ √(1 - ‖u r j Ψ‖ ^ 2) := fun i j => by
    have p := h.price_inner r j i Ψ Ψ
    rw [hΨ, one_pow, one_mul] at p
    have q : ‖⟪Ψ, u i j Ψ - u i r (u r j Ψ)⟫_ℂ‖ ≤ √(1 - ‖u r j Ψ‖ ^ 2) := Real.le_sqrt_of_sq_le p
    rw [h.back r i, ← Complex.sub_re, ← inner_sub_right, ← abs_neg, ← Complex.neg_re, ← inner_neg_right, neg_sub]
    exact (Complex.abs_re_le_norm _).trans q
  rw [accord, agreement, ← sub_div, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2)]
  have s : |∑ i, ∑ j, ((⟪u r i Ψ, u r j Ψ⟫_ℂ).re - (⟪Ψ, u i j Ψ⟫_ℂ).re)| ≤ Fintype.card ι * ∑ j, √(1 - ‖u r j Ψ‖ ^ 2) := by
    calc _ ≤ ∑ i : ι, ∑ j, √(1 - ‖u r j Ψ‖ ^ 2) := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => t i j))
      _ = _ := by simp
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with z | z
  · simp [z]
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast z
  rw [div_le_iff₀ (by positivity)]
  refine s.trans (le_of_eq ?_)
  field_simp

/-- **How much of a common time is left when comparisons depend on the path.** Let the state have length one, and let every clock agree with one clock `r` up to an angle: what the two show against each other has a size of at least `g`. Nothing is asked of the loops. Then there is a zero point for each clock such that all pairs of clocks agree, on average, with at least `2 g² - 1`. For `g` near one this is near one, so the theorems of `Accord` give a common time. -/
theorem survives [DecidableEq ι] (h : Sound u) {Ψ : V} (hΨ : ‖Ψ‖ = 1) (r : ι) {g : ℝ} (hg : 0 < g) (near : ∀ j, g ≤ ‖pair u Ψ r j‖) :
    ∃ φ : ι → ℂ, (∀ i, ‖φ i‖ = 1) ∧ 2 * g ^ 2 - 1 ≤ agreement (fun i j => (conj (φ i) * φ j) • u i j) Ψ := by
  have le1 : ∀ j, ‖pair u Ψ r j‖ ≤ 1 := fun j => by
    have := (norm_inner_le_norm (𝕜 := ℂ) Ψ (u r j Ψ)).trans (mul_le_mul_of_nonneg_left (h.small r j Ψ) (norm_nonneg _))
    rwa [hΨ, one_mul] at this
  have a0 : ∀ j, 0 < ‖pair u Ψ r j‖ := fun j => hg.trans_le (near j)
  have sq : ∀ j, pair u Ψ r j * conj (pair u Ψ r j) = ((‖pair u Ψ r j‖ ^ 2 : ℝ) : ℂ) := fun j => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have unit : ∀ i, ‖conj (pair u Ψ r i) * ((‖pair u Ψ r i‖⁻¹ : ℝ) : ℂ)‖ = 1 := fun i => by
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (a0 i).le)]
    exact mul_inv_cancel₀ (a0 i).ne'
  refine ⟨fun j => conj (pair u Ψ r j) * ((‖pair u Ψ r j‖⁻¹ : ℝ) : ℂ), unit, ?_⟩
  have t : ∀ i j, 2 * g ^ 2 - 1 ≤ (⟪Ψ, ((conj (conj (pair u Ψ r i) * ((‖pair u Ψ r i‖⁻¹ : ℝ) : ℂ)) * (conj (pair u Ψ r j) * ((‖pair u Ψ r j‖⁻¹ : ℝ) : ℂ))) • u i j) Ψ⟫_ℂ).re := fun i j => by
    set z : ℂ := conj (conj (pair u Ψ r i) * ((‖pair u Ψ r i‖⁻¹ : ℝ) : ℂ)) * (conj (pair u Ψ r j) * ((‖pair u Ψ r j‖⁻¹ : ℝ) : ℂ)) with hz
    have z1 : ‖z‖ = 1 := by rw [hz, norm_mul, RCLike.norm_conj, unit, unit, one_mul]
    have e : z * (pair u Ψ i r * pair u Ψ r j) = ((‖pair u Ψ r i‖ * ‖pair u Ψ r j‖ : ℝ) : ℂ) := by
      have ei := sq i
      have ej := sq j
      have ni : (‖pair u Ψ r i‖ : ℂ) ≠ 0 := by exact_mod_cast (a0 i).ne'
      have nj : (‖pair u Ψ r j‖ : ℂ) ≠ 0 := by exact_mod_cast (a0 j).ne'
      rw [hz, ← h.pair_conj Ψ r i, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      push_cast at ei ej ⊢
      field_simp
      linear_combination (pair u Ψ r j * conj (pair u Ψ r j)) * ei + (‖pair u Ψ r i‖ : ℂ) ^ 2 * ej
    have d := h.onward hΨ r j i
    have s : ⟪Ψ, (z • u i j) Ψ⟫_ℂ = ((‖pair u Ψ r i‖ * ‖pair u Ψ r j‖ : ℝ) : ℂ) + z * (pair u Ψ i j - pair u Ψ i r * pair u Ψ r j) := by
      rw [ContinuousLinearMap.smul_apply, inner_smul_right, ← e]
      rw [show ⟪Ψ, u i j Ψ⟫_ℂ = pair u Ψ i j from rfl]
      ring
    have b : -‖pair u Ψ i j - pair u Ψ i r * pair u Ψ r j‖ ≤ (z * (pair u Ψ i j - pair u Ψ i r * pair u Ψ r j)).re := by
      have := Complex.abs_re_le_norm (z * (pair u Ψ i j - pair u Ψ i r * pair u Ψ r j))
      rw [norm_mul, z1, one_mul] at this
      exact (abs_le.mp this).1
    rw [s, Complex.add_re, Complex.ofReal_re]
    have gi : g ^ 2 ≤ ‖pair u Ψ r i‖ ^ 2 := pow_le_pow_left₀ hg.le (near i) 2
    have gj : g ^ 2 ≤ ‖pair u Ψ r j‖ ^ 2 := pow_le_pow_left₀ hg.le (near j) 2
    have oi : ‖pair u Ψ r i‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (le1 i)
    have oj : ‖pair u Ψ r j‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (le1 j)
    have G0 : 0 ≤ 1 - g ^ 2 := by linarith
    have AB : (1 - ‖pair u Ψ r i‖ ^ 2) * (1 - ‖pair u Ψ r j‖ ^ 2) ≤ (1 - g ^ 2) * (1 - g ^ 2) := mul_le_mul (by linarith) (by linarith) (by linarith) G0
    have k : ‖pair u Ψ i j - pair u Ψ i r * pair u Ψ r j‖ ≤ 1 - g ^ 2 := by
      by_contra hc
      push_neg at hc
      have := pow_lt_pow_left₀ hc G0 two_ne_zero
      nlinarith
    have ab : g * g ≤ ‖pair u Ψ r i‖ * ‖pair u Ψ r j‖ := mul_le_mul (near i) (near j) hg.le (a0 i).le
    nlinarith
  have p : (0 : ℝ) < Fintype.card ι := by
    haveI : Nonempty ι := ⟨r⟩
    exact_mod_cast Fintype.card_pos
  rw [agreement, le_div_iff₀ (by positivity)]
  calc (2 * g ^ 2 - 1) * (Fintype.card ι : ℝ) ^ 2 = ∑ _i : ι, ∑ _j : ι, (2 * g ^ 2 - 1) := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => t i j

#print axioms undo
#print axioms corrected
#print axioms zero_points
#print axioms reference
#print axioms survives
end Corrections
