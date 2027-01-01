import Askedsizes

/- **Two parts of a state that go on with opposite times.**

The state of a universe with one size has a part in which the universe expands and a part in which it contracts. This file holds only the algebra of such a pair. The part `x` goes on with the energy `k`, the part `y` with `-k`, and each passes a little into the other (`Pair`). The passing is turned by the phase `2 K σ`, and `K` is a very large number.

**What is proved.** If the passing one way is the mirror image of the passing the other way, the difference of the two weights is kept exactly (`kept`). Schrödinger's equation with a small disturbance stays close to Schrödinger's equation without it (`still`).

That the passing averages out is shown in `Branchtime`. -/
namespace Branches
open scoped InnerProductSpace
open Set OneTime ContinuousLinearMap Anyinside Askedsizes Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Two parts of a state that go on with opposite times and pass into each other.** The passing is turned quickly by the phase `2 K σ`. -/
structure Pair (K : ℝ) (σ : ℝ → ℝ) (k D E : ℝ → W →L[ℂ] W) (α β : ℝ) (x y : ℝ → W) : Prop where
  first : ∀ a ∈ Icc α β, HasDerivAt x (-(Complex.I • k a (x a)) + turn (K * (2 * σ a)) • D a (y a)) a
  second : ∀ a ∈ Icc α β, HasDerivAt y (Complex.I • k a (y a) + turn (K * (-(2 * σ a))) • E a (x a)) a

/-- The same pair with the parts exchanged. -/
theorem Pair.swap {K : ℝ} {σ : ℝ → ℝ} {k D E : ℝ → W →L[ℂ] W} {α β : ℝ} {x y : ℝ → W} (o : Pair K σ k D E α β x y) : Pair K (fun a => -σ a) (fun a => -k a) E D α β y x where
  first a ha := (o.second a ha).congr_deriv (by
    rw [ContinuousLinearMap.neg_apply, smul_neg, neg_neg, mul_neg 2 (σ a)])
  second a ha := (o.first a ha).congr_deriv (by
    rw [ContinuousLinearMap.neg_apply, smul_neg, mul_neg 2 (σ a), neg_neg])

/-- The weight of both parts together. -/
noncomputable def weight (x y : ℝ → W) (a : ℝ) : ℝ := ‖x a‖ ^ 2 + ‖y a‖ ^ 2

omit [InnerProductSpace ℂ W] in
theorem first_le (x y : ℝ → W) (a : ℝ) : ‖x a‖ ^ 2 ≤ weight x y a := le_add_of_nonneg_right (sq_nonneg _)
omit [InnerProductSpace ℂ W] in
theorem second_le (x y : ℝ → W) (a : ℝ) : ‖y a‖ ^ 2 ≤ weight x y a := le_add_of_nonneg_left (sq_nonneg _)

variable [CompleteSpace W]

theorem quiet {H : W →L[ℂ] W} (self : adjoint H = H) (x y : W) : (⟪x, -(Complex.I • H x) + y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
  have := steady self 1 x y
  rwa [one_smul] at this

theorem quiet' {H : W →L[ℂ] W} (self : adjoint H = H) (x y : W) : (⟪x, Complex.I • H x + y⟫_ℂ).re = (⟪x, y⟫_ℂ).re := by
  have := quiet (H := -H) (by rw [map_neg, self]) x y
  rwa [ContinuousLinearMap.neg_apply, smul_neg, neg_neg] at this

/-- **The difference of the weights is kept exactly**, if the passing in one direction is the mirror image of the passing in the other one. -/
theorem kept {K : ℝ} {σ : ℝ → ℝ} {k D E : ℝ → W →L[ℂ] W} {α β : ℝ} {x y : ℝ → W} (o : Pair K σ k D E α β x y) (self : ∀ a ∈ Icc α β, adjoint (k a) = k a) (mirror : ∀ a ∈ Icc α β, adjoint (D a) = E a) {a : ℝ} (ha : a ∈ Icc α β) :
    ‖x a‖ ^ 2 - ‖y a‖ ^ 2 = ‖x α‖ ^ 2 - ‖y α‖ ^ 2 := by
  have d : ∀ s ∈ Icc α β, HasDerivAt (fun s => ‖x s‖ ^ 2 - ‖y s‖ ^ 2) 0 s := fun s hs => by
    have u := slope_square (o.first s hs)
    have v := slope_square (o.second s hs)
    rw [quiet (self s hs)] at u
    rw [quiet' (self s hs)] at v
    refine (u.sub v).congr_deriv ?_
    have c : (starRingEnd ℂ) (turn (K * (-(2 * σ s)))) = turn (K * (2 * σ s)) := by
      rw [turn, turn, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    have e : (⟪y s, turn (K * (-(2 * σ s))) • E s (x s)⟫_ℂ).re = (⟪x s, turn (K * (2 * σ s)) • D s (y s)⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re, inner_smul_left, c, inner_smul_right, ← mirror s hs, adjoint_inner_left]
    rw [e, sub_self]
  have e : ∀ s ∈ Icc α β, (fun s => ‖x s‖ ^ 2 - ‖y s‖ ^ 2) s = (fun s => ‖x s‖ ^ 2 - ‖y s‖ ^ 2) α :=
    constant_of_has_deriv_right_zero (fun s hs => (d s hs).continuousAt.continuousWithinAt) fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt
  exact e a ha

/-- **Schrödinger's equation with a small disturbance**, for a bound of the disturbance. -/
theorem still {α β ρ : ℝ} (ab : α < β) {k : ℝ → W →L[ℂ] W} (self : ∀ a ∈ Icc α β, adjoint (k a) = k a) {f R : ℝ → W} (d : ∀ a ∈ Icc α β, HasDerivAt f (-(Complex.I • k a (f a)) + R a) a) (hR : ∀ a ∈ Icc α β, ‖R a‖ ^ 2 ≤ ρ)
    {a : ℝ} (ha : a ∈ Icc α β) : ‖f a‖ ^ 2 ≤ Real.exp 1 * (‖f α‖ ^ 2 + (β - α) ^ 2 * ρ) := by
  have T0 : 0 < β - α := sub_pos.mpr ab
  obtain ⟨T, hT⟩ : ∃ T, T = β - α := ⟨_, rfl⟩
  rw [← hT] at T0 ⊢
  let u : ℝ → ℝ := fun s => Real.exp (-((s - α) / T)) * ‖f s‖ ^ 2 - T * ρ * (s - α)
  have ρ0 : 0 ≤ ρ := (sq_nonneg _).trans (hR a ha)
  have du : ∀ s ∈ Icc α β, HasDerivAt u (Real.exp (-((s - α) / T)) * (-(1 / T)) * ‖f s‖ ^ 2 + Real.exp (-((s - α) / T)) * (2 * (⟪f s, R s⟫_ℂ).re) - T * ρ * 1) s := fun s hs => by
    have a : HasDerivAt (fun s => Real.exp (-((s - α) / T))) (Real.exp (-((s - α) / T)) * (-(1 / T))) s := (((hasDerivAt_id s).sub_const α).div_const T).neg.exp
    have b := slope_square (d s hs)
    rw [quiet (self s hs)] at b
    exact (a.mul b).sub (((hasDerivAt_id s).sub_const α).const_mul (T * ρ))
  have an : AntitoneOn u (Icc α β) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc α β) (fun s hs => (du s hs).continuousAt.continuousWithinAt) (fun s hs => (du s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs := interior_subset hs
    rw [(du s hs).deriv]
    have e0 := Real.exp_pos (-((s - α) / T))
    have e1 : Real.exp (-((s - α) / T)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (by linarith [hs.1]) T0.le))
    have c : (⟪f s, R s⟫_ℂ).re ≤ ‖f s‖ * ‖R s‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have y : 2 * (‖f s‖ * ‖R s‖) ≤ 1 / T * ‖f s‖ ^ 2 + T * ‖R s‖ ^ 2 := by
      have := mul_nonneg (one_div_pos.mpr T0).le (sq_nonneg (‖f s‖ - T * ‖R s‖))
      have e : 1 / T * (‖f s‖ - T * ‖R s‖) ^ 2 = 1 / T * ‖f s‖ ^ 2 - 2 * (‖f s‖ * ‖R s‖) + T * ‖R s‖ ^ 2 := by
        field_simp
        ring
      linarith
    have r : T * ‖R s‖ ^ 2 ≤ T * ρ := mul_le_mul_of_nonneg_left (hR s hs) T0.le
    have k : Real.exp (-((s - α) / T)) * (2 * (⟪f s, R s⟫_ℂ).re) ≤ Real.exp (-((s - α) / T)) * (1 / T * ‖f s‖ ^ 2 + T * ρ) := mul_le_mul_of_nonneg_left (by linarith) e0.le
    have l : Real.exp (-((s - α) / T)) * (T * ρ) ≤ 1 * (T * ρ) := mul_le_mul_of_nonneg_right e1 (by positivity)
    nlinarith
  have k := an (left_mem_Icc.mpr ab.le) ha ha.1
  have u0 : u α = ‖f α‖ ^ 2 := by simp [u]
  rw [u0] at k
  have t1 : a - α ≤ T := by rw [hT]; linarith [ha.2]
  have e1 : Real.exp 1 * Real.exp (-((a - α) / T)) ≥ 1 := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by
      have : (a - α) / T ≤ 1 := (div_le_one T0).mpr t1
      linarith)
  have e2 : Real.exp (-((a - α) / T)) * ‖f a‖ ^ 2 ≤ ‖f α‖ ^ 2 + T ^ 2 * ρ := by
    have h : u a = Real.exp (-((a - α) / T)) * ‖f a‖ ^ 2 - T * ρ * (a - α) := rfl
    have g : T * ρ * (a - α) ≤ T * ρ * T := mul_le_mul_of_nonneg_left t1 (by positivity)
    nlinarith
  calc ‖f a‖ ^ 2 ≤ Real.exp 1 * Real.exp (-((a - α) / T)) * ‖f a‖ ^ 2 := le_mul_of_one_le_left (by positivity) e1
    _ = Real.exp 1 * (Real.exp (-((a - α) / T)) * ‖f a‖ ^ 2) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le

#print axioms Pair.swap
#print axioms first_le
#print axioms second_le
#print axioms quiet
#print axioms quiet'
#print axioms kept
#print axioms still
end Branches
