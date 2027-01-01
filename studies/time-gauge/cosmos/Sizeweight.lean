import Onesize

/- **The two parts of the state cannot grow without bound, and the bound does not contain the energy of the content.**

**What is proved.** `weight_is`: the weight of both parts together in terms of the state and its slope. `weight_le`: at every size this weight is at most a number times the weight at the first size. The number holds only how much `p` changes. It holds neither `K` nor the energy `h`, if `K` is large enough for this energy (`Calm`).

**Why this matters.** A simpler bound has the exponential of the energy in it. For a single atom over the age of the universe this would be the exponential of about `10 ^ 34`, and no value of `K` could make up for it. Here the energy of the state in the direction of the size is used (`energy`). Only the slopes of `p` and `h` change it (`energy_moves`). -/
namespace Sizeweight
open scoped InnerProductSpace
open Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- What both parts weigh together, in terms of the state and its slope. -/
theorem weight_is {K : ℝ} (K0 : 0 < K) {p : ℝ → ℝ} (σ : ℝ → ℝ) (Ψ G : ℝ → W) {a : ℝ} (p0 : 0 < p a) :
    weight (growing K p σ Ψ G) (shrinking K p σ Ψ G) a = (‖G a‖ ^ 2 / K ^ 2 + p a ^ 2 * ‖Ψ a‖ ^ 2) / (2 * p a) := by
  have r0 : 0 < √(p a) := Real.sqrt_pos.mpr p0
  have s2 : √(p a) ^ 2 = p a := Real.sq_sqrt p0.le
  have l := parallelogram_law_with_norm ℂ ((√(p a) : ℂ) • Ψ a) ((Complex.I * ((K * √(p a))⁻¹ : ℝ)) • G a)
  have n1 : ‖(√(p a) : ℂ) • Ψ a‖ ^ 2 = p a * ‖Ψ a‖ ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, s2]
  have n2 : ‖(Complex.I * ((K * √(p a))⁻¹ : ℝ)) • G a‖ ^ 2 = ‖G a‖ ^ 2 / (K ^ 2 * p a) := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, mul_pow, s2]
    field_simp
  have h : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [weight, growing, shrinking, norm_smul, norm_smul, norm_smul, norm_smul, turn_norm, turn_norm, one_mul, one_mul, h, mul_pow, mul_pow]
  have e : ‖G a‖ ^ 2 / K ^ 2 + p a ^ 2 * ‖Ψ a‖ ^ 2 = p a * (p a * ‖Ψ a‖ ^ 2 + ‖G a‖ ^ 2 / (K ^ 2 * p a)) := by
    field_simp
    ring
  have c : ∀ S : ℝ, p a * S / (2 * p a) = S / 2 := fun S => by field_simp
  rw [e, c, ← n1, ← n2]
  simp only [← sq] at l
  linarith

/-- The energy of the state in the direction of the size. -/
noncomputable def energy (K : ℝ) (p : ℝ → ℝ) (h : ℝ → W →L[ℂ] W) (Ψ G : ℝ → W) (a : ℝ) : ℝ := ‖G a‖ ^ 2 / K ^ 2 + p a ^ 2 * ‖Ψ a‖ ^ 2 + 2 / K * (⟪Ψ a, h a (Ψ a)⟫_ℂ).re

/-- What is asked of the sizes and of the content. `δ` is the least value of `p`, and `M` and `M₁` bound the energy of the content and its slope in the size. The function `l` bounds how much `log p` changes. -/
structure Calm [CompleteSpace W] (K : ℝ) (p p₁ p₂ σ l l₁ : ℝ → ℝ) (h h₁ : ℝ → W →L[ℂ] W) (α β δ P P₂ M M₁ : ℝ) : Prop where
  K0 : 0 < K
  δ0 : 0 < δ
  low : ∀ a ∈ Icc α β, δ ≤ p a
  dp : ∀ a ∈ Icc α β, HasDerivAt p (p₁ a) a
  dp₁ : ∀ a ∈ Icc α β, HasDerivAt p₁ (p₂ a) a
  hP : ∀ a ∈ Icc α β, |p₁ a| ≤ P
  hP₂ : ∀ a ∈ Icc α β, |p₂ a| ≤ P₂
  dσ : ∀ a ∈ Icc α β, HasDerivAt σ (p a) a
  dl : ∀ a ∈ Icc α β, HasDerivAt l (l₁ a) a
  hl : ∀ a ∈ Icc α β, |p₁ a| ≤ l₁ a * p a
  self : ∀ a ∈ Icc α β, adjoint (h a) = h a
  dh : ∀ a ∈ Icc α β, HasDerivAt h (h₁ a) a
  hM : ∀ a ∈ Icc α β, ‖h a‖ ≤ M
  hM₁ : ∀ a ∈ Icc α β, ‖h₁ a‖ ≤ M₁
  big : 4 * M ≤ K * δ ^ 2
  big₁ : 4 * M₁ * (β - α) ≤ K * δ ^ 2

theorem mean_le (A : W →L[ℂ] W) (x : W) : |(⟪x, A x⟫_ℂ).re| ≤ ‖A‖ * ‖x‖ ^ 2 := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
  linarith [sq (‖x‖)]

variable [CompleteSpace W] {K α β δ P P₂ M M₁ : ℝ} {p p₁ p₂ σ l l₁ : ℝ → ℝ} {h h₁ : ℝ → W →L[ℂ] W} {Ψ G : ℝ → W}

theorem Calm.pos (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {a : ℝ} (ha : a ∈ Icc α β) : 0 < p a := q.δ0.trans_le (q.low a ha)

/-- The energy of the content is small against the energy of the sizes. -/
theorem small (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) (Ψ : ℝ → W) {a : ℝ} (ha : a ∈ Icc α β) : |2 / K * (⟪Ψ a, h a (Ψ a)⟫_ℂ).re| ≤ p a ^ 2 * ‖Ψ a‖ ^ 2 / 2 := by
  have K0 := q.K0
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / K)]
  have b : |(⟪Ψ a, h a (Ψ a)⟫_ℂ).re| ≤ M * ‖Ψ a‖ ^ 2 := (mean_le _ _).trans (mul_le_mul_of_nonneg_right (q.hM a ha) (sq_nonneg _))
  have d : δ ^ 2 ≤ p a ^ 2 := pow_le_pow_left₀ q.δ0.le (q.low a ha) 2
  have e : 2 / K * M ≤ p a ^ 2 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ K0 two_pos]
    have := mul_le_mul_of_nonneg_left d K0.le
    linarith [q.big]
  calc 2 / K * |(⟪Ψ a, h a (Ψ a)⟫_ℂ).re| ≤ 2 / K * (M * ‖Ψ a‖ ^ 2) := mul_le_mul_of_nonneg_left b (by positivity)
    _ = 2 / K * M * ‖Ψ a‖ ^ 2 := by ring
    _ ≤ p a ^ 2 / 2 * ‖Ψ a‖ ^ 2 := mul_le_mul_of_nonneg_right e (sq_nonneg _)
    _ = _ := by ring

/-- How the energy moves. Only the slope of `p` and the slope of the content's energy change it, and the large number `K` does not appear. -/
theorem energy_moves (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) (o : Timeless K p h α β Ψ G) {a : ℝ} (ha : a ∈ Icc α β) :
    HasDerivAt (energy K p h Ψ G) (2 * p a * p₁ a * ‖Ψ a‖ ^ 2 + 2 / K * (⟪Ψ a, h₁ a (Ψ a)⟫_ℂ).re) a := by
  have K0 := q.K0
  have g := slope_square (o.law a ha)
  have f := slope_square (o.slope a ha)
  have m : HasDerivAt (fun a => h a (Ψ a)) (h₁ a (Ψ a) + h a (G a)) a := by
    have u : HasDerivAt (fun a => (h a).restrictScalars ℝ) ((h₁ a).restrictScalars ℝ) a := (restrictScalarsL ℂ W W ℝ ℝ).hasFDerivAt.comp_hasDerivAt a (q.dh a ha)
    exact u.clm_apply (o.slope a ha)
  have i : HasDerivAt (fun a => (⟪Ψ a, h a (Ψ a)⟫_ℂ).re) ((⟪Ψ a, h₁ a (Ψ a) + h a (G a)⟫_ℂ + ⟪G a, h a (Ψ a)⟫_ℂ).re) a := Complex.reCLM.hasFDerivAt.comp_hasDerivAt a ((o.slope a ha).inner ℂ m)
  refine (((g.div_const (K ^ 2)).add (((q.dp a ha).pow 2).mul f)).add (i.const_mul (2 / K))).congr_deriv ?_
  have s1 : (⟪Ψ a, h a (G a)⟫_ℂ).re = (⟪G a, h a (Ψ a)⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re, ← adjoint_inner_right, q.self a ha]
  have s2 : (⟪Ψ a, G a⟫_ℂ).re = (⟪G a, Ψ a⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  have s3 : (⟪G a, -((K ^ 2 * p a ^ 2 : ℝ) • Ψ a + (2 * K : ℝ) • h a (Ψ a))⟫_ℂ).re = -(K ^ 2 * p a ^ 2 * (⟪G a, Ψ a⟫_ℂ).re + 2 * K * (⟪G a, h a (Ψ a)⟫_ℂ).re) := by
    rw [inner_neg_right, inner_add_right, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_right, inner_smul_right, Complex.neg_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [s3, inner_add_right, Complex.add_re, Complex.add_re, s1, s2, Pi.pow_apply]
  field_simp
  ring

/-- **Both parts together cannot grow without bound.** The bound contains neither the large number `K` nor the energy of the content. -/
theorem weight_le (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) (o : Timeless K p h α β Ψ G) {a : ℝ} (ha : a ∈ Icc α β) :
    weight (growing K p σ Ψ G) (shrinking K p σ Ψ G) a ≤ 3 * (p α / δ) * Real.exp (4 * (l β - l α) + 1) * weight (growing K p σ Ψ G) (shrinking K p σ Ψ G) α := by
  have K0 := q.K0
  have δ0 := q.δ0
  have le : α ≤ β := ha.1.trans ha.2
  have lα : α ∈ Icc α β := left_mem_Icc.mpr le
  obtain ⟨r, hr⟩ : ∃ r, r = 4 * M₁ / (K * δ ^ 2) := ⟨_, rfl⟩
  have M0 : 0 ≤ M₁ := (norm_nonneg _).trans (q.hM₁ a ha)
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have rT : r * (β - α) ≤ 1 := by
    rw [hr, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact q.big₁
  have half : ∀ s ∈ Icc α β, (‖G s‖ ^ 2 / K ^ 2 + p s ^ 2 * ‖Ψ s‖ ^ 2) / 2 ≤ energy K p h Ψ G s ∧ energy K p h Ψ G s ≤ 3 / 2 * (‖G s‖ ^ 2 / K ^ 2 + p s ^ 2 * ‖Ψ s‖ ^ 2) := fun s hs => by
    have b := abs_le.mp (small q Ψ hs)
    have g : 0 ≤ ‖G s‖ ^ 2 / K ^ 2 := by positivity
    have f : 0 ≤ p s ^ 2 * ‖Ψ s‖ ^ 2 := by positivity
    unfold energy
    constructor <;> linarith [b.1, b.2]
  have E0 : ∀ s ∈ Icc α β, 0 ≤ energy K p h Ψ G s := fun s hs => le_trans (by positivity) (half s hs).1
  let u : ℝ → ℝ := fun s => Real.exp (-(4 * (l s - l α) + r * (s - α))) * energy K p h Ψ G s
  have du : ∀ s ∈ Icc α β, HasDerivAt u (Real.exp (-(4 * (l s - l α) + r * (s - α))) * (-(4 * l₁ s + r)) * energy K p h Ψ G s + Real.exp (-(4 * (l s - l α) + r * (s - α))) * (2 * p s * p₁ s * ‖Ψ s‖ ^ 2 + 2 / K * (⟪Ψ s, h₁ s (Ψ s)⟫_ℂ).re)) s := fun s hs => by
    have e : HasDerivAt (fun s => Real.exp (-(4 * (l s - l α) + r * (s - α)))) (Real.exp (-(4 * (l s - l α) + r * (s - α))) * (-(4 * l₁ s + r))) s := by
      have a := ((((q.dl s hs).sub_const (l α)).const_mul 4).add (((hasDerivAt_id s).sub_const α).const_mul r)).neg.exp
      rw [mul_one] at a
      exact a
    exact e.mul (energy_moves q o hs)
  have an : AntitoneOn u (Icc α β) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc α β) (fun s hs => (du s hs).continuousAt.continuousWithinAt) (fun s hs => (du s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs := interior_subset hs
    have p0 := q.pos hs
    rw [(du s hs).deriv]
    obtain ⟨X, hX⟩ : ∃ X, X = p s ^ 2 * ‖Ψ s‖ ^ 2 := ⟨_, rfl⟩
    have X0 : 0 ≤ X := by rw [hX]; positivity
    have X2 : X ≤ 2 * energy K p h Ψ G s := by
      have := (half s hs).1
      have g : 0 ≤ ‖G s‖ ^ 2 / K ^ 2 := by positivity
      rw [hX]
      linarith
    have l0 : 0 ≤ l₁ s := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (q.hl s hs)) p0
    have a1 : 2 * p s * p₁ s * ‖Ψ s‖ ^ 2 ≤ 2 * l₁ s * X := by
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (q.hl s hs)) (by positivity : 0 ≤ 2 * p s * ‖Ψ s‖ ^ 2)
      rw [hX]
      linarith
    have a2 : 2 / K * (⟪Ψ s, h₁ s (Ψ s)⟫_ℂ).re ≤ r / 2 * X := by
      have b : (⟪Ψ s, h₁ s (Ψ s)⟫_ℂ).re ≤ M₁ * ‖Ψ s‖ ^ 2 := (le_abs_self _).trans ((mean_le _ _).trans (mul_le_mul_of_nonneg_right (q.hM₁ s hs) (sq_nonneg _)))
      have d : δ ^ 2 ≤ p s ^ 2 := pow_le_pow_left₀ δ0.le (q.low s hs) 2
      calc 2 / K * (⟪Ψ s, h₁ s (Ψ s)⟫_ℂ).re ≤ 2 / K * (M₁ * ‖Ψ s‖ ^ 2) := mul_le_mul_of_nonneg_left b (by positivity)
        _ = r / 2 * (δ ^ 2 * ‖Ψ s‖ ^ 2) := by
          rw [hr]
          field_simp
          ring
        _ ≤ r / 2 * X := by
          rw [hX]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right d (sq_nonneg _)) (by positivity)
    have a3 : 2 * l₁ s * X ≤ 4 * l₁ s * energy K p h Ψ G s := by
      have := mul_le_mul_of_nonneg_left X2 (by positivity : 0 ≤ 2 * l₁ s)
      linarith
    have a4 : r / 2 * X ≤ r * energy K p h Ψ G s := by
      have := mul_le_mul_of_nonneg_left X2 (by positivity : 0 ≤ r / 2)
      linarith
    have b : 2 * p s * p₁ s * ‖Ψ s‖ ^ 2 + 2 / K * (⟪Ψ s, h₁ s (Ψ s)⟫_ℂ).re - (4 * l₁ s + r) * energy K p h Ψ G s ≤ 0 := by linarith
    have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-(4 * (l s - l α) + r * (s - α)))).le b
    linarith
  have lm : MonotoneOn l (Icc α β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc α β) (fun s hs => (q.dl s hs).continuousAt.continuousWithinAt) (fun s hs => (q.dl s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs := interior_subset hs
    rw [(q.dl s hs).deriv]
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (q.hl s hs)) (q.pos hs)
  have m := an lα ha ha.1
  have u0 : u α = energy K p h Ψ G α := by simp [u]
  rw [u0] at m
  have e : energy K p h Ψ G a = Real.exp (4 * (l a - l α) + r * (a - α)) * u a := by
    show _ = Real.exp _ * (Real.exp _ * energy K p h Ψ G a)
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have grown : energy K p h Ψ G a ≤ Real.exp (4 * (l β - l α) + 1) * energy K p h Ψ G α := by
    rw [e]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) m (mul_nonneg (Real.exp_pos _).le (E0 a ha)) (Real.exp_pos _).le
    have := lm ha (right_mem_Icc.mpr le) ha.2
    have := mul_le_mul_of_nonneg_left (by linarith [ha.2] : a - α ≤ β - α) r0
    linarith
  have pa := q.pos ha
  have pα := q.pos lα
  rw [weight_is K0 σ Ψ G pa, weight_is K0 σ Ψ G pα]
  have x := Real.exp_pos (4 * (l β - l α) + 1)
  have n0 : 0 ≤ ‖G α‖ ^ 2 / K ^ 2 + p α ^ 2 * ‖Ψ α‖ ^ 2 := by positivity
  calc (‖G a‖ ^ 2 / K ^ 2 + p a ^ 2 * ‖Ψ a‖ ^ 2) / (2 * p a) ≤ (‖G a‖ ^ 2 / K ^ 2 + p a ^ 2 * ‖Ψ a‖ ^ 2) / (2 * δ) := by
        have := q.low a ha
        gcongr
    _ ≤ (2 * (Real.exp (4 * (l β - l α) + 1) * (3 / 2 * (‖G α‖ ^ 2 / K ^ 2 + p α ^ 2 * ‖Ψ α‖ ^ 2)))) / (2 * δ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left (half α lα).2 x.le
        linarith [(half a ha).1]
    _ = _ := by field_simp

#print axioms weight_is
#print axioms mean_le
#print axioms Calm.pos
#print axioms small
#print axioms energy_moves
#print axioms weight_le
end Sizeweight
