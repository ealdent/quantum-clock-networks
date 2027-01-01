import Everysize

/- **Every state of a universe with one size is, for questions about its content, a mixture of an expanding and a contracting universe.**

**What is proved** (`mixture`). `Ψ` is any solution of the equation without time. Ask any question `B` about the content and see the size through a smooth window `f`. The answer is the sum of two. In one the content follows Schrödinger's equation while the universe expands, in the other one while it contracts. Each size counts with the conformal time `1 / p` that the universe spends there. The error is at most `blur / K`, and `blur` is written out.

**Why it works.** The two parts have phases that turn against each other, `2 K` times in one unit of `σ`. A question that does not see the size as sharply as `1 / K` finds the mean, and the mean of the joint term is zero up to `1 / K` (`averages`, `apart`). In our universe `1 / K` of the size is far below the length of Planck.

What this does not show. A question that is as sharp as `1 / K` in the size could find both histories together. The mixture has two histories with opposite directions. Nothing here prefers one of them. -/
namespace Twohistories
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Everysize Topology

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Two states that are close answer every question almost alike. -/
theorem alike (B : W →L[ℂ] W) {x v : W} {ε Y : ℝ} (near : ‖x - v‖ ≤ ε) (hx : ‖x‖ ≤ Y) (hv : ‖v‖ ≤ Y) : |‖B x‖ ^ 2 - ‖B v‖ ^ 2| ≤ ‖B‖ ^ 2 * (2 * Y * ε) := by
  have B0 := norm_nonneg B
  have Y0 := (norm_nonneg _).trans hx
  have p : |‖B x‖ - ‖B v‖| ≤ ‖B‖ * ε := (abs_norm_sub_norm_le _ _).trans (by
    rw [← map_sub]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left near B0))
  have q : ‖B x‖ + ‖B v‖ ≤ ‖B‖ * (2 * Y) := by
    have a := (B.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx B0)
    have b := (B.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv B0)
    linarith
  have e : ‖B x‖ ^ 2 - ‖B v‖ ^ 2 = (‖B x‖ + ‖B v‖) * (‖B x‖ - ‖B v‖) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ ‖B‖ * (2 * Y) * (‖B‖ * ε) := mul_le_mul q p (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- What two parts that turn against each other answer together. -/
theorem answer (B : W →L[ℂ] W) (θ : ℝ) (v w : W) : ‖B (turn (-θ) • v + turn θ • w)‖ ^ 2 = ‖B v‖ ^ 2 + ‖B w‖ ^ 2 + 2 * (turn (2 * θ) * ⟪B v, B w⟫_ℂ).re := by
  have c : (starRingEnd ℂ) (turn (-θ)) = turn θ := by
    rw [turn, turn, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  have d : turn θ * turn θ = turn (2 * θ) := by rw [← turn_add, two_mul]
  rw [map_add, map_smul, map_smul, @norm_add_sq ℂ, norm_smul, norm_smul, turn_norm, turn_norm, one_mul, one_mul, inner_smul_left, inner_smul_right, c, ← mul_assoc, d]
  show _ + 2 * (turn (2 * θ) * _).re + _ = _
  ring

/-- **What the two parts do to each other averages out**, because the phase between them turns quickly. Here `F` is any smooth function of the size. -/
theorem averages {K α β δ A A₁ : ℝ} (K0 : 0 < K) (δ0 : 0 < δ) (ab : α ≤ β) {σ p p₁ : ℝ → ℝ} {F F₁ : ℝ → ℂ} (low : ∀ a ∈ Icc α β, δ ≤ p a) (dσ : ∀ a ∈ Icc α β, HasDerivAt σ (p a) a) (dp : ∀ a ∈ Icc α β, HasDerivAt p (p₁ a) a)
    (dF : ∀ a ∈ Icc α β, HasDerivAt F (F₁ a) a) (cp : ContinuousOn p₁ (Icc α β)) (cF : ContinuousOn F₁ (Icc α β)) (hF : ∀ a ∈ Icc α β, ‖F a / p a‖ ≤ A) (hF₁ : ∀ a ∈ Icc α β, ‖(F₁ a * p a - F a * p₁ a) / p a ^ 2‖ ≤ A₁) :
    ‖∫ a in α..β, turn (2 * (K * σ a)) * F a‖ ≤ (2 * A + (β - α) * A₁) / (2 * K) := by
  have pn : ∀ a ∈ Icc α β, (p a : ℂ) ≠ 0 := fun a ha => by exact_mod_cast (δ0.trans_le (low a ha)).ne'
  have kn : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
  have dt : ∀ a ∈ Icc α β, HasDerivAt (fun a => turn (2 * (K * σ a))) ((p a : ℂ) * (2 * K * (Complex.I * turn (2 * (K * σ a))))) a := fun a ha => by
    have t := HasDerivAt.scomp (g₁ := fun x : ℝ => turn (2 * K * x)) a (Anyroom.turn_moves (2 * K) (σ a)) (dσ a ha)
    refine (t.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · show turn _ = turn (2 * K * σ s)
      rw [mul_assoc]
    · rw [Complex.real_smul, mul_assoc 2 K]
      push_cast
      ring
  have dQ : ∀ a ∈ Icc α β, HasDerivAt (fun a => F a / p a) ((F₁ a * p a - F a * p₁ a) / p a ^ 2) a := fun a ha => (dF a ha).div (dp a ha).ofReal_comp (pn a ha)
  have dU : ∀ a ∈ uIcc α β, HasDerivAt (fun a => turn (2 * (K * σ a)) * (F a / p a)) (2 * K * Complex.I * (turn (2 * (K * σ a)) * F a) + turn (2 * (K * σ a)) * ((F₁ a * p a - F a * p₁ a) / p a ^ 2)) a := fun a ha => by
    rw [uIcc_of_le ab] at ha
    refine ((dt a ha).mul (dQ a ha)).congr_deriv ?_
    have := pn a ha
    congr 1
    field_simp
  have ct : ContinuousOn (fun a => turn (2 * (K * σ a))) (Icc α β) := fun a ha => (dt a ha).continuousAt.continuousWithinAt
  have cpc : ContinuousOn (fun a => (p a : ℂ)) (Icc α β) := fun a ha => (dp a ha).ofReal_comp.continuousAt.continuousWithinAt
  have cFc : ContinuousOn F (Icc α β) := fun a ha => (dF a ha).continuousAt.continuousWithinAt
  have c1 : ContinuousOn (fun a => turn (2 * (K * σ a)) * F a) (uIcc α β) := by
    rw [uIcc_of_le ab]
    exact ct.mul cFc
  have c2 : ContinuousOn (fun a => turn (2 * (K * σ a)) * ((F₁ a * p a - F a * p₁ a) / p a ^ 2)) (uIcc α β) := by
    rw [uIcc_of_le ab]
    exact ct.mul (((cF.mul cpc).sub (cFc.mul (Complex.continuous_ofReal.comp_continuousOn cp))).div (cpc.pow 2) fun a ha => pow_ne_zero 2 (pn a ha))
  have i1 := (c1.const_smul (2 * K * Complex.I)).intervalIntegrable (μ := volume)
  have i2 := c2.intervalIntegrable (μ := volume)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt dU (by exact i1.add i2)
  rw [intervalIntegral.integral_add (by exact i1) i2, intervalIntegral.integral_const_mul] at ftc
  have le2 : ‖∫ a in α..β, turn (2 * (K * σ a)) * ((F₁ a * p a - F a * p₁ a) / p a ^ 2)‖ ≤ A₁ * |β - α| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun a ha => ?_
    rw [uIoc_of_le ab] at ha
    rw [norm_mul, turn_norm, one_mul]
    exact hF₁ a (Ioc_subset_Icc_self ha)
  have ends : ∀ a ∈ Icc α β, ‖turn (2 * (K * σ a)) * (F a / p a)‖ ≤ A := fun a ha => by
    rw [norm_mul, turn_norm, one_mul]
    exact hF a ha
  have e : 2 * K * Complex.I * ∫ a in α..β, turn (2 * (K * σ a)) * F a = turn (2 * (K * σ β)) * (F β / p β) - turn (2 * (K * σ α)) * (F α / p α) - ∫ a in α..β, turn (2 * (K * σ a)) * ((F₁ a * p a - F a * p₁ a) / p a ^ 2) := by
    rw [← ftc]
    ring
  have n := congrArg norm e
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos K0, Complex.norm_ofNat] at n
  rw [le_div_iff₀ (by positivity), mul_comm, n]
  rw [abs_of_nonneg (by linarith)] at le2
  have t := (norm_sub_le (turn (2 * (K * σ β)) * (F β / p β) - turn (2 * (K * σ α)) * (F α / p α)) (∫ a in α..β, turn (2 * (K * σ a)) * ((F₁ a * p a - F a * p₁ a) / p a ^ 2))).trans (add_le_add_right (norm_sub_le _ _) _)
  linarith [ends β (right_mem_Icc.mpr ab), ends α (left_mem_Icc.mpr ab)]

/-- Schrödinger's equation keeps the size of the state. -/
theorem same_norm [CompleteSpace W] {α β : ℝ} {k : ℝ → W →L[ℂ] W} (self : ∀ a ∈ Icc α β, adjoint (k a) = k a) {v : ℝ → W} (law : ∀ a ∈ Icc α β, HasDerivAt v (-(Complex.I • k a (v a))) a) {a : ℝ} (ha : a ∈ Icc α β) : ‖v a‖ = ‖v α‖ := by
  have d : ∀ s ∈ Icc α β, HasDerivAt (fun s => ‖v s‖ ^ 2) 0 s := fun s hs => by
    refine (slope_square (law s hs)).congr_deriv ?_
    have := quiet (self s hs) (v s) 0
    rw [add_zero, inner_zero_right, Complex.zero_re] at this
    rw [this, mul_zero]
  have e := constant_of_has_deriv_right_zero (fun s hs => (d s hs).continuousAt.continuousWithinAt) (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) a ha
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

variable [CompleteSpace W] {K α β δ P P₂ M M₁ : ℝ} {p p₁ p₂ σ l l₁ : ℝ → ℝ} {h h₁ : ℝ → W →L[ℂ] W} {Ψ G : ℝ → W}

/-- What a question `B` about the content finds together in both parts, seen through the window `f`. -/
noncomputable def shared (p f : ℝ → ℝ) (B : W →L[ℂ] W) (v w : ℝ → W) (a : ℝ) : ℂ := ((f a / p a : ℝ) : ℂ) * ⟪B (v a), B (w a)⟫_ℂ

/-- Its slope. -/
noncomputable def sharedS (p p₁ f f₁ : ℝ → ℝ) (k : ℝ → W →L[ℂ] W) (B : W →L[ℂ] W) (v w : ℝ → W) (a : ℝ) : ℂ :=
  (((f₁ a * p a - f a * p₁ a) / p a ^ 2 : ℝ) : ℂ) * ⟪B (v a), B (w a)⟫_ℂ + ((f a / p a : ℝ) : ℂ) * (⟪B (v a), B (Complex.I • k a (w a))⟫_ℂ + ⟪B (-(Complex.I • k a (v a))), B (w a)⟫_ℂ)

omit [CompleteSpace W] in
theorem shared_moves {f f₁ : ℝ → ℝ} {k : ℝ → W →L[ℂ] W} {v w : ℝ → W} (B : W →L[ℂ] W) {a : ℝ} (p0 : p a ≠ 0) (dp : HasDerivAt p (p₁ a) a) (df : HasDerivAt f (f₁ a) a) (dv : HasDerivAt v (-(Complex.I • k a (v a))) a) (dw : HasDerivAt w (Complex.I • k a (w a)) a) :
    HasDerivAt (shared p f B v w) (sharedS p p₁ f f₁ k B v w a) a := by
  have bv : HasDerivAt (fun a => B (v a)) (B (-(Complex.I • k a (v a)))) a := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a dv
  have bw : HasDerivAt (fun a => B (w a)) (B (Complex.I • k a (w a))) a := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a dw
  exact ((df.div dp p0).ofReal_comp).mul (bv.inner ℂ bw)

omit [CompleteSpace W] in
theorem pair_le (B : W →L[ℂ] W) {x y : W} {X Y : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) : ‖⟪B x, B y⟫_ℂ‖ ≤ ‖B‖ ^ 2 * (X * Y) := by
  have X0 := (norm_nonneg _).trans hx
  have B0 := norm_nonneg B
  refine (norm_inner_le_norm _ _).trans ?_
  have a := (B.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx B0)
  have b := (B.le_opNorm y).trans (mul_le_mul_of_nonneg_left hy B0)
  calc _ ≤ ‖B‖ * X * (‖B‖ * Y) := mul_le_mul a b (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The size of the joint answer and of its slope. -/
theorem shared_le (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {f f₁ : ℝ → ℝ} {A A₁ Y : ℝ} {v w : ℝ → W} (B : W →L[ℂ] W) {a : ℝ} (ha : a ∈ Icc α β) (hf : |f a| ≤ A) (hf₁ : |f₁ a| ≤ A₁) (hv : ‖v a‖ ≤ Y) (hw : ‖w a‖ ≤ Y) :
    ‖shared p f B v w a‖ ≤ A / δ * (‖B‖ ^ 2 * (Y * Y)) ∧ ‖sharedS p p₁ f f₁ (pull p h) B v w a‖ ≤ (A₁ / δ + A * P / δ ^ 2 + 2 * (A * M) / δ ^ 2) * (‖B‖ ^ 2 * (Y * Y)) := by
  have p0 := q.pos ha
  have δ0 := q.δ0
  have d := q.low a ha
  have hP := q.hP a ha
  have P0 := (abs_nonneg _).trans hP
  have A0 := (abs_nonneg _).trans hf
  have A10 := (abs_nonneg _).trans hf₁
  have Y0 := (norm_nonneg _).trans hv
  have M0 := (norm_nonneg _).trans (q.hM a ha)
  have e1 : |f a / p a| ≤ A / δ := by
    rw [abs_div, abs_of_pos p0]
    gcongr
  have e2 : |(f₁ a * p a - f a * p₁ a) / p a ^ 2| ≤ A₁ / δ + A * P / δ ^ 2 := by
    rw [show (f₁ a * p a - f a * p₁ a) / p a ^ 2 = f₁ a / p a - f a * p₁ a / p a ^ 2 by field_simp]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos p0]
      gcongr
    · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < p a ^ 2)]
      gcongr
  have kl : ∀ x : W, ‖x‖ ≤ Y → ‖Complex.I • pull p h a x‖ ≤ M / δ * Y := fun x hx => by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (pull_le q ha) hx (norm_nonneg _) (by positivity))
  have i0 := pair_le B hv hw
  constructor
  · rw [shared, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul e1 i0 (norm_nonneg _) (by positivity)
  · have i1 := pair_le B hv (kl _ hw)
    have i2 := pair_le B (x := -(Complex.I • pull p h a (v a))) (X := M / δ * Y) (by rw [norm_neg]; exact kl _ hv) hw
    have i3 : ‖⟪B (v a), B (Complex.I • pull p h a (w a))⟫_ℂ + ⟪B (-(Complex.I • pull p h a (v a))), B (w a)⟫_ℂ‖ ≤ 2 * (M / δ) * (‖B‖ ^ 2 * (Y * Y)) := by
      refine (norm_add_le _ _).trans ((add_le_add i1 i2).trans (le_of_eq ?_))
      ring
    rw [sharedS]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (add_le_add (mul_le_mul e2 i0 (norm_nonneg _) (by positivity)) (mul_le_mul e1 i3 (norm_nonneg _) (by positivity))).trans (le_of_eq ?_)
    field_simp

/-- How much a question can still find of both histories together. -/
noncomputable def mixing (T δ P M A A₁ : ℝ) : ℝ := 2 * (A / δ ^ 2) + T * (A₁ / δ ^ 2 + 2 * (A * P) / δ ^ 3 + 2 * (A * M) / δ ^ 3)

/-- **For a question that does not see the size with the sharpness `1 / K`, the two histories do not disturb each other.** -/
theorem apart (ab : α ≤ β) (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) {f f₁ : ℝ → ℝ} {A A₁ Y : ℝ} {v w : ℝ → W} (B : W →L[ℂ] W) (df : ∀ a ∈ Icc α β, HasDerivAt f (f₁ a) a) (cf : ContinuousOn f₁ (Icc α β)) (hf : ∀ a ∈ Icc α β, |f a| ≤ A) (hf₁ : ∀ a ∈ Icc α β, |f₁ a| ≤ A₁)
    (hv : ∀ a ∈ Icc α β, ‖v a‖ ≤ Y) (hw : ∀ a ∈ Icc α β, ‖w a‖ ≤ Y) (dv : ∀ a ∈ Icc α β, HasDerivAt v (-(Complex.I • pull p h a (v a))) a) (dw : ∀ a ∈ Icc α β, HasDerivAt w (Complex.I • pull p h a (w a)) a) :
    ‖∫ a in α..β, turn (2 * (K * σ a)) * shared p f B v w a‖ ≤ mixing (β - α) δ P M A A₁ * (‖B‖ ^ 2 * (Y * Y)) / (2 * K) := by
  have δ0 := q.δ0
  have lα := left_mem_Icc.mpr ab
  have P0 := (abs_nonneg _).trans (q.hP α lα)
  have A0 := (abs_nonneg _).trans (hf α lα)
  have A10 := (abs_nonneg _).trans (hf₁ α lα)
  have Y0 := (norm_nonneg _).trans (hv α lα)
  have M0 := (norm_nonneg _).trans (q.hM α lα)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ‖B‖ ^ 2 * (Y * Y) := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have cp₁ : ContinuousOn p₁ (Icc α β) := fun a ha => (q.dp₁ a ha).continuousAt.continuousWithinAt
  have cpp : ContinuousOn p (Icc α β) := fun a ha => (q.dp a ha).continuousAt.continuousWithinAt
  have cff : ContinuousOn f (Icc α β) := fun a ha => (df a ha).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Icc α β) := fun a ha => (dv a ha).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (Icc α β) := fun a ha => (dw a ha).continuousAt.continuousWithinAt
  have ck : ContinuousOn (pull p h) (Icc α β) := fun a ha => (pull_moves q ha).continuousAt.continuousWithinAt
  have pn : ∀ a ∈ Icc α β, p a ≠ 0 := fun a ha => (q.pos ha).ne'
  have c1 : ContinuousOn (fun a => B (v a)) (Icc α β) := B.continuous.comp_continuousOn cv
  have c2 : ContinuousOn (fun a => B (w a)) (Icc α β) := B.continuous.comp_continuousOn cw
  have c3 : ContinuousOn (fun a => B (Complex.I • pull p h a (w a))) (Icc α β) := B.continuous.comp_continuousOn ((ck.clm_apply cw).const_smul _)
  have c4 : ContinuousOn (fun a => B (-(Complex.I • pull p h a (v a)))) (Icc α β) := B.continuous.comp_continuousOn ((ck.clm_apply cv).const_smul _).neg
  have cF : ContinuousOn (sharedS p p₁ f f₁ (pull p h) B v w) (Icc α β) :=
    ((Complex.continuous_ofReal.comp_continuousOn (((cf.mul cpp).sub (cff.mul cp₁)).div (cpp.pow 2) fun a ha => pow_ne_zero 2 (pn a ha))).mul (c1.inner c2)).add
      ((Complex.continuous_ofReal.comp_continuousOn (cff.div cpp pn)).mul ((c1.inner c3).add (c4.inner c2)))
  refine (averages q.K0 δ0 ab q.low q.dσ q.dp (fun a ha => shared_moves B (pn a ha) (q.dp a ha) (df a ha) (dv a ha) (dw a ha)) cp₁ cF (A := A / δ ^ 2 * Z) (A₁ := (A₁ / δ ^ 2 + 2 * (A * P) / δ ^ 3 + 2 * (A * M) / δ ^ 3) * Z) (fun a ha => ?_) fun a ha => ?_).trans (le_of_eq ?_)
  · have s := (shared_le q B ha (hf a ha) (hf₁ a ha) (hv a ha) (hw a ha)).1
    rw [← hZ] at s
    have p0 := q.pos ha
    have d := q.low a ha
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p0]
    calc _ ≤ A / δ * Z / δ := div_le_div₀ (by positivity) s δ0 d
      _ = _ := by field_simp
  · obtain ⟨s, s'⟩ := shared_le q B ha (hf a ha) (hf₁ a ha) (hv a ha) (hw a ha)
    rw [← hZ] at s s'
    have p0 := q.pos ha
    have d := q.low a ha
    have cn : (p a : ℂ) ≠ 0 := by exact_mod_cast p0.ne'
    rw [show (sharedS p p₁ f f₁ (pull p h) B v w a * p a - shared p f B v w a * p₁ a) / (p a : ℂ) ^ 2 = sharedS p p₁ f f₁ (pull p h) B v w a / p a - shared p f B v w a * p₁ a / (p a : ℂ) ^ 2 by field_simp]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos p0]
    have a1 : ‖sharedS p p₁ f f₁ (pull p h) B v w a‖ / p a ≤ (A₁ / δ + A * P / δ ^ 2 + 2 * (A * M) / δ ^ 2) * Z / δ := div_le_div₀ (by positivity) s' δ0 d
    have a2 : ‖shared p f B v w a‖ * |p₁ a| / p a ^ 2 ≤ A / δ * Z * P / δ ^ 2 := div_le_div₀ (by positivity) (mul_le_mul s (q.hP a ha) (abs_nonneg _) (by positivity)) (by positivity) (pow_le_pow_left₀ δ0.le d 2)
    refine (add_le_add a1 a2).trans (le_of_eq ?_)
    field_simp
    ring
  · rw [mixing, ← hZ]
    ring

/-- The factor by which both parts together can grow. -/
noncomputable def growth (δ s L : ℝ) : ℝ := 3 * (s / δ) * Real.exp (4 * L + 1)

/-- The number in the error of the mixture. It contains neither `K` nor the state. -/
noncomputable def blur (δ P P₂ M M₁ s T L A A₁ : ℝ) : ℝ := 8 * (T * (A / δ)) * (√(growth δ s L) * √(number δ P P₂ M M₁ s T L)) + mixing T δ P M A A₁ * growth δ s L

/-- **Every state of the universe is, for questions about the content, a mixture of an expanding and a contracting universe.** `Ψ` is any solution of the equation without time. Ask any question `B` about the content and see the size through the smooth window `f`. The answer is the one of a mixture. In one part the content follows Schrödinger's equation while the universe expands, in the other one while it contracts. The error is of the order `1 / K`. The factor `1 / p` is the conformal time that the universe spends at a size. -/
theorem mixture (ab : α < β) (q : Calm K p p₁ p₂ σ l l₁ h h₁ α β δ P P₂ M M₁) (o : Timeless K p h α β Ψ G) {f f₁ : ℝ → ℝ} {A A₁ : ℝ} {v w : ℝ → W} (B : W →L[ℂ] W) (df : ∀ a ∈ Icc α β, HasDerivAt f (f₁ a) a) (cf : ContinuousOn f₁ (Icc α β)) (hf : ∀ a ∈ Icc α β, |f a| ≤ A) (hf₁ : ∀ a ∈ Icc α β, |f₁ a| ≤ A₁)
    (sv : v α = growing K p σ Ψ G α) (sw : w α = shrinking K p σ Ψ G α) (dv : ∀ a ∈ Icc α β, HasDerivAt v (-(Complex.I • pull p h a (v a))) a) (dw : ∀ a ∈ Icc α β, HasDerivAt w (Complex.I • pull p h a (w a)) a) :
    |(∫ a in α..β, f a * ‖B (Ψ a)‖ ^ 2) - ∫ a in α..β, f a / p a * (‖B (v a)‖ ^ 2 + ‖B (w a)‖ ^ 2)| ≤ blur δ P P₂ M M₁ (p α) (β - α) (l β - l α) A A₁ / K * ‖B‖ ^ 2 * weight (growing K p σ Ψ G) (shrinking K p σ Ψ G) α := by
  have K0 := q.K0
  have δ0 := q.δ0
  have lα : α ∈ Icc α β := left_mem_Icc.mpr ab.le
  have A0 := (abs_nonneg _).trans (hf α lα)
  obtain ⟨N, hN⟩ : ∃ N, N = weight (growing K p σ Ψ G) (shrinking K p σ Ψ G) α := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN, weight]; positivity
  obtain ⟨g, hg⟩ : ∃ g, g = growth δ (p α) (l β - l α) := ⟨_, rfl⟩
  have pα := q.pos lα
  have g0 : 0 ≤ g := by rw [hg, growth]; positivity
  have wl : ∀ a ∈ Icc α β, weight (growing K p σ Ψ G) (shrinking K p σ Ψ G) a ≤ g * N := fun a ha => by
    rw [hg, hN]
    exact weight_le q o ha
  have hx : ∀ a ∈ Icc α β, ‖growing K p σ Ψ G a‖ ≤ √(g * N) := fun a ha => Real.le_sqrt_of_sq_le ((first_le _ _ a).trans (wl a ha))
  have hy : ∀ a ∈ Icc α β, ‖shrinking K p σ Ψ G a‖ ≤ √(g * N) := fun a ha => Real.le_sqrt_of_sq_le ((second_le _ _ a).trans (wl a ha))
  have hv : ∀ a ∈ Icc α β, ‖v a‖ ≤ √(g * N) := fun a ha => by
    rw [same_norm (fun _ h => pull_self q h) dv ha, sv]
    exact hx α lα
  have hw : ∀ a ∈ Icc α β, ‖w a‖ ≤ √(g * N) := fun a ha => by
    rw [same_norm (k := fun a => -pull p h a) (fun a ha => by rw [map_neg, pull_self q ha]) (fun a ha => (dw a ha).congr_deriv (by rw [ContinuousLinearMap.neg_apply, smul_neg, neg_neg])) ha, sw]
    exact hy α lα
  obtain ⟨z, hz⟩ : ∃ z, z = number δ P P₂ M M₁ (p α) (β - α) (l β - l α) := ⟨_, rfl⟩
  have e1 : ∀ a ∈ Icc α β, ‖growing K p σ Ψ G a - v a‖ ≤ √(z / K ^ 2 * N) := fun a ha => Real.le_sqrt_of_sq_le (by
    rw [hz, hN]
    exact expands ab q o sv dv ha)
  have e2 : ∀ a ∈ Icc α β, ‖shrinking K p σ Ψ G a - w a‖ ≤ √(z / K ^ 2 * N) := fun a ha => Real.le_sqrt_of_sq_le (by
    rw [hz, hN]
    exact contracts ab q o sw dw ha)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = √(g * N) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = √(z / K ^ 2 * N) := ⟨_, rfl⟩
  rw [← hY] at hx hy hv hw
  rw [← hε] at e1 e2
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have two' : ∀ (θ : ℝ) (x y : W) (X : ℝ), ‖x‖ ≤ X → ‖y‖ ≤ X → ‖turn (-θ) • x + turn θ • y‖ ≤ 2 * X := fun θ x y X hx hy => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, turn_norm, turn_norm]
    linarith
  have point : ∀ a ∈ Icc α β, |(f a * ‖B (Ψ a)‖ ^ 2 - f a / p a * (‖B (v a)‖ ^ 2 + ‖B (w a)‖ ^ 2)) - 2 * (turn (2 * (K * σ a)) * shared p f B v w a).re| ≤ A / δ * (‖B‖ ^ 2 * (8 * Y * ε)) := fun a ha => by
    have p0 := q.pos ha
    have r2 : (√(p a))⁻¹ ^ 2 = (p a)⁻¹ := by rw [inv_pow, Real.sq_sqrt p0.le]
    have s := sum_is (K := K) σ Ψ G p0
    have b0 : ‖B (Ψ a)‖ ^ 2 = (p a)⁻¹ * ‖B (turn (-(K * σ a)) • growing K p σ Ψ G a + turn (K * σ a) • shrinking K p σ Ψ G a)‖ ^ 2 := by
      conv_lhs => rw [s, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, r2, mul_neg]
    have al := alike B (x := turn (-(K * σ a)) • growing K p σ Ψ G a + turn (K * σ a) • shrinking K p σ Ψ G a) (v := turn (-(K * σ a)) • v a + turn (K * σ a) • w a) (ε := 2 * ε) (Y := 2 * Y)
      (by
        rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
        exact two' _ _ _ _ (e1 a ha) (e2 a ha)) (two' _ _ _ _ (hx a ha) (hy a ha)) (two' _ _ _ _ (hv a ha) (hw a ha))
    have an := answer B (K * σ a) (v a) (w a)
    have sh : (turn (2 * (K * σ a)) * shared p f B v w a).re = f a / p a * (turn (2 * (K * σ a)) * ⟪B (v a), B (w a)⟫_ℂ).re := by
      rw [shared, mul_left_comm, Complex.re_ofReal_mul]
    rw [an] at al
    rw [b0, sh, show ∀ X : ℝ, f a * ((p a)⁻¹ * X) - f a / p a * (‖B (v a)‖ ^ 2 + ‖B (w a)‖ ^ 2) - 2 * (f a / p a * (turn (2 * (K * σ a)) * ⟪B (v a), B (w a)⟫_ℂ).re) = f a / p a * (X - (‖B (v a)‖ ^ 2 + ‖B (w a)‖ ^ 2 + 2 * (turn (2 * (K * σ a)) * ⟪B (v a), B (w a)⟫_ℂ).re)) from fun X => by ring, abs_mul, abs_div, abs_of_pos p0]
    refine mul_le_mul (div_le_div₀ A0 (hf a ha) δ0 (q.low a ha)) (al.trans (le_of_eq (by ring))) (abs_nonneg _) (by positivity)
  have pn : ∀ a ∈ Icc α β, p a ≠ 0 := fun a ha => (q.pos ha).ne'
  have cpp : ContinuousOn p (uIcc α β) := by rw [uIcc_of_le ab.le]; exact fun a ha => (q.dp a ha).continuousAt.continuousWithinAt
  have cff : ContinuousOn f (uIcc α β) := by rw [uIcc_of_le ab.le]; exact fun a ha => (df a ha).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (uIcc α β) := by rw [uIcc_of_le ab.le]; exact fun a ha => (dv a ha).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (uIcc α β) := by rw [uIcc_of_le ab.le]; exact fun a ha => (dw a ha).continuousAt.continuousWithinAt
  have cΨ : ContinuousOn Ψ (uIcc α β) := by rw [uIcc_of_le ab.le]; exact fun a ha => (o.slope a ha).continuousAt.continuousWithinAt
  have cσ : ContinuousOn σ (uIcc α β) := by rw [uIcc_of_le ab.le]; exact fun a ha => (q.dσ a ha).continuousAt.continuousWithinAt
  have cs : ContinuousOn (shared p f B v w) (uIcc α β) := by rw [uIcc_of_le ab.le]; exact fun a ha => (shared_moves (k := pull p h) B (pn a ha) (q.dp a ha) (df a ha) (dv a ha) (dw a ha)).continuousAt.continuousWithinAt
  have ct : ContinuousOn (fun a => turn (2 * (K * σ a))) (uIcc α β) := by
    have := (Lawstands.turn_cont (2 * K)).comp_continuousOn cσ
    refine this.congr fun a _ => ?_
    show turn _ = turn _
    rw [mul_assoc]
  have i1 : IntervalIntegrable (fun a => f a * ‖B (Ψ a)‖ ^ 2) volume α β := (cff.mul ((B.continuous.comp_continuousOn cΨ).norm.pow 2)).intervalIntegrable
  have i2 : IntervalIntegrable (fun a => f a / p a * (‖B (v a)‖ ^ 2 + ‖B (w a)‖ ^ 2)) volume α β :=
    ((cff.div cpp (by rw [uIcc_of_le ab.le]; exact pn)).mul (((B.continuous.comp_continuousOn cv).norm.pow 2).add ((B.continuous.comp_continuousOn cw).norm.pow 2))).intervalIntegrable
  have i3 : IntervalIntegrable (fun a => turn (2 * (K * σ a)) * shared p f B v w a) volume α β := (ct.mul cs).intervalIntegrable
  have i4 : IntervalIntegrable (fun a => 2 * (turn (2 * (K * σ a)) * shared p f B v w a).re) volume α β := (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (ct.mul cs))).intervalIntegrable
  have re : ∫ a in α..β, 2 * (turn (2 * (K * σ a)) * shared p f B v w a).re = 2 * (∫ a in α..β, turn (2 * (K * σ a)) * shared p f B v w a).re := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact Complex.reCLM.intervalIntegral_comp_comm i3
  have first : ‖∫ a in α..β, ((f a * ‖B (Ψ a)‖ ^ 2 - f a / p a * (‖B (v a)‖ ^ 2 + ‖B (w a)‖ ^ 2)) - 2 * (turn (2 * (K * σ a)) * shared p f B v w a).re)‖ ≤ A / δ * (‖B‖ ^ 2 * (8 * Y * ε)) * |β - α| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun a ha => ?_
    rw [uIoc_of_le ab.le] at ha
    exact point a (Ioc_subset_Icc_self ha)
  rw [intervalIntegral.integral_sub (i1.sub i2) i4, intervalIntegral.integral_sub i1 i2, re, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ab)] at first
  have second := (Complex.abs_re_le_norm _).trans (apart ab.le q B df cf hf hf₁ hv hw dv dw)
  have YY : Y * Y = g * N := by rw [hY, Real.mul_self_sqrt (by positivity)]
  have Yε : Y * ε = √g * √z * N / K := by
    rw [hY, hε, Real.sqrt_mul g0, show z / K ^ 2 * N = z * (N / K ^ 2) by ring, Real.sqrt_mul' _ (by positivity), Real.sqrt_div N0, Real.sqrt_sq K0.le]
    have := Real.mul_self_sqrt N0
    calc _ = √g * √z * (√N * √N) / K := by ring
      _ = _ := by rw [this]
  rw [← hN, blur, ← hg, ← hz]
  calc _ ≤ A / δ * (‖B‖ ^ 2 * (8 * Y * ε)) * (β - α) + 2 * (mixing (β - α) δ P M A A₁ * (‖B‖ ^ 2 * (Y * Y)) / (2 * K)) := by
        have a1 := abs_le.mp first
        have a2 := abs_le.mp second
        rw [abs_le]
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    _ = 8 * ((β - α) * (A / δ)) * ‖B‖ ^ 2 * (Y * ε) + mixing (β - α) δ P M A A₁ * ‖B‖ ^ 2 * (Y * Y) / K := by
        field_simp
    _ = _ := by
        rw [YY, Yε]
        ring

#print axioms alike
#print axioms answer
#print axioms averages
#print axioms same_norm
#print axioms shared_moves
#print axioms pair_le
#print axioms shared_le
#print axioms apart
#print axioms mixture
end Twohistories
