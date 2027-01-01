import Marked
import Joined
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/- **A quantum state follows a classical path.** The energy is the operator of a real function `G` of finitely many modes. The classical motion has the velocity `i G' k` for the mode `k`. Take any path of the modes and the state at its first point. The mean square distance between the modes of the moving state and the path obeys the same inequality as the square distance between a classical motion and the path, without any small rest. So if every classical motion that starts near the path stays near it, then the quantum state stays near it. -/
namespace Followed
open MeasureTheory Filter Topology Fading Portrait Answers Marked Joined
open scoped InnerProductSpace ComplexConjugate

section flow
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Nothing moves. -/
def rest (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] : Motion V where
  go _ := LinearIsometry.id
  zero _ := rfl
  add _ _ _ := rfl
  flows _ := continuous_const

variable [CompleteSpace V] (B : V →L[ℂ] V) (hB : IsSelfAdjoint B)

/-- The motion with a bounded energy. -/
noncomputable def driven : Motion V := (rest V).join B hB

theorem driven_moves (x : V) (t : ℝ) : HasDerivAt (fun t => (driven B hB).go t x) (-Complex.I • B ((driven B hB).go t x)) t := (rest V).turned_moves B x t

theorem driven_one {y : ℝ → V} (h : ∀ t, HasDerivAt y (-Complex.I • B (y t)) t) (t : ℝ) : y t = (driven B hB).go t (y 0) :=
  (rest V).obeys_one B hB h (driven_moves B hB (y 0)) ((driven B hB).zero (y 0)).symm t
end flow

section pair
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The flow of a bounded operator stays in each closed subspace that the operator does not leave. -/
theorem stays (A : V →L[ℂ] V) (M : Submodule ℂ V) (cM : IsClosed (M : Set V)) (h : ∀ x ∈ M, A x ∈ M) {x₀ : V} (hx : x₀ ∈ M) : ∃ x : ℝ → V, x 0 = x₀ ∧ ∀ t, x t ∈ M ∧ HasDerivAt x (A (x t)) t := by
  refine ⟨fun t => NormedSpace.exp ℂ ((t : ℂ) • A) x₀, ?_, fun t => ⟨?_, ?_⟩⟩
  · show NormedSpace.exp ℂ (((0 : ℝ) : ℂ) • A) x₀ = _
    rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply]
  · have p : ∀ n : ℕ, (((t : ℂ) • A) ^ n) x₀ ∈ M := fun n => by
      induction n with
      | zero => simpa using hx
      | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_apply]
        exact M.smul_mem _ (h _ ih)
    have s := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)
    have s' := (ContinuousLinearMap.apply ℂ V x₀).hasSum s
    exact cM.mem_of_tendsto s' (Eventually.of_forall fun u => M.sum_mem fun n _ => M.smul_mem _ (p n))
  · have a := HasDerivAt.scomp t (hasDerivAt_exp_smul_const' (𝕂 := ℂ) A (t : ℂ)) Complex.ofRealCLM.hasDerivAt
    have b := ((ContinuousLinearMap.apply ℂ V x₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t a
    refine b.congr_deriv ?_
    show ((1 : ℝ) : ℂ) • (A * NormedSpace.exp ℂ ((t : ℂ) • A)) x₀ = _
    rw [Complex.ofReal_one, one_smul]
    rfl

/-- The same for two states, where the first one acts on the second. -/
theorem pairs (T D : V →L[ℂ] V) (M : Submodule ℂ (V × V)) (cM : IsClosed (M : Set (V × V))) (h : ∀ x y, (x, y) ∈ M → (-Complex.I • T x, -Complex.I • T y + Complex.I • D x) ∈ M) {x₀ y₀ : V} (hx : (x₀, y₀) ∈ M) :
    ∃ x y : ℝ → V, x 0 = x₀ ∧ y 0 = y₀ ∧ ∀ t, (x t, y t) ∈ M ∧ HasDerivAt x (-Complex.I • T (x t)) t ∧ HasDerivAt y (-Complex.I • T (y t) + Complex.I • D (x t)) t := by
  let A : (V × V) →L[ℂ] (V × V) := (-Complex.I • (T.comp (ContinuousLinearMap.fst ℂ _ _))).prod (-Complex.I • (T.comp (ContinuousLinearMap.snd ℂ _ _)) + Complex.I • (D.comp (ContinuousLinearMap.fst ℂ _ _)))
  obtain ⟨p, p0, hp⟩ := stays A M cM (fun q hq => h q.1 q.2 hq) hx
  refine ⟨fun t => (p t).1, fun t => (p t).2, congrArg Prod.fst p0, congrArg Prod.snd p0, fun t => ⟨(hp t).1, ?_, ?_⟩⟩
  · exact (hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt t (hp t).2
  · exact (hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt t (hp t).2
end pair

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : (ι → ℂ) → ℂ} {G' : ι → (ι → ℂ) → ℂ} (hG : Mild G) (h : Slopes G G') (real : ∀ z, conj (G z) = G z)

/-- The motion whose energy is the operator of `G`. -/
noncomputable def course : Motion (State ι) := driven (seen G hG) (seen_self hG real)

/-- **The mode factor moves with the state.** -/
theorem carried {k : ι} {x₀ y₀ : State ι} (m : Mark k x₀ y₀) : ∃ y : ℝ → State ι, y 0 = y₀ ∧ ∀ t, Mark k ((course hG real).go t x₀) (y t) ∧
    HasDerivAt y (-Complex.I • seen G hG (y t) + Complex.I • seen (G' k) (h.mild k) ((course hG real).go t x₀)) t := by
  let M : Submodule ℂ (State ι × State ι) :=
    { carrier := {p | Mark k p.1 p.2}
      add_mem' := fun {p q} hp hq w => by
        show ⟪point w, p.2 + q.2⟫_ℂ = w k * ⟪point w, p.1 + q.1⟫_ℂ
        rw [inner_add_right, inner_add_right, mul_add]
        exact congrArg₂ _ (hp w) (hq w)
      zero_mem' := fun w => by
        show ⟪point w, (0 : State ι)⟫_ℂ = w k * ⟪point w, (0 : State ι)⟫_ℂ
        rw [inner_zero_right, mul_zero]
      smul_mem' := fun a p hp w => by
        show ⟪point w, a • p.2⟫_ℂ = w k * ⟪point w, a • p.1⟫_ℂ
        rw [inner_smul_right, inner_smul_right, mul_left_comm]
        exact congrArg _ (hp w) }
  have cM : IsClosed (M : Set (State ι × State ι)) := by
    have e : (M : Set (State ι × State ι)) = ⋂ w : ι → ℂ, {p | ⟪point w, p.2⟫_ℂ = w k * ⟪point w, p.1⟫_ℂ} := by
      ext p
      simp only [Set.mem_iInter]
      exact Iff.rfl
    rw [e]
    exact isClosed_iInter fun w => isClosed_eq (continuous_const.inner continuous_snd) (continuous_const.mul (continuous_const.inner continuous_fst))
  obtain ⟨x, y, x0, y0, q⟩ := pairs (seen G hG) (seen (G' k) (h.mild k)) M cM (fun x y hp w => by
    have s := mark_seen hG h hp w
    show ⟪point w, -Complex.I • seen G hG y + Complex.I • seen (G' k) (h.mild k) x⟫_ℂ = w k * ⟪point w, -Complex.I • seen G hG x⟫_ℂ
    have s' : ⟪point w, seen G hG y⟫_ℂ - ⟪point w, seen (G' k) (h.mild k) x⟫_ℂ = w k * ⟪point w, seen G hG x⟫_ℂ := (inner_sub_right _ _ _).symm.trans s
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
    linear_combination -Complex.I * s') (x₀ := x₀) (y₀ := y₀) m
  have e : ∀ t, x t = (course hG real).go t x₀ := fun t => by
    rw [← x0]
    exact driven_one _ (seen_self hG real) (fun t => (q t).2.1) t
  refine ⟨y, y0, fun t => ⟨?_, ?_⟩⟩
  · rw [← e]
    exact (q t).1
  · rw [← e]
    exact (q t).2.2

omit [DecidableEq ι] in
theorem pair_in {F : (ι → ℂ) → ℂ} (hF : Mild F) (x y : State ι) : Integrable (fun z => conj (look x z) * (F z * look y z)) (area ι) := by
  have m := times_in hF (y : Canvas ι)
  refine (L2.integrable_inner (𝕜 := ℂ) (x : Canvas ι) (m.toLp _)).congr ?_
  filter_upwards [m.coeFn_toLp, look_is x, look_is y] with z h1 h2 h3
  rw [RCLike.inner_apply, h1, h2, h3, mul_comm]

/-- The mean square distance from the numbers `a`, with a weight for each mode. -/
noncomputable def astray (ω : ι → ℝ) (a : ι → ℂ) (x : State ι) : ℝ := ∫ z, (∑ k, ω k * ‖z k - a k‖ ^ 2) * ‖look x z‖ ^ 2 ∂(area ι)

omit [DecidableEq ι] in
theorem apart {k : ι} {x y : State ι} (m : Mark k x y) (a : ℂ) (z : ι → ℂ) : look (y - a • x) z = (z k - a) * look x z := by
  show ⟪point z, y - a • x⟫_ℂ = _
  rw [inner_sub_right, inner_smul_right]
  show look y z - a * look x z = _
  rw [m z]
  ring

omit [DecidableEq ι] in
theorem astray_is {ω : ι → ℝ} {a : ι → ℂ} {x : State ι} {y : ι → State ι} (m : ∀ k, Mark k x (y k)) :
    Integrable (fun z => (∑ k, ω k * ‖z k - a k‖ ^ 2) * ‖look x z‖ ^ 2) (area ι) ∧ astray ω a x = ∑ k, ω k * ‖y k - a k • x‖ ^ 2 := by
  have i : ∀ k, Integrable (fun z => ω k * ‖look (y k - a k • x) z‖ ^ 2) (area ι) := fun k => (look_square _).const_mul _
  have e : (fun z => (∑ k, ω k * ‖z k - a k‖ ^ 2) * ‖look x z‖ ^ 2) = fun z => ∑ k, ω k * ‖look (y k - a k • x) z‖ ^ 2 := funext fun z => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [apart (m k), norm_mul]
    ring
  rw [astray, e]
  refine ⟨integrable_finset_sum _ fun k _ => i k, ?_⟩
  rw [integral_finset_sum _ fun k _ => i k]
  exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul, ← state_norm]

omit [DecidableEq ι] in
/-- How fast the distance of one mode changes, as a mean value. -/
theorem speeds {k : ι} {H : (ι → ℂ) → ℂ} (hH : Mild H) {x y : State ι} (m : Mark k x y) (a a' : ℂ) :
    Integrable (fun z => (conj (z k - a) * (Complex.I * H z - a')).re * ‖look x z‖ ^ 2) (area ι) ∧
    (⟪y - a • x, Complex.I • seen H hH x - a' • x⟫_ℂ).re = ∫ z, (conj (z k - a) * (Complex.I * H z - a')).re * ‖look x z‖ ^ 2 ∂(area ι) := by
  set e := y - a • x with he
  have i1 : Integrable (fun z => Complex.I * (conj (look e z) * (H z * look x z))) (area ι) := (pair_in hH e x).const_mul Complex.I
  have i2 : Integrable (fun z => a' * (conj (look e z) * look x z)) (area ι) := by
    have := (pair_in (F := fun _ => 1) ⟨continuous_const, 1, fun _ => norm_one.le⟩ e x).const_mul a'
    simpa only [one_mul] using this
  have s : ∀ z, Complex.I * (conj (look e z) * (H z * look x z)) - a' * (conj (look e z) * look x z) = (conj (z k - a) * (Complex.I * H z - a')) * ((‖look x z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    have r : ((‖look x z‖ ^ 2 : ℝ) : ℂ) = conj (look x z) * look x z := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [he, apart m, map_mul, r]
    ring
  have i4 : Integrable (fun z => (conj (z k - a) * (Complex.I * H z - a')) * ((‖look x z‖ ^ 2 : ℝ) : ℂ)) (area ι) := (i1.sub i2).congr (Eventually.of_forall s)
  have r : ∀ z, ((conj (z k - a) * (Complex.I * H z - a')) * ((‖look x z‖ ^ 2 : ℝ) : ℂ)).re = (conj (z k - a) * (Complex.I * H z - a')).re * ‖look x z‖ ^ 2 := fun z => Complex.re_mul_ofReal _ _
  refine ⟨i4.re.congr (Eventually.of_forall r), ?_⟩
  have w : ⟪e, Complex.I • seen H hH x - a' • x⟫_ℂ = ∫ z, (conj (z k - a) * (Complex.I * H z - a')) * ((‖look x z‖ ^ 2 : ℝ) : ℂ) ∂(area ι) := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, seen_inner, state_inner, ← integral_const_mul, ← integral_const_mul]
    exact (integral_sub i1 i2).symm.trans (integral_congr_ae (Eventually.of_forall s))
  rw [w]
  exact (integral_re i4).symm.trans (integral_congr_ae (Eventually.of_forall r))

/-- From an inequality for the change to a bound at all times. -/
theorem grows {f f' : ℝ → ℝ} {C δ Z : ℝ} (C0 : 0 ≤ C) (δ0 : 0 ≤ δ) (d : ∀ t, HasDerivAt f (f' t) t) (le : ∀ t, 0 ≤ t → t ≤ Z → f' t ≤ C * f t + δ) {t : ℝ} (t0 : 0 ≤ t) (tZ : t ≤ Z) : f t ≤ Real.exp (C * t) * (f 0 + δ * t) := by
  let g : ℝ → ℝ := fun t => Real.exp (-(C * t)) * f t - δ * t
  have dg : ∀ t, HasDerivAt g (Real.exp (-(C * t)) * (f' t - C * f t) - δ) t := fun t => by
    have a : HasDerivAt (fun t : ℝ => Real.exp (-(C * t))) (Real.exp (-(C * t)) * -(C * 1)) t := (((hasDerivAt_id t).const_mul C).neg).exp
    refine ((a.mul (d t)).sub ((hasDerivAt_id t).const_mul δ)).congr_deriv (by ring)
  have an : AntitoneOn g (Set.Icc 0 Z) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t _ => (dg t).continuousAt.continuousWithinAt) (fun t _ => (dg t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(dg t).deriv]
    have l := le t ht.1.le ht.2.le
    have e1 : Real.exp (-(C * t)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg C0 ht.1.le))
    have e0 := Real.exp_pos (-(C * t))
    nlinarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr l) e0.le, mul_le_mul_of_nonneg_right e1 δ0]
  have q := an ⟨le_refl _, t0.trans tZ⟩ ⟨t0, tZ⟩ t0
  simp only [g, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero] at q
  have e : Real.exp (C * t) * Real.exp (-(C * t)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc f t = Real.exp (C * t) * (Real.exp (-(C * t)) * f t) := by rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

include h in
/-- **The quantum state follows the path.** If for all numbers of the modes the classical motion leaves the path at most at the rate `C`, up to `δ`, then the mean square distance of the moving state from the path is at most what this gives for a start with the least spread. -/
theorem followed {ω : ι → ℝ} (ω0 : ∀ k, 0 ≤ ω k) {a a' : ℝ → ι → ℂ} (d : ∀ k t, HasDerivAt (fun t => a t k) (a' t k) t) {C δ Z : ℝ} (C0 : 0 ≤ C) (δ0 : 0 ≤ δ)
    (le : ∀ t, 0 ≤ t → t ≤ Z → ∀ z : ι → ℂ, ∑ k, ω k * (2 * (conj (z k - a t k) * (Complex.I * G' k z - a' t k)).re) ≤ C * (∑ k, ω k * ‖z k - a t k‖ ^ 2) + δ) {t : ℝ} (t0 : 0 ≤ t) (tZ : t ≤ Z) :
    Integrable (fun z => (∑ k, ω k * ‖z k - a t k‖ ^ 2) * ‖look ((course hG real).go t (point (a 0))) z‖ ^ 2) (area ι) ∧
    astray ω (a t) ((course hG real).go t (point (a 0))) ≤ Real.exp (C * t) * ((∑ k, ω k) * spread ι + δ * t) := by
  choose y₀ m₀ s₀ using fun k => mark_point k (a 0)
  choose y y0 yy using fun k => carried hG h real (m₀ k)
  set x : ℝ → State ι := fun t => (course hG real).go t (point (a 0))
  have xd : ∀ t, HasDerivAt x (-Complex.I • seen G hG (x t)) t := fun t => driven_moves _ _ _ t
  have n1 : ∀ t, ∫ z, ‖look (x t) z‖ ^ 2 ∂(area ι) = 1 := fun t => by
    rw [← state_norm, (course hG real).go t |>.norm_map]
    have o := own (point (a 0))
    have o' : ⟪point (a 0), point (a 0)⟫_ℂ = bell (a 0) (a 0) := drawn_drawn _ _
    have o'' : ‖bell (a 0) (a 0)‖ ^ 2 = 1 := by rw [bell_size, sub_self]; simp [square]
    rw [← o', o, Complex.norm_real, Real.norm_eq_abs, sq_abs] at o''
    exact (pow_eq_one_iff_of_nonneg (sq_nonneg _) two_ne_zero).mp o''
  have m : ∀ t k, Mark k (x t) (y k t) := fun t k => (yy k t).1
  let f : ℝ → ℝ := fun t => astray ω (a t) (x t)
  let e : ℝ → ι → State ι := fun t k => y k t - a t k • x t
  let q : ℝ → ι → ℝ := fun t k => 2 * (⟪e t k, Complex.I • seen (G' k) (h.mild k) (x t) - a' t k • x t⟫_ℂ).re
  have ed : ∀ t k, HasDerivAt (fun t => ‖e t k‖ ^ 2) (q t k) t := fun t k => by
    have d1 : HasDerivAt (fun t => e t k) (-Complex.I • seen G hG (e t k) + (Complex.I • seen (G' k) (h.mild k) (x t) - a' t k • x t)) t := by
      refine ((yy k t).2.sub ((d k t).smul (xd t))).congr_deriv ?_
      simp only [e, map_sub, map_smul, smul_sub, smul_comm (a t k)]
      abel
    have d2 := (Complex.reCLM.hasFDerivAt (x := ⟪e t k, e t k⟫_ℂ)).comp_hasDerivAt t (d1.inner ℂ d1)
    have eq : ∀ s, (⟪e s k, e s k⟫_ℂ).re = ‖e s k‖ ^ 2 := fun s => by rw [own, Complex.ofReal_re]
    refine (d2.congr_of_eventuallyEq (Eventually.of_forall fun s => (eq s).symm)).congr_deriv ?_
    show (⟪e t k, -Complex.I • seen G hG (e t k) + (Complex.I • seen (G' k) (h.mild k) (x t) - a' t k • x t)⟫_ℂ + ⟪-Complex.I • seen G hG (e t k) + (Complex.I • seen (G' k) (h.mild k) (x t) - a' t k • x t), e t k⟫_ℂ).re = _
    have c1 : (⟪-Complex.I • seen G hG (e t k), e t k⟫_ℂ).re = -(⟪e t k, -Complex.I • seen G hG (e t k)⟫_ℂ).re := by
      have sy : ⟪seen G hG (e t k), e t k⟫_ℂ = ⟪e t k, seen G hG (e t k)⟫_ℂ := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (seen_self hG real) _ _
      rw [inner_smul_left, inner_smul_right, sy]
      simp
    have c2 : ∀ u v : State ι, (⟪u, v⟫_ℂ).re = (⟪v, u⟫_ℂ).re := fun u v => by rw [← inner_conj_symm, Complex.conj_re]
    simp only [q, inner_add_left, inner_add_right, Complex.add_re, c1]
    rw [c2 (Complex.I • seen (G' k) (h.mild k) (x t) - a' t k • x t)]
    ring
  have fe : f = fun t => ∑ k, ω k * ‖e t k‖ ^ 2 := funext fun t => (astray_is (m t)).2
  have fd : ∀ t, HasDerivAt f (∑ k, ω k * q t k) t := fun t => by
    rw [fe]
    exact HasDerivAt.fun_sum fun k _ => (ed t k).const_mul _
  have qi : ∀ t k, Integrable (fun z => ω k * (2 * (conj (z k - a t k) * (Complex.I * G' k z - a' t k)).re) * ‖look (x t) z‖ ^ 2) (area ι) ∧ ω k * q t k = ∫ z, ω k * (2 * (conj (z k - a t k) * (Complex.I * G' k z - a' t k)).re) * ‖look (x t) z‖ ^ 2 ∂(area ι) := fun t k => by
    obtain ⟨i, w⟩ := speeds (h.mild k) (m t k) (a t k) (a' t k)
    have s : ∀ z : ι → ℂ, ω k * 2 * ((conj (z k - a t k) * (Complex.I * G' k z - a' t k)).re * ‖look (x t) z‖ ^ 2) = ω k * (2 * (conj (z k - a t k) * (Complex.I * G' k z - a' t k)).re) * ‖look (x t) z‖ ^ 2 := fun z => by ring
    refine ⟨(i.const_mul (ω k * 2)).congr (Eventually.of_forall s), ?_⟩
    rw [← integral_congr_ae (Eventually.of_forall s), integral_const_mul, ← w, mul_assoc]
  refine ⟨(astray_is (m t)).1, ?_⟩
  refine (grows C0 δ0 fd (fun t t0 tZ => ?_) t0 tZ).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (Real.exp_pos _).le)
  · have ii := (astray_is (ω := ω) (a := a t) (m t)).1
    calc ∑ k, ω k * q t k = ∫ z, (∑ k, ω k * (2 * (conj (z k - a t k) * (Complex.I * G' k z - a' t k)).re)) * ‖look (x t) z‖ ^ 2 ∂(area ι) := by
          simp only [Finset.sum_mul]
          rw [integral_finset_sum _ fun k _ => (qi t k).1]
          exact Finset.sum_congr rfl fun k _ => (qi t k).2
      _ ≤ ∫ z, (C * ((∑ k, ω k * ‖z k - a t k‖ ^ 2) * ‖look (x t) z‖ ^ 2) + δ * ‖look (x t) z‖ ^ 2) ∂(area ι) := by
          refine integral_mono ?_ ((ii.const_mul C).add ((look_square _).const_mul δ)) fun z => ?_
          · simp only [Finset.sum_mul]
            exact integrable_finset_sum _ fun k _ => (qi t k).1
          · have := mul_le_mul_of_nonneg_right (le t t0 tZ z) (sq_nonneg ‖look (x t) z‖)
            show _ ≤ C * _ + δ * _
            linarith
      _ = C * f t + δ := by
          rw [integral_add (ii.const_mul C) ((look_square _).const_mul δ), integral_const_mul, integral_const_mul, n1, mul_one]
          rfl
  · rw [fe, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (ω0 k)
    show ‖y k 0 - a 0 k • (course hG real).go 0 (point (a 0))‖ ^ 2 ≤ _
    rw [y0, (course hG real).zero]
    exact s₀ k

#print axioms driven_moves
#print axioms driven_one
#print axioms stays
#print axioms pairs
#print axioms carried
#print axioms pair_in
#print axioms apart
#print axioms astray_is
#print axioms speeds
#print axioms grows
#print axioms followed
end Followed
