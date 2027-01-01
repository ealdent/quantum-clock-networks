import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- A symmetric operator that is real for a conjugation extends to the generator of a strongly continuous group of isometries, and that generator is closed. The Cayley transform of the operator is extended to a unitary `W`, and the group is the limit of the groups of the bounded skew operators `(1 - r W)⁻¹ - (1 - r W⁻¹)⁻¹` as `r → 1`. -/
namespace Generate
open Complex Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]

section cayley
open Submodule

/-- Two linear maps with dense ranges and the same norms differ by a unitary. -/
theorem exists_unitary {M : Type*} [AddCommGroup M] [Module ℂ M] (a b : M →ₗ[ℂ] J) (iso : ∀ m, ‖a m‖ = ‖b m‖) (da : DenseRange a) (db : DenseRange b) :
    ∃ W : J ≃ₗᵢ[ℂ] J, ∀ m, W (a m) = b m := by
  letI : SeminormedAddCommGroup M := SeminormedAddCommGroup.induced M J a
  letI : NormedSpace ℂ M := NormedSpace.induced ℂ M J a
  have na (m) : ‖a m‖ = ‖m‖ := rfl
  have nb (m) : ‖b m‖ = ‖m‖ := (iso m).symm
  let a' : M →ₗᵢ[ℂ] J := ⟨a, na⟩
  let b' : M →ₗᵢ[ℂ] J := ⟨b, nb⟩
  let W : J →L[ℂ] J := b'.toContinuousLinearMap.extend a'.toContinuousLinearMap da a'.isometry.isUniformInducing
  let W' : J →L[ℂ] J := a'.toContinuousLinearMap.extend b'.toContinuousLinearMap db b'.isometry.isUniformInducing
  have hW (m) : W (a m) = b m := ContinuousLinearMap.extend_eq _ _ da a'.isometry.isUniformInducing m
  have hW' (m) : W' (b m) = a m := ContinuousLinearMap.extend_eq _ _ db b'.isometry.isUniformInducing m
  refine ⟨⟨LinearEquiv.ofLinear W.toLinearMap W'.toLinearMap ?_ ?_, fun x => ?_⟩, hW⟩
  · ext x; exact db.induction_on (p := fun x => W (W' x) = x) x (isClosed_eq (by fun_prop) continuous_id) fun m => by simp only [hW', hW]
  · ext x; exact da.induction_on (p := fun x => W' (W x) = x) x (isClosed_eq (by fun_prop) continuous_id) fun m => by simp only [hW, hW']
  · exact da.induction_on (p := fun x => ‖W x‖ = ‖x‖) x (isClosed_eq (by fun_prop) continuous_norm) fun m => by simp only [hW, iso]

section real
variable {K : J → J} (Kadd : ∀ x y, K (x + y) = K x + K y) (Ksmul : ∀ (z : ℂ) x, K (z • x) = conj z • K x) (Knorm : ∀ x, ‖K x‖ = ‖x‖)
include Kadd Ksmul Knorm

omit [CompleteSpace J] in
theorem inner_K (x y : J) : ⟪K x, K y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have sub (x y) : K (x - y) = K x - K y := by have := Ksmul (-1) y; simp at this; rw [sub_eq_add_neg, Kadd, this, ← sub_eq_add_neg]
  rw [← inner_conj_symm y x, inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four x y]
  have h1 : K x - I • K y = K (x + I • y) := by rw [Kadd, Ksmul]; simp [sub_eq_add_neg]
  have h2 : K x + I • K y = K (x - I • y) := by rw [sub, Ksmul]; simp
  simp only [RCLike.I_to_complex, h1, h2, ← sub, ← Kadd, Knorm]
  simp only [map_div₀, map_add, map_sub, map_mul, map_pow, conj_ofReal, conj_I, coe_algebraMap, Complex.conj_ofNat]; ring

omit [CompleteSpace J] in
/-- An antiunitary map between two closed subspaces carries an orthonormal basis to an orthonormal basis. -/
theorem exists_frames {L : J → J} (KL : ∀ x, K (L x) = x) (P Q : Submodule ℂ J) [CompleteSpace P] (hP : ∀ x ∈ P, K x ∈ Q) (hQ : ∀ x ∈ Q, L x ∈ P) :
    ∃ (w : Set P) (a b : (w →₀ ℂ) →ₗ[ℂ] J), (∀ c, ‖a c‖ = ‖b c‖) ∧ LinearMap.range a ≤ P ∧ LinearMap.range b ≤ Q ∧ (∀ z ∈ P, z ∈ (LinearMap.range a)ᗮ → z = 0) ∧ ∀ z ∈ Q, z ∈ (LinearMap.range b)ᗮ → z = 0 := by
  obtain ⟨w, -, on, mx⟩ := exists_maximal_orthonormal (orthonormal_empty ℂ P)
  rw [maximal_orthonormal_iff_orthogonalComplement_eq_bot on] at mx
  let e : w → J := fun i => ((i : P) : J)
  have oe : Orthonormal ℂ e := on.comp_linearIsometry P.subtypeₗᵢ
  have of : Orthonormal ℂ fun i => K (e i) := by
    classical
    rw [orthonormal_iff_ite] at oe ⊢; intro i j
    rw [inner_K Kadd Ksmul Knorm, oe]; simp only [eq_comm]
  have tot (z) (hz : z ∈ P) (h : ∀ i, ⟪e i, z⟫_ℂ = 0) : z = 0 := by
    have : (⟨z, hz⟩ : P) ∈ (span ℂ w)ᗮ := by
      rw [mem_orthogonal]; intro u hu
      induction hu using span_induction with
      | mem x hx => exact h ⟨x, hx⟩
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    rw [mx, Submodule.mem_bot] at this; exact congrArg Subtype.val this
  refine ⟨w, Finsupp.linearCombination ℂ e, Finsupp.linearCombination ℂ fun i => K (e i), fun c => ?_, ?_, ?_, fun z hz h => tot z hz fun i => ?_, fun z hz h => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← ofReal_inj]; push_cast
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Finsupp.linearCombination ℂ e c)
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (Finsupp.linearCombination ℂ (fun i => K (e i)) c)
    rw [oe.inner_finsupp_eq_sum_left] at h1; rw [of.inner_finsupp_eq_sum_left] at h2
    exact h1.symm.trans h2
  · rw [Finsupp.range_linearCombination, span_le]; rintro _ ⟨i, rfl⟩; exact (i : P).2
  · rw [Finsupp.range_linearCombination, span_le]; rintro _ ⟨i, rfl⟩; exact hP _ (i : P).2
  · exact (mem_orthogonal _ _).mp h _ (by rw [Finsupp.range_linearCombination]; exact subset_span ⟨i, rfl⟩)
  · have : L z = 0 := tot _ (hQ z hz) fun i => by
      have := (mem_orthogonal _ _).mp h (K (e i)) (by rw [Finsupp.range_linearCombination]; exact subset_span ⟨i, rfl⟩)
      rw [← inner_K Kadd Ksmul Knorm, KL, ← inner_conj_symm, this, map_zero]
    have z0 := KL z
    rw [this] at z0
    rw [← norm_eq_zero, ← z0, Knorm, norm_zero]
end real

/-- The Cayley transform of a symmetric operator that goes along with a mirror image `K` extends to a unitary. The mirror image may be any, and `L` undoes it. -/
theorem exists_cayley (C : Submodule ℂ J) (H₀ : C →ₗ[ℂ] J) (sym : ∀ x y : C, ⟪H₀ x, (y : J)⟫_ℂ = ⟪(x : J), H₀ y⟫_ℂ)
    (K L : J → J) (Kadd : ∀ x y, K (x + y) = K x + K y) (Ksmul : ∀ (z : ℂ) x, K (z • x) = conj z • K x) (Knorm : ∀ x, ‖K x‖ = ‖x‖) (KL : ∀ x, K (L x) = x) (LK : ∀ x, L (K x) = x)
    (Kmem : ∀ x : C, K x ∈ C) (Lmem : ∀ x : C, L x ∈ C) (Kreal : ∀ x : C, H₀ ⟨K x, Kmem x⟩ = K (H₀ x)) :
    ∃ W : J ≃ₗᵢ[ℂ] J, ∀ x : C, W (H₀ x + I • (x : J)) = H₀ x - I • (x : J) := by
  let p : C →ₗ[ℂ] J := H₀ + I • C.subtype
  let m : C →ₗ[ℂ] J := H₀ - I • C.subtype
  have o (x : C) : RCLike.re ⟪H₀ x, I • (x : J)⟫_ℂ = 0 := by
    have h1 := congrArg Complex.im (sym x x); have h2 := inner_im_symm (𝕜 := ℂ) (H₀ x) (x : J)
    rw [inner_smul_right]; simp only [RCLike.re_to_complex, RCLike.im_to_complex, mul_re, I_re, I_im] at h2 ⊢; linarith
  have np (x : C) : ‖p x‖ ^ 2 = ‖H₀ x‖ ^ 2 + ‖(x : J)‖ ^ 2 := by
    simp only [p, LinearMap.add_apply, LinearMap.smul_apply, coe_subtype]
    rw [norm_add_sq (𝕜 := ℂ), o, norm_smul]; simp
  have nm (x : C) : ‖m x‖ ^ 2 = ‖H₀ x‖ ^ 2 + ‖(x : J)‖ ^ 2 := by
    simp only [m, LinearMap.sub_apply, LinearMap.smul_apply, coe_subtype]
    rw [norm_sub_sq (𝕜 := ℂ), o, norm_smul]; simp
  have Kp (x : C) : K (p x) = m ⟨K x, Kmem x⟩ := by simp [p, m, Kadd, Ksmul, Kreal, sub_eq_add_neg]
  have Lm (x : C) : L (m x) = p ⟨L x, Lmem x⟩ := by rw [← LK (p _), Kp]; simp only [KL]
  have flip (x y : J) : ⟪x, K y⟫_ℂ = ⟪y, L x⟫_ℂ := by have := inner_K Kadd Ksmul Knorm (L x) y; rwa [KL] at this
  obtain ⟨w, a, b, iso, ha, hb, ta, tb⟩ := exists_frames Kadd Ksmul Knorm KL (LinearMap.range p)ᗮ (LinearMap.range m)ᗮ
    (fun z hz => by
      rw [mem_orthogonal'] at hz ⊢; rintro _ ⟨x, rfl⟩
      rw [← inner_conj_symm, flip, Lm, hz _ ⟨_, rfl⟩, map_zero])
    (fun z hz => by
      rw [mem_orthogonal'] at hz ⊢; rintro _ ⟨x, rfl⟩
      rw [← inner_conj_symm, ← flip, Kp, hz _ ⟨_, rfl⟩, map_zero])
  have dr (q : C →ₗ[ℂ] J) (S : (w →₀ ℂ) →ₗ[ℂ] J) (t : ∀ z ∈ (LinearMap.range q)ᗮ, z ∈ (LinearMap.range S)ᗮ → z = 0) : DenseRange (q.coprod S) := by
    rw [DenseRange, ← LinearMap.coe_range, dense_iff_topologicalClosure_eq_top, topologicalClosure_eq_top_iff, LinearMap.range_coprod, ← inf_orthogonal, eq_bot_iff]
    exact fun z hz => t z hz.1 hz.2
  obtain ⟨W, hW⟩ := exists_unitary (p.coprod a) (m.coprod b)
    (fun ⟨x, z⟩ => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), LinearMap.coprod_apply, LinearMap.coprod_apply]
      rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), np, nm, (mem_orthogonal _ _).mp (ha ⟨z, rfl⟩) _ ⟨x, rfl⟩, (mem_orthogonal _ _).mp (hb ⟨z, rfl⟩) _ ⟨x, rfl⟩, iso])
    (dr p a ta) (dr m b tb)
  exact ⟨W, fun x => by simpa [p, m] using hW (x, 0)⟩
end cayley

/-- The group of a bounded operator. -/
noncomputable def E (A : J →L[ℂ] J) (t : ℝ) : J →L[ℂ] J := NormedSpace.exp ℝ (t • A)

omit [CompleteSpace J] in
theorem E_zero (A : J →L[ℂ] J) : E A 0 = 1 := by simp [E, NormedSpace.exp_zero]

theorem E_add (A : J →L[ℂ] J) (s t : ℝ) : E A (s + t) = E A s * E A t := by
  rw [E, add_smul, NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left s).smul_right t)]; rfl

theorem E_deriv (A : J →L[ℂ] J) (x : J) (t : ℝ) : HasDerivAt (fun t => E A t x) (E A t (A x)) t :=
  ((ContinuousLinearMap.apply ℂ J x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (𝕂 := ℝ) A t)

theorem E_cont (A : J →L[ℂ] J) (x : J) : Continuous fun t => E A t x := continuous_iff_continuousAt.mpr fun t => (E_deriv A x t).continuousAt

theorem E_norm {A : J →L[ℂ] J} (h : star A = -A) (t : ℝ) (x : J) : ‖E A t x‖ = ‖x‖ := by
  refine (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr ?_ x
  change star (E A t) * E A t = 1
  have : star (E A t) = E A (-t) := by rw [E, NormedSpace.star_exp, star_smul, h, star_trivial, smul_neg, ← neg_smul]; rfl
  rw [this, ← E_add, neg_add_cancel, E_zero]

theorem E_sub_le {A : J →L[ℂ] J} (h : star A = -A) (t : ℝ) (x : J) : ‖E A t x - x‖ ≤ |t| * ‖A x‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (fun s _ => (E_deriv A x s).hasDerivWithinAt) (fun s _ => (E_norm h s _).le) (mem_univ 0) (mem_univ t)
  simpa [E_zero, mul_comm] using this

theorem E_sub_E_le {A B : J →L[ℂ] J} (hA : star A = -A) (hB : star B = -B) (c : Commute A B) (t : ℝ) (x : J) : ‖E A t x - E B t x‖ ≤ |t| * ‖A x - B x‖ := by
  have h : star (A - B) = -(A - B) := by rw [star_sub, hA, hB]; abel
  have e : E A t = E B t * E (A - B) t := by
    rw [E, E, E, ← NormedSpace.exp_add_of_commute (((c.symm.sub_right (Commute.refl B)).smul_left t).smul_right t), ← smul_add, add_sub_cancel]
  rw [e, ContinuousLinearMap.mul_apply, ← map_sub, E_norm hB]
  exact E_sub_le h t x

/-- If a curve in a strongly continuous group is an integral, then it has a derivative. -/
theorem hasDerivAt_of_integral {V : ℝ → J →ₗᵢ[ℂ] J} (V0 : ∀ x, V 0 x = x) (Vc : ∀ x, Continuous fun t => V t x) {x g : J} (h : ∀ t, V t x - x = ∫ s in (0 : ℝ)..t, V s g) : HasDerivAt (fun t => V t x) g 0 := by
  have := ((Vc g).integral_hasStrictDerivAt 0 0).hasDerivAt.add_const x
  rw [V0] at this
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp only [← h, sub_add_cancel])

/-- Commuting bounded skew operators that converge on a dense set give a strongly continuous group. -/
theorem exists_limit (A : ℕ → J →L[ℂ] J) (skew : ∀ n, star (A n) = -A n) (comm : ∀ m n, Commute (A m) (A n)) (dense : Dense {x | ∃ g, Tendsto (fun n => A n x) atTop (𝓝 g)}) :
    ∃ V : ℝ → J →ₗᵢ[ℂ] J, (∀ x, V 0 x = x) ∧ (∀ s t x, V (s + t) x = V s (V t x)) ∧ (∀ x, Continuous fun t => V t x) ∧
      ∀ x g, Tendsto (fun n => A n x) atTop (𝓝 g) → HasDerivAt (fun t => V t x) g 0 := by
  have cau (t : ℝ) (x : J) : CauchySeq fun n => E (A n) t x := by
    rw [Metric.cauchySeq_iff']; intro ε ε0
    obtain ⟨y, hxy, g, hy⟩ := Metric.dense_iff.mp dense x (ε / 3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hy.cauchySeq (ε / 3 / (|t| + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := E_sub_E_le (skew n) (skew N) (comm n N) t y
    have h2 := hN n hn
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h2
    rw [mem_ball_iff_norm] at hxy
    have h3 (n) : ‖E (A n) t x - E (A n) t y‖ = ‖x - y‖ := by rw [← map_sub, E_norm (skew n)]
    have h4 : E (A n) t x - E (A N) t x = (E (A n) t x - E (A n) t y) + (E (A n) t y - E (A N) t y) - (E (A N) t x - E (A N) t y) := by abel
    rw [dist_eq_norm, h4]
    calc _ ≤ ‖E (A n) t x - E (A n) t y‖ + ‖E (A n) t y - E (A N) t y‖ + ‖E (A N) t x - E (A N) t y‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ < ε := by rw [h3, h3, norm_sub_rev x y]; nlinarith [norm_nonneg (A n y - A N y), abs_nonneg t]
  choose L hL using fun t x => cauchySeq_tendsto_of_complete (cau t x)
  let V : ℝ → J →ₗᵢ[ℂ] J := fun t =>
    { toFun := L t
      map_add' := fun x y => tendsto_nhds_unique (hL t _) (by simpa using (hL t x).add (hL t y))
      map_smul' := fun c x => tendsto_nhds_unique (hL t _) (by simpa using (hL t x).const_smul c)
      norm_map' := fun x => tendsto_nhds_unique (hL t x).norm (by simp [E_norm (skew _)]) }
  have hV (t x) : Tendsto (fun n => E (A n) t x) atTop (𝓝 (V t x)) := hL t x
  have V0 (x) : V 0 x = x := tendsto_nhds_unique (hV 0 x) (by simp [E_zero])
  have pass (s) {f : ℕ → J} {y : J} (hf : Tendsto f atTop (𝓝 y)) : Tendsto (fun n => E (A n) s (f n)) atTop (𝓝 (V s y)) := by
    refine (hV s y).congr_dist ?_
    simp only [dist_eq_norm, ← map_sub, E_norm (skew _)]
    simpa using ((tendsto_const_nhds (x := y)).sub hf).norm
  have Vadd (s t x) : V (s + t) x = V s (V t x) := tendsto_nhds_unique (hV _ x) (by simpa [E_add] using pass s (hV t x))
  have Vle {x g} (h : Tendsto (fun n => A n x) atTop (𝓝 g)) (t) : ‖V t x - x‖ ≤ |t| * ‖g‖ :=
    le_of_tendsto_of_tendsto' ((hV t x).sub_const x).norm (h.norm.const_mul _) fun n => E_sub_le (skew n) t x
  have Vc (x) : Continuous fun t => V t x := by
    refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, ε0, hε⟩ := Metric.mem_uniformity_dist.mp hu
    obtain ⟨y, hxy, g, hy⟩ := Metric.dense_iff.mp dense x ε ε0
    refine ⟨fun t => V t y, ?_, fun t => hε ?_⟩
    · refine (LipschitzWith.of_dist_le_mul (K := ‖g‖₊) fun s t => ?_).continuous
      have e : V s y - V t y = V t (V (s - t) y - y) := by rw [map_sub, ← Vadd, add_sub_cancel]
      rw [dist_eq_norm, e, (V t).norm_map, Real.dist_eq, mul_comm]; exact Vle hy _
    · rw [(V t).isometry.dist_eq, dist_comm]; exact hxy
  refine ⟨V, V0, Vadd, Vc, fun x g h => hasDerivAt_of_integral V0 Vc fun t => ?_⟩
  have h1 (n) : ∫ s in (0 : ℝ)..t, E (A n) s (A n x) = E (A n) t x - x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => E_deriv (A n) x s) ((E_cont _ _).intervalIntegrable _ _), E_zero]; rfl
  obtain ⟨M, hM⟩ := h.norm.bddAbove_range
  refine tendsto_nhds_unique ((hV t x).sub_const x) ?_
  simp only [← h1]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) (Eventually.of_forall fun n => (E_cont _ _).aestronglyMeasurable) (Eventually.of_forall fun n => Eventually.of_forall fun s _ => ?_) intervalIntegrable_const (Eventually.of_forall fun s _ => pass s h)
  rw [E_norm (skew n)]; exact hM ⟨n, rfl⟩

/-- The resolvent `(1 - r W)⁻¹` of a unitary. -/
noncomputable def R (W : J ≃ₗᵢ[ℂ] J) (r : ℝ) : J →L[ℂ] J := Ring.inverse (1 - r • (W : J →L[ℂ] J))

theorem R_unit (W : J ≃ₗᵢ[ℂ] J) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) : IsUnit (1 - r • (W : J →L[ℂ] J)) := by
  refine isUnit_one_sub_of_norm_lt_one (lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ r0 fun x => ?_) r1)
  simp [norm_smul, abs_of_nonneg r0]

theorem R_left (W : J ≃ₗᵢ[ℂ] J) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (x : J) : R W r (x - r • W x) = x := congrArg (fun T : J →L[ℂ] J => T x) (Ring.inverse_mul_cancel _ (R_unit W r0 r1))

theorem R_right (W : J ≃ₗᵢ[ℂ] J) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (x : J) : R W r x - r • W (R W r x) = x := congrArg (fun T : J →L[ℂ] J => T x) (Ring.mul_inverse_cancel _ (R_unit W r0 r1))

theorem R_star (W : J ≃ₗᵢ[ℂ] J) (r : ℝ) : star (R W r) = R W.symm r := by
  rw [R, ← Ring.inverse_star, star_sub, star_smul, star_one, star_trivial, LinearIsometryEquiv.star_eq_symm]; rfl

omit [CompleteSpace J] in
theorem R_comm {W W' : J ≃ₗᵢ[ℂ] J} (h : Commute (W : J →L[ℂ] J) (W' : J →L[ℂ] J)) (r s : ℝ) : Commute (R W r) (R W' s) :=
  (((Commute.one_left _).sub_left (((Commute.one_right _).sub_right (h.smul_right s)).smul_left r))).ringInverse_ringInverse

theorem R_norm (W : J ≃ₗᵢ[ℂ] J) {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (x : J) : ‖(1 - r) • R W r x‖ ≤ ‖x‖ := by
  have h1 := norm_sub_norm_le (R W r x) (r • W (R W r x))
  rw [R_right W r0 r1, norm_smul, W.norm_map, Real.norm_of_nonneg r0] at h1
  rw [norm_smul, Real.norm_of_nonneg (by linarith)]; linarith

/-- The chosen numbers, below one and with limit one. -/
noncomputable def ρ (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 1)
theorem ρ0 (n : ℕ) : 0 ≤ ρ n := by rw [ρ, sub_nonneg, div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
theorem ρ1 (n : ℕ) : ρ n < 1 := by rw [ρ, sub_lt_self_iff]; positivity
theorem ρ_lim : Tendsto (fun n => 1 - ρ n) atTop (𝓝 0) := by simpa [ρ] using tendsto_one_div_add_atTop_nhds_zero_nat

theorem R_small (W : J ≃ₗᵢ[ℂ] J) (dense : DenseRange fun u => u - W u) (x : J) : Tendsto (fun n => (1 - ρ n) • R W (ρ n) x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε ε0
  obtain ⟨_, hy, u, rfl⟩ := Metric.dense_iff.mp dense x (ε / 2) (by positivity)
  rw [mem_ball_iff_norm'] at hy
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ρ_lim (ε / 2 / (2 * ‖u‖ + 1)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn; have h0 := ρ1 n
  rw [dist_zero_right, Real.norm_of_nonneg (by linarith), lt_div_iff₀ (by positivity)] at h1
  have h2 := R_norm W (ρ0 n) (ρ1 n) (x - (u - W u))
  have h3 : R W (ρ n) (u - W u) = u - (1 - ρ n) • R W (ρ n) (W u) := by
    have : u - W u = (u - ρ n • W u) - (1 - ρ n) • W u := by module
    rw [this, map_sub, R_left W (ρ0 n) (ρ1 n), ContinuousLinearMap.map_smul_of_tower]
  have h4 := R_norm W (ρ0 n) (ρ1 n) (W u); rw [W.norm_map] at h4
  have h5 : (1 - ρ n) • R W (ρ n) x = (1 - ρ n) • R W (ρ n) (x - (u - W u)) + (1 - ρ n) • (u - (1 - ρ n) • R W (ρ n) (W u)) := by rw [← h3, ← smul_add, ← map_add, sub_add_cancel]
  have h6 := norm_sub_le u ((1 - ρ n) • R W (ρ n) (W u))
  rw [dist_zero_right, h5]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul (1 - ρ n) (u - _), Real.norm_of_nonneg (by linarith : 0 ≤ 1 - ρ n)]
  nlinarith

theorem R_lim (W : J ≃ₗᵢ[ℂ] J) (dense : DenseRange fun u => u - W u) (u : J) : Tendsto (fun n => R W (ρ n) (u - W u)) atTop (𝓝 u) := by
  have h (n) : R W (ρ n) (u - W u) = u - (1 - ρ n) • R W (ρ n) (W u) := by
    have : u - W u = (u - ρ n • W u) - (1 - ρ n) • W u := by module
    rw [this, map_sub, R_left W (ρ0 n) (ρ1 n), ContinuousLinearMap.map_smul_of_tower]
  simp only [h]; simpa using (tendsto_const_nhds (x := u)).sub (R_small W dense (W u))

/-- A unitary `W` with `1 - W` of dense range is the Cayley transform of the generator of a strongly continuous group. -/
theorem exists_group_of_unitary (W : J ≃ₗᵢ[ℂ] J) (dense : DenseRange fun u => u - W u) :
    ∃ V : ℝ → J →ₗᵢ[ℂ] J, (∀ x, V 0 x = x) ∧ (∀ s t x, V (s + t) x = V s (V t x)) ∧ (∀ x, Continuous fun t => V t x) ∧
      ∀ u, HasDerivAt (fun t => V t (u - W u)) (u + W u) 0 := by
  have dense' : DenseRange fun u => u - W.symm u := by
    refine dense.mono ?_; rintro _ ⟨u, rfl⟩; exact ⟨-W u, by simp [neg_add_eq_sub]⟩
  have lim (u) : Tendsto (fun n => (R W (ρ n) - R W.symm (ρ n)) (u - W u)) atTop (𝓝 (u + W u)) := by
    have h := (R_lim W dense u).sub (R_lim W.symm dense' (-W u))
    simpa [neg_add_eq_sub] using h
  have c1 : Commute (W : J →L[ℂ] J) (W.symm : J →L[ℂ] J) := by ext x; simp
  obtain ⟨V, V0, Vadd, Vc, hV⟩ := exists_limit (fun n => R W (ρ n) - R W.symm (ρ n)) (fun n => by rw [star_sub, R_star, R_star, LinearIsometryEquiv.symm_symm, neg_sub])
    (fun m n => ((R_comm (Commute.refl _) _ _).sub_left (R_comm c1.symm _ _)).sub_right ((R_comm c1 _ _).sub_left (R_comm (Commute.refl _) _ _)))
    (dense.mono (by rintro _ ⟨u, rfl⟩; exact ⟨_, lim u⟩))
  exact ⟨V, V0, Vadd, Vc, fun u => hV _ _ (lim u)⟩

/-- A symmetric operator on a dense domain that goes along with a mirror image `K` generates a strongly continuous group of isometries. -/
theorem exists_group (C : Submodule ℂ J) (dense : Dense (C : Set J)) (H₀ : C →ₗ[ℂ] J) (sym : ∀ x y : C, ⟪H₀ x, (y : J)⟫_ℂ = ⟪(x : J), H₀ y⟫_ℂ)
    (K L : J → J) (Kadd : ∀ x y, K (x + y) = K x + K y) (Ksmul : ∀ (z : ℂ) x, K (z • x) = conj z • K x) (Knorm : ∀ x, ‖K x‖ = ‖x‖) (KL : ∀ x, K (L x) = x) (LK : ∀ x, L (K x) = x)
    (Kmem : ∀ x : C, K x ∈ C) (Lmem : ∀ x : C, L x ∈ C) (Kreal : ∀ x : C, H₀ ⟨K x, Kmem x⟩ = K (H₀ x)) :
    ∃ V : ℝ → J →ₗᵢ[ℂ] J, (∀ x, V 0 x = x) ∧ (∀ s t x, V (s + t) x = V s (V t x)) ∧ (∀ x, Continuous fun t => V t x) ∧
      ∀ x : C, HasDerivAt (fun t => V t (x : J)) (-Complex.I • H₀ x) 0 := by
  obtain ⟨W, hW⟩ := exists_cayley C H₀ sym K L Kadd Ksmul Knorm KL LK Kmem Lmem Kreal
  have e (x : C) : W ((2 * I)⁻¹ • (H₀ x + I • (x : J))) = (2 * I)⁻¹ • (H₀ x - I • (x : J)) := by rw [map_smul, hW]
  have h2 : (2 * I)⁻¹ * I = 1 / 2 := by field_simp
  have h3 : (2 * I)⁻¹ = -I / 2 := by rw [mul_inv, inv_I]; ring
  have e1 (x : C) : (2 * I)⁻¹ • (H₀ x + I • (x : J)) - W ((2 * I)⁻¹ • (H₀ x + I • (x : J))) = x := by
    rw [e, smul_add, smul_sub, smul_smul, h2]; module
  have e2 (x : C) : (2 * I)⁻¹ • (H₀ x + I • (x : J)) + W ((2 * I)⁻¹ • (H₀ x + I • (x : J))) = -I • H₀ x := by
    rw [e, smul_add, smul_sub, smul_smul, h2, h3]; module
  obtain ⟨V, V0, Vadd, Vc, hV⟩ := exists_group_of_unitary W (dense.mono fun x hx => ⟨_, e1 ⟨x, hx⟩⟩)
  exact ⟨V, V0, Vadd, Vc, fun x => by have := hV ((2 * I)⁻¹ • (H₀ x + I • (x : J))); rwa [e1, e2] at this⟩

/-- The domain of the generator: the states whose curve has a derivative. -/
def Dom (V : ℝ → J →ₗᵢ[ℂ] J) : Submodule ℂ J where
  carrier := {x | DifferentiableAt ℝ (fun t => V t x) 0}
  zero_mem' := by simp
  add_mem' h k := by simpa only [mem_setOf_eq, map_add] using h.add k
  smul_mem' c x h := by simpa only [mem_setOf_eq, map_smul] using h.const_smul c

/-- The generator `H`, with `V t = exp (-i t H)`. -/
noncomputable def gen (V : ℝ → J →ₗᵢ[ℂ] J) : Dom V →ₗ[ℂ] J where
  toFun x := I • deriv (fun t => V t (x : J)) 0
  map_add' x y := by simp only [Submodule.coe_add, map_add]; rw [deriv_fun_add x.2 y.2, smul_add]
  map_smul' c x := by simp only [Submodule.coe_smul, map_smul, RingHom.id_apply]; rw [deriv_fun_const_smul c x.2, smul_comm]

variable {V : ℝ → J →ₗᵢ[ℂ] J}

omit [CompleteSpace J] in
theorem mem_dom {x : J} : x ∈ Dom V ↔ DifferentiableAt ℝ (fun t => V t x) 0 := Iff.rfl

omit [CompleteSpace J] in
theorem hasDerivAt_gen (x : Dom V) : HasDerivAt (fun t => V t (x : J)) (-Complex.I • gen V x) 0 := by
  have : -I • gen V x = deriv (fun t => V t (x : J)) 0 := by change -I • I • deriv (fun t => V t (x : J)) 0 = _; rw [smul_smul]; simp
  rw [this]; exact DifferentiableAt.hasDerivAt x.2

omit [CompleteSpace J] in
/-- The derivative at zero gives the domain and the value of the generator. -/
theorem gen_eq {x y : J} (h : HasDerivAt (fun t => V t x) (-Complex.I • y) 0) : ∃ hx : x ∈ Dom V, gen V ⟨x, hx⟩ = y :=
  ⟨h.differentiableAt, by change I • deriv (fun t => V t x) 0 = y; rw [h.deriv, smul_smul]; simp⟩

omit [CompleteSpace J] in
/-- The generator extends every operator whose curves it has. -/
theorem gen_extends {C : Submodule ℂ J} {H₀ : C →ₗ[ℂ] J} (h : ∀ x : C, HasDerivAt (fun t => V t (x : J)) (-Complex.I • H₀ x) 0) : ∃ le : C ≤ Dom V, ∀ x : C, gen V ⟨x, le x.2⟩ = H₀ x :=
  ⟨fun x hx => (gen_eq (h ⟨x, hx⟩)).1, fun x => (gen_eq (h x)).2⟩

omit [CompleteSpace J] in
/-- A state that does not move is in the domain, and the generator is zero there. -/
theorem gen_fixed {x : J} (h : ∀ t, V t x = x) : ∃ hx : x ∈ Dom V, gen V ⟨x, hx⟩ = 0 := gen_eq (by simpa [h] using hasDerivAt_const (0 : ℝ) x)

omit [CompleteSpace J] in
theorem deriv_at (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) {x g : J} (h : HasDerivAt (fun t => V t x) g 0) (t : ℝ) : HasDerivAt (fun t => V t x) (V t g) t := by
  rw [← sub_self t] at h
  exact (((V t).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ((HasDerivAt.scomp (h := fun s => s - t) t h ((hasDerivAt_id t).sub_const t)).congr_deriv (one_smul _ _))).congr_of_eventuallyEq
    (Eventually.of_forall fun s => by change V s x = V t (V (s - t) x); rw [← Vadd, add_sub_cancel])

omit [CompleteSpace J] in
/-- The group keeps the domain and commutes with the generator. -/
theorem gen_map (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (t : ℝ) (x : Dom V) : ∃ hx : V t x ∈ Dom V, gen V ⟨V t x, hx⟩ = V t (gen V x) := by
  refine gen_eq ?_
  have h1 := (((V t).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_gen x))
  rw [← map_smul]
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s => by change V s (V t x) = V t (V s x); rw [← Vadd, ← Vadd, add_comm])

/-- The generator is closed. -/
theorem gen_closed (V0 : ∀ x, V 0 x = x) (Vadd : ∀ s t x, V (s + t) x = V s (V t x)) (Vc : ∀ x, Continuous fun t => V t x)
    {x : ℕ → Dom V} {a b : J} (ha : Tendsto (fun n => (x n : J)) atTop (𝓝 a)) (hb : Tendsto (fun n => gen V (x n)) atTop (𝓝 b)) : ∃ h : a ∈ Dom V, gen V ⟨a, h⟩ = b := by
  refine gen_eq (hasDerivAt_of_integral V0 Vc fun t => ?_)
  have h1 (n) : ∫ s in (0 : ℝ)..t, V s (-I • gen V (x n)) = V t (x n) - x n := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv_at Vadd (hasDerivAt_gen (x n)) s) ((Vc _).intervalIntegrable _ _), V0]
  have hb' := hb.const_smul (-I)
  obtain ⟨M, hM⟩ := hb'.norm.bddAbove_range
  refine tendsto_nhds_unique ((((V t).continuous.tendsto a).comp ha).sub ha) ?_
  simp only [Function.comp_def, ← h1]
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M) (Eventually.of_forall fun n => (Vc _).aestronglyMeasurable) (Eventually.of_forall fun n => Eventually.of_forall fun s _ => by rw [(V s).norm_map]; exact hM ⟨n, rfl⟩)
    intervalIntegrable_const (Eventually.of_forall fun s _ => ((V s).continuous.tendsto _).comp hb')

end Generate

#print axioms Generate.exists_group
#print axioms Generate.hasDerivAt_gen
#print axioms Generate.gen_eq
#print axioms Generate.gen_extends
#print axioms Generate.gen_fixed
#print axioms Generate.gen_map
#print axioms Generate.gen_closed
