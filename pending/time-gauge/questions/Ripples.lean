import Even
import Vacuum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/- A free quantum field, with a mass or without one, in a space `Y` with any number of dimensions, flat or curved. Time runs over a stretch `I`, which may have a beginning and an end. A moment is a smooth function `T` on the space that is less steep than light. The questions on a moment ask for the field and for its change across the moment, with smooth weights on the places. From the classical waves of the field only textbook facts are used (`Waves`). It is shown that the occasions follow each other, by the energy that the questions add, only if no place goes back in time (`ahead`). With the vacuum of the field the other direction holds as well, and then the bare questions have this spacetime as their only account (`only`). -/
namespace Ripples
open Set Filter Topology MeasureTheory Layers Drawn

variable {Y : Type*} [MetricSpace Y]

/-- What is used of the smooth functions on the space: they are continuous, products are smooth, one over the root of a positive one is smooth, and there are smooth functions that are one near a place and zero outside a small part around it. -/
structure Smooth (𝒮 : Set (Y → ℝ)) : Prop where
  cont : ∀ f ∈ 𝒮, Continuous f
  mul : ∀ f ∈ 𝒮, ∀ g ∈ 𝒮, (fun x => f x * g x) ∈ 𝒮
  root : ∀ f ∈ 𝒮, (∀ x, 0 < f x) → (fun x => √((f x)⁻¹)) ∈ 𝒮
  bump : ∀ p, ∀ O ∈ 𝓝 p, ∃ u ∈ 𝒮, ∃ C, IsCompact C ∧ C ⊆ O ∧ (∀ y ∉ C, u y = 0) ∧ ∀ᶠ y in 𝓝 p, u y = 1

/-- A weight on the places: smooth, and zero outside a bounded part. -/
def Test (𝒮 : Set (Y → ℝ)) := {f : Y → ℝ // f ∈ 𝒮 ∧ HasCompactSupport f}

/-- A smooth moment. -/
def Moment (I : Set ℝ) (o : ℝ) (𝒮 : Set (Y → ℝ)) := {T : Even.Cut I o Y // T.1 ∈ 𝒮}

variable {I : Set ℝ} {o : ℝ} {𝒮 : Set (Y → ℝ)} [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} {K Q : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup Q] [Module ℝ Q]

/-- **The classical waves of a free field.** `see h (t, x)` is the value of the wave `h` at the time `t` and the place `x`, and `see' h`, `see'' h` are its first and second rate in the time. `ask T q` is the wave that the question `q` on the moment `T` adds. The questions `push χ` ask for the value of the field on the moment, with the weight `χ`.
    * `pair`: how much `ask T (push χ)` and another wave disturb each other is the value of this wave on the moment, with the weight `χ`.
    * `rest`, `rate`: the wave that `push χ` adds is zero on the moment, and changes there at the rate `χ` times a positive factor, which depends on how steep the moment is.
    * `free`: at any event a wave may start with any value and any rate. So there are two waves whose rates do not keep step.
    * `tells`: at every place the waves tell the times from each other, also near the ends of time. Finitely many waves are enough to tell a time `t` from all times that are not close to it: one of them clearly has another value there, and also at the times and places around.
    For the usual wave equation, with a mass or with two or more dimensions of space, and waves that start in a bounded part of space, these are known facts. -/
structure Waves (I : Set ℝ) (m : Measure Y) (see see' see'' : K → ℝ × Y → ℝ) (σ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ) (ask : Moment I o 𝒮 → Q ≃ₗ[ℝ] K) (push : Test 𝒮 → Q) (lapse : Moment I o 𝒮 → Y → ℝ) : Prop where
  first : ∀ h x, ∀ t ∈ I, HasDerivAt (fun t => see h (t, x)) (see' h (t, x)) t
  second : ∀ h x, ∀ t ∈ I, HasDerivAt (fun t => see' h (t, x)) (see'' h (t, x)) t
  joint : ∀ h, ContinuousOn (see'' h) (I ×ˢ univ)
  along : ∀ h (T : Moment I o 𝒮), Continuous (fun x => see h (T.1.1 x, x)) ∧ (fun x => see' h (T.1.1 x, x)) ∈ 𝒮
  pair : ∀ T χ h, σ (ask T (push χ)) h = ∫ x, see h (T.1.1 x, x) * χ.1 x ∂m
  rest : ∀ T χ x, see (ask T (push χ)) (T.1.1 x, x) = 0
  rate : ∀ T χ x, see' (ask T (push χ)) (T.1.1 x, x) = lapse T x * χ.1 x
  positive : ∀ T x, 0 < lapse T x
  even : ∀ T, lapse T ∈ 𝒮
  free : ∀ t ∈ I, ∀ x, ∃ h k, 0 < see' h (t, x) * see'' k (t, x) - see' k (t, x) * see'' h (t, x)
  tells : ∀ t ∈ I, ∀ x, ∀ ε > 0, ∃ (F : Finset K) (η r : ℝ), 0 < η ∧ 0 < r ∧ ∀ s ∈ I, ε < |s - t| → ∃ h ∈ F, (∀ u ∈ I, ∀ y, |u - s| ≤ r → dist y x ≤ r → see h (t, x) + η ≤ see h (u, y)) ∨ ∀ u ∈ I, ∀ y, |u - s| ≤ r → dist y x ≤ r → see h (u, y) ≤ see h (t, x) - η

variable {see see' see'' : K → ℝ × Y → ℝ} {σ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ} {ask : Moment I o 𝒮 → Q ≃ₗ[ℝ] K} {push : Test 𝒮 → Q} {lapse : Moment I o 𝒮 → Y → ℝ}

/-- On the way `c` the overlaps of the waves change at rates, and the energy of a wave is not negative. -/
structure Goes (m : Measure Y) (see : K → ℝ × Y → ℝ) (ask : Moment I o 𝒮 → Q ≃ₗ[ℝ] K) (push : Test 𝒮 → Q) (c : ℝ → Moment I o 𝒮) (s : ℝ) : Prop where
  all : ∀ h (χ : Test 𝒮), DifferentiableAt ℝ (fun t => ∫ x, see h ((c t).1.1 x, x) * χ.1 x ∂m) s
  pos : ∀ χ : Test 𝒮, 0 ≤ deriv (fun t => ∫ x, see (ask (c s) (push χ)) ((c t).1.1 x, x) * χ.1 x ∂m) s

section line

/-- If a function has the rate zero at `a`, and its second rate is at least `κ` between `a` and `b`, then from `a` to `b` it grows by at least `κ / 2 * (b - a) ^ 2`. -/
theorem above {f f' f'' : ℝ → ℝ} {a b κ : ℝ} (d : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t) (d' : ∀ t ∈ uIcc a b, HasDerivAt f' (f'' t) t) (z : f' a = 0) (low : ∀ t ∈ uIcc a b, κ ≤ f'' t) : κ / 2 * (b - a) ^ 2 ≤ f b - f a := by
  have inn : ∀ τ ∈ Icc (0 : ℝ) 1, a + τ * (b - a) ∈ uIcc a b := fun τ hτ => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h]; exact ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
    · rw [uIcc_of_ge h]; exact ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩
  have line : ∀ τ, HasDerivAt (fun τ => a + τ * (b - a)) (b - a) τ := fun τ => by simpa using ((hasDerivAt_id τ).mul_const (b - a)).const_add a
  have e' : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => f' (a + τ * (b - a)) * (b - a) - κ * (b - a) ^ 2 * τ) (f'' (a + τ * (b - a)) * (b - a) * (b - a) - κ * (b - a) ^ 2 * 1) τ := fun τ hτ =>
    (((d' _ (inn τ hτ)).comp τ (line τ)).mul_const (b - a)).sub ((hasDerivAt_id τ).const_mul (κ * (b - a) ^ 2))
  have e : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivAt (fun τ => f (a + τ * (b - a)) - κ * (b - a) ^ 2 / 2 * τ ^ 2) (f' (a + τ * (b - a)) * (b - a) - κ * (b - a) ^ 2 * τ) τ := fun τ hτ => by
    refine (((d _ (inn τ hτ)).comp τ (line τ)).sub (((hasDerivAt_id τ).pow 2).const_mul (κ * (b - a) ^ 2 / 2))).congr_deriv ?_
    simp only [id]; push_cast; ring
  have m' : MonotoneOn (fun τ => f' (a + τ * (b - a)) * (b - a) - κ * (b - a) ^ 2 * τ) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun τ hτ => (e' τ hτ).continuousAt.continuousWithinAt) (fun τ hτ => (e' τ (interior_subset hτ)).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    rw [(e' τ (interior_subset hτ)).deriv]
    nlinarith [low _ (inn τ (interior_subset hτ)), sq_nonneg (b - a)]
  have m₁ : MonotoneOn (fun τ => f (a + τ * (b - a)) - κ * (b - a) ^ 2 / 2 * τ ^ 2) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun τ hτ => (e τ hτ).continuousAt.continuousWithinAt) (fun τ hτ => (e τ (interior_subset hτ)).differentiableAt.differentiableWithinAt) fun τ hτ => ?_
    rw [(e τ (interior_subset hτ)).deriv]
    have := m' (left_mem_Icc.mpr zero_le_one) (interior_subset hτ) (interior_subset hτ).1
    simpa only [zero_mul, add_zero, z, mul_zero, sub_zero] using this
  have := m₁ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  beta_reduce at this
  rw [zero_mul, add_zero, one_mul, add_sub_cancel] at this
  linarith

/-- A function whose change is at most that of a function with the rate zero has the rate zero. -/
theorem squeeze {f g : ℝ → ℝ} {s C : ℝ} (hg : HasDerivAt g 0 s) (h : ∀ᶠ t in 𝓝 s, |f t - f s| ≤ C * |g t - g s|) : HasDerivAt f 0 s := by
  rw [hasDerivAt_iff_isLittleO] at hg ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound C (h.mono fun t ht => ?_)) hg
  rwa [smul_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]

end line

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem lipschitz (T : Moment I o 𝒮) (x y : Y) : |T.1.1 x - T.1.1 y| ≤ dist x y := by
  obtain ⟨-, ⟨k, k0, k1, sl⟩, -⟩ := T.1.2
  have h₁ := sl x y
  have h₂ := sl y x
  rw [dist_comm] at h₂
  have : k * dist x y ≤ dist x y := mul_le_of_le_one_left dist_nonneg k1.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem cont (T : Moment I o 𝒮) : Continuous T.1.1 := T.1.cont

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem inn (T : Moment I o 𝒮) (x : Y) : T.1.1 x ∈ I := T.1.2.1 x

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- A bump is a weight. -/
theorem weight (S : Smooth 𝒮) (p : Y) {O : Set Y} (hO : O ∈ 𝓝 p) : ∃ u ∈ 𝒮, HasCompactSupport u ∧ (∀ y ∉ O, u y = 0) ∧ ∀ᶠ y in 𝓝 p, u y = 1 := by
  obtain ⟨u, su, C, cC, hC, uo, one⟩ := S.bump p O hO
  exact ⟨u, su, HasCompactSupport.intro cC uo, fun y hy => uo y fun h => hy (hC h), one⟩

omit [MeasurableSpace Y] [BorelSpace Y] [AddCommGroup K] [Module ℝ K] in
/-- The second rate of a wave is bounded near a bounded part of a moment. -/
theorem bent (oI : IsOpen I) (joint : ∀ h, ContinuousOn (see'' h) (I ×ˢ univ)) (T : Moment I o 𝒮) (h : K) {C : Set Y} (hC : IsCompact C) : ∃ B r, 0 ≤ B ∧ 0 < r ∧ ∀ x ∈ C, ∀ t ∈ I, |t - T.1.1 x| ≤ r → |see'' h (t, x)| ≤ B := by
  refine hC.induction_on (p := fun C => ∃ B r, 0 ≤ B ∧ 0 < r ∧ ∀ x ∈ C, ∀ t ∈ I, |t - T.1.1 x| ≤ r → |see'' h (t, x)| ≤ B) ⟨0, 1, le_rfl, one_pos, fun _ h => h.elim⟩ (fun _ _ h ⟨B, r, B0, r0, hB⟩ => ⟨B, r, B0, r0, fun x hx => hB x (h hx)⟩) ?_ ?_
  · rintro _ _ ⟨B, r, B0, r0, hB⟩ ⟨B', r', B0', r0', hB'⟩
    refine ⟨max B B', min r r', le_max_of_le_left B0, lt_min r0 r0', fun x hx t ht htx => ?_⟩
    rcases hx with hx | hx
    · exact (hB x hx t ht (htx.trans (min_le_left _ _))).trans (le_max_left _ _)
    · exact (hB' x hx t ht (htx.trans (min_le_right _ _))).trans (le_max_right _ _)
  · intro p _
    have cF : ContinuousAt (see'' h) (T.1.1 p, p) := (joint h).continuousAt (prod_mem_nhds (oI.mem_nhds (inn _ _)) univ_mem)
    obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.mp cF 1 one_pos
    refine ⟨Metric.closedBall p (r / 4), mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds p (by linarith)), |see'' h (T.1.1 p, p)| + 1, r / 4, by positivity, by linarith, fun x hx t _ htx => ?_⟩
    have xp : dist x p ≤ r / 4 := hx
    have := hr (x := (t, x)) (by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by show dist x p < r; linarith⟩
      show dist t (T.1.1 p) < r
      rw [Real.dist_eq]
      have h₂ := lipschitz T x p
      have h₃ := abs_sub_le t (T.1.1 x) (T.1.1 p)
      linarith)
    rw [Real.dist_eq] at this
    have h₁ := abs_add_le (see'' h (t, x) - see'' h (T.1.1 p, p)) (see'' h (T.1.1 p, p))
    rw [sub_add_cancel] at h₁
    linarith

variable [IsFiniteMeasureOnCompacts m]

theorem integrable {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) (cg : HasCompactSupport g) : Integrable (fun x => f x * g x) m := (hf.mul hg).integrable_of_hasCompactSupport cg.mul_left

variable {c : ℝ → Moment I o 𝒮} {s : ℝ}

namespace Goes
variable [m.IsOpenPosMeasure] (S : Smooth 𝒮) (l : Waves I m see see' see'' σ ask push lapse) (g : Goes m see ask push c s)
include S l g

/-- **In a short time no place gets far.** -/
theorem close (p : Y) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ t in 𝓝 s, |(c t).1.1 p - (c s).1.1 p| ≤ ε := by
  obtain ⟨F, η, r, η0, r0, hF⟩ := l.tells _ (inn (c s) p) p ε ε0
  -- Close to the place the waves of `F` have about the same value on the moment `c s`.
  have flat : ∀ᶠ x in 𝓝 p, ∀ h ∈ F, |see h ((c s).1.1 x, x) - see h ((c s).1.1 p, p)| < η / 3 := (Filter.eventually_all_finset F).mpr fun h _ => by
    have := Metric.continuousAt_iff'.mp ((l.along h (c s)).1.continuousAt (x := p)) (η / 3) (by linarith)
    exact this.mono fun x hx => by rwa [Real.dist_eq] at hx
  obtain ⟨u, su, cu, uo, one⟩ := weight S p (inter_mem (Metric.closedBall_mem_nhds p r0) flat)
  have hu := S.cont u su
  let w : Test 𝒮 := ⟨fun x => u x * u x, S.mul u su u su, cu.mul_left⟩
  have cw : Continuous w.1 := hu.mul hu
  have w0 : ∀ x, 0 ≤ w.1 x := fun _ => mul_self_nonneg _
  have wo : ∀ x, ¬(dist x p ≤ r ∧ ∀ h ∈ F, |see h ((c s).1.1 x, x) - see h ((c s).1.1 p, p)| < η / 3) → w.1 x = 0 := fun x hx => by
    show u x * u x = 0
    rw [uo x hx, mul_zero]
  have pos : 0 < ∫ x, w.1 x ∂m := cw.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p) w.2.2 w0 (by show u p * u p ≠ 0; rw [one.self_of_nhds, mul_one]; exact one_ne_zero)
  have j : ∀ b : ℝ, Integrable (fun x => b * w.1 x) m := fun b => (cw.integrable_of_hasCompactSupport w.2.2).const_mul b
  have i : ∀ h t, Integrable (fun x => see h ((c t).1.1 x, x) * w.1 x) m := fun h t => integrable (l.along h (c t)).1 cw w.2.2
  have near : ∀ᶠ t in 𝓝 s, ∀ h ∈ F, |(∫ x, see h ((c t).1.1 x, x) * w.1 x ∂m) - ∫ x, see h ((c s).1.1 x, x) * w.1 x ∂m| < η / 3 * ∫ x, w.1 x ∂m := (Filter.eventually_all_finset F).mpr fun h _ =>
    (Metric.continuousAt_iff'.mp (g.all h w).continuousAt (η / 3 * ∫ x, w.1 x ∂m) (by positivity)).mono fun t ht => by rwa [Real.dist_eq] at ht
  filter_upwards [near] with t ht
  by_contra no
  push_neg at no
  obtain ⟨h, hh, far⟩ := hF _ (inn (c t) p) no
  have n := abs_lt.mp (ht h hh)
  have now : ∀ x, 0 < w.1 x → |see h ((c s).1.1 x, x) - see h ((c s).1.1 p, p)| < η / 3 ∧ dist x p ≤ r := fun x hx => by
    by_contra q
    exact hx.ne' (wo x fun q' => q ⟨q'.2 h hh, q'.1⟩)
  rcases far with far | far
  · have h₁ : (see h ((c s).1.1 p, p) + η) * ∫ x, w.1 x ∂m ≤ ∫ x, see h ((c t).1.1 x, x) * w.1 x ∂m := by
      rw [← integral_const_mul]
      refine integral_mono (j _) (i h t) fun x => ?_
      show _ * w.1 x ≤ _ * w.1 x
      rcases (w0 x).eq_or_lt with z | z
      · rw [← z, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (far _ (inn _ _) x ((lipschitz (c t) x p).trans (now x z).2) (now x z).2) z.le
    have h₂ : ∫ x, see h ((c s).1.1 x, x) * w.1 x ∂m ≤ (see h ((c s).1.1 p, p) + η / 3) * ∫ x, w.1 x ∂m := by
      rw [← integral_const_mul]
      refine integral_mono (i h s) (j _) fun x => ?_
      show _ * w.1 x ≤ _ * w.1 x
      rcases (w0 x).eq_or_lt with z | z
      · rw [← z, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp (now x z).1).2]) z.le
    nlinarith [n.2, mul_pos η0 pos]
  · have h₁ : ∫ x, see h ((c t).1.1 x, x) * w.1 x ∂m ≤ (see h ((c s).1.1 p, p) - η) * ∫ x, w.1 x ∂m := by
      rw [← integral_const_mul]
      refine integral_mono (i h t) (j _) fun x => ?_
      show _ * w.1 x ≤ _ * w.1 x
      rcases (w0 x).eq_or_lt with z | z
      · rw [← z, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (far _ (inn _ _) x ((lipschitz (c t) x p).trans (now x z).2) (now x z).2) z.le
    have h₂ : (see h ((c s).1.1 p, p) - η / 3) * ∫ x, w.1 x ∂m ≤ ∫ x, see h ((c s).1.1 x, x) * w.1 x ∂m := by
      rw [← integral_const_mul]
      refine integral_mono (j _) (i h s) fun x => ?_
      show _ * w.1 x ≤ _ * w.1 x
      rcases (w0 x).eq_or_lt with z | z
      · rw [← z, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp (now x z).1).1]) z.le
    nlinarith [n.1, mul_pos η0 pos]

theorem stays {C : Set Y} (hC : IsCompact C) {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ t in 𝓝 s, ∀ x ∈ C, |(c t).1.1 x - (c s).1.1 x| ≤ ε := by
  refine hC.induction_on (p := fun C => ∀ᶠ t in 𝓝 s, ∀ x ∈ C, |(c t).1.1 x - (c s).1.1 x| ≤ ε) (Eventually.of_forall fun _ _ h => h.elim) (fun _ _ h k => k.mono fun _ hk x hx => hk x (h hx)) (fun _ _ h k => (h.and k).mono fun _ hk x hx => hx.elim (hk.1 x) (hk.2 x)) fun p _ => ?_
  refine ⟨Metric.closedBall p (ε / 4), mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds p (by linarith)), ?_⟩
  filter_upwards [g.close S l p (show 0 < ε / 2 by linarith)] with t ht x hx
  have h₁ := abs_le.mp ((lipschitz (c t) x p).trans hx)
  have h₂ := abs_le.mp ((lipschitz (c s) x p).trans hx)
  have h₃ := abs_le.mp ht
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable (oI : IsOpen I) (cI : I.OrdConnected)
include oI cI

/-- In a short time the square of the change is small against the time, near every place. -/
theorem slow (p : Y) : ∃ w : Y → ℝ, Continuous w ∧ HasCompactSupport w ∧ (∀ x, 0 ≤ w x) ∧ (∀ᶠ x in 𝓝 p, w x = 1) ∧ HasDerivAt (fun t => ∫ x, ((c t).1.1 x - (c s).1.1 x) ^ 2 * w x ∂m) 0 s := by
  obtain ⟨h, k, hk⟩ := l.free _ (inn (c s) p) p
  set a : Y → ℝ := fun x => see' h ((c s).1.1 x, x)
  set b : Y → ℝ := fun x => see' k ((c s).1.1 x, x)
  have sa : a ∈ 𝒮 := (l.along h (c s)).2
  have sb : b ∈ 𝒮 := (l.along k (c s)).2
  let B : ℝ × Y → ℝ := fun e => a e.2 * see'' k e - b e.2 * see'' h e
  set κ := B ((c s).1.1 p, p) / 2 with hκ
  have κ0 : 0 < κ := half_pos hk
  have cB : ContinuousAt B ((c s).1.1 p, p) := by
    have O : I ×ˢ univ ∈ 𝓝 ((c s).1.1 p, p) := prod_mem_nhds (oI.mem_nhds (inn _ _)) univ_mem
    exact ((((S.cont a sa).comp continuous_snd).continuousAt).mul ((l.joint k).continuousAt O)).sub ((((S.cont b sb).comp continuous_snd).continuousAt).mul ((l.joint h).continuousAt O))
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp (cB.eventually (lt_mem_nhds (show κ < B ((c s).1.1 p, p) by linarith)))
  obtain ⟨u, su, cu, uo, one⟩ := weight S p (Metric.closedBall_mem_nhds p (show 0 < r / 4 by linarith))
  have hu := S.cont u su
  have cw : Continuous fun x => u x * u x := hu.mul hu
  have kw : HasCompactSupport fun x => u x * u x := cu.mul_left
  refine ⟨fun x => u x * u x, cw, kw, fun _ => mul_self_nonneg _, one.mono fun x hx => by beta_reduce; rw [hx, one_mul], ?_⟩
  let wa : Test 𝒮 := ⟨fun x => a x * (u x * u x), S.mul a sa _ (S.mul u su u su), kw.mul_left⟩
  let wb : Test 𝒮 := ⟨fun x => b x * (u x * u x), S.mul b sb _ (S.mul u su u su), kw.mul_left⟩
  let G : ℝ → ℝ := fun t => (∫ x, see k ((c t).1.1 x, x) * wa.1 x ∂m) - ∫ x, see h ((c t).1.1 x, x) * wb.1 x ∂m
  have dG : DifferentiableAt ℝ G s := (g.all k wa).sub (g.all h wb)
  have low : ∀ᶠ t in 𝓝 s, κ / 2 * (∫ x, ((c t).1.1 x - (c s).1.1 x) ^ 2 * (u x * u x) ∂m) ≤ G t - G s := by
    filter_upwards [g.stays S l cu.isCompact (show 0 < r / 4 by linarith)] with t ht
    have i : ∀ t, Integrable (fun x => see k ((c t).1.1 x, x) * wa.1 x - see h ((c t).1.1 x, x) * wb.1 x) m := fun t => (integrable (l.along k (c t)).1 (S.cont _ wa.2.1) wa.2.2).sub (integrable (l.along h (c t)).1 (S.cont _ wb.2.1) wb.2.2)
    have e : ∀ t, G t = ∫ x, (see k ((c t).1.1 x, x) * wa.1 x - see h ((c t).1.1 x, x) * wb.1 x) ∂m := fun t => (integral_sub (integrable (l.along k (c t)).1 (S.cont _ wa.2.1) wa.2.2) (integrable (l.along h (c t)).1 (S.cont _ wb.2.1) wb.2.2)).symm
    rw [e, e, ← integral_sub (i t) (i s), ← integral_const_mul]
    refine integral_mono ((integrable (((cont (c t)).sub (cont (c s))).pow 2) cw kw).const_mul _) ((i t).sub (i s)) fun x => ?_
    show κ / 2 * (((c t).1.1 x - (c s).1.1 x) ^ 2 * (u x * u x)) ≤ (see k ((c t).1.1 x, x) * (a x * (u x * u x)) - see h ((c t).1.1 x, x) * (b x * (u x * u x))) - (see k ((c s).1.1 x, x) * (a x * (u x * u x)) - see h ((c s).1.1 x, x) * (b x * (u x * u x)))
    by_cases hx : u x = 0
    · rw [hx]; simp
    have xp : dist x p ≤ r / 4 := by by_contra no; exact hx (uo x no)
    have tx := ht x (subset_tsupport u hx)
    have inI : ∀ τ ∈ uIcc ((c s).1.1 x) ((c t).1.1 x), τ ∈ I := fun τ hτ => cI.uIcc_subset (inn _ _) (inn _ _) hτ
    have := above (f := fun τ => a x * see k (τ, x) - b x * see h (τ, x)) (f' := fun τ => a x * see' k (τ, x) - b x * see' h (τ, x)) (f'' := fun τ => a x * see'' k (τ, x) - b x * see'' h (τ, x)) (a := (c s).1.1 x) (b := (c t).1.1 x) (κ := κ)
      (fun τ hτ => ((l.first k x τ (inI τ hτ)).const_mul _).sub ((l.first h x τ (inI τ hτ)).const_mul _)) (fun τ hτ => ((l.second k x τ (inI τ hτ)).const_mul _).sub ((l.second h x τ (inI τ hτ)).const_mul _)) (by show see' h _ * see' k _ - see' k _ * see' h _ = 0; ring) (fun τ hτ => by
        refine (hr (y := (τ, x)) ?_).le
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by show dist x p < r; linarith⟩
        show dist τ ((c s).1.1 p) < r
        rw [Real.dist_eq]
        have h₁ := abs_sub_left_of_mem_uIcc hτ
        have h₂ := lipschitz (c s) x p
        have h₃ := abs_sub_le τ ((c s).1.1 x) ((c s).1.1 p)
        linarith)
    beta_reduce at this
    nlinarith [mul_self_nonneg (u x)]
  have nn : ∀ t, 0 ≤ ∫ x, ((c t).1.1 x - (c s).1.1 x) ^ 2 * (u x * u x) ∂m := fun t => integral_nonneg fun x => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  have z : ∫ x, ((c s).1.1 x - (c s).1.1 x) ^ 2 * (u x * u x) ∂m = 0 := by simp
  have min : IsLocalMin G s := low.mono fun t ht => by nlinarith [nn t]
  have dG0 : HasDerivAt G 0 s := by have := dG.hasDerivAt; rwa [min.hasDerivAt_eq_zero this] at this
  refine squeeze (C := 2 / κ) dG0 (low.mono fun t ht => ?_)
  rw [z, sub_zero, abs_of_nonneg (nn t), div_mul_eq_mul_div, le_div_iff₀ κ0]
  linarith [le_abs_self (G t - G s)]

theorem small {χ : Y → ℝ} (hχ : Continuous χ) (kχ : HasCompactSupport χ) (pos : ∀ x, 0 ≤ χ x) : HasDerivAt (fun t => ∫ x, ((c t).1.1 x - (c s).1.1 x) ^ 2 * χ x ∂m) 0 s := by
  obtain ⟨w, cw, kw, w0, w1, dw⟩ : ∃ w : Y → ℝ, Continuous w ∧ HasCompactSupport w ∧ (∀ x, 0 ≤ w x) ∧ (∀ x ∈ tsupport χ, 1 ≤ w x) ∧ HasDerivAt (fun t => ∫ x, ((c t).1.1 x - (c s).1.1 x) ^ 2 * w x ∂m) 0 s := by
    refine kχ.isCompact.induction_on (p := fun C => ∃ w : Y → ℝ, Continuous w ∧ HasCompactSupport w ∧ (∀ x, 0 ≤ w x) ∧ (∀ x ∈ C, 1 ≤ w x) ∧ HasDerivAt (fun t => ∫ x, ((c t).1.1 x - (c s).1.1 x) ^ 2 * w x ∂m) 0 s) ?_ ?_ ?_ ?_
    · refine ⟨fun _ => 0, continuous_const, HasCompactSupport.zero, fun _ => le_rfl, fun _ h => h.elim, ?_⟩
      simp only [mul_zero, integral_zero]
      exact hasDerivAt_const s 0
    · exact fun _ _ h ⟨w, cw, kw, w0, w1, dw⟩ => ⟨w, cw, kw, w0, fun x hx => w1 x (h hx), dw⟩
    · rintro _ _ ⟨w, cw, kw, w0, w1, dw⟩ ⟨v, cv, kv, v0, v1, dv⟩
      refine ⟨fun x => w x + v x, cw.add cv, kw.add kv, fun x => add_nonneg (w0 x) (v0 x), fun x hx => ?_, ?_⟩
      · rcases hx with h | h
        · linarith [w1 x h, v0 x]
        · linarith [v1 x h, w0 x]
      · have := dw.add dv
        rw [add_zero] at this
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        show _ = (∫ x, ((c t).1.1 x - (c s).1.1 x) ^ 2 * w x ∂m) + ∫ x, ((c t).1.1 x - (c s).1.1 x) ^ 2 * v x ∂m
        rw [← integral_add (integrable (((cont (c t)).sub (cont (c s))).pow 2) cw kw) (integrable (((cont (c t)).sub (cont (c s))).pow 2) cv kv)]
        exact integral_congr_ae (Eventually.of_forall fun x => mul_add _ _ _)
    · intro p _
      obtain ⟨w, cw, kw, w0, one, dw⟩ := g.slow S l oI cI p
      exact ⟨{x | w x = 1}, mem_nhdsWithin_of_mem_nhds one, w, cw, kw, w0, fun x hx => ge_of_eq hx, dw⟩
  obtain ⟨C, hC⟩ := kχ.exists_bound_of_continuous hχ
  have C0 : 0 ≤ |C| := abs_nonneg C
  refine squeeze (C := |C|) dw (Eventually.of_forall fun t => ?_)
  have z : ∀ χ : Y → ℝ, ∫ x, ((c s).1.1 x - (c s).1.1 x) ^ 2 * χ x ∂m = 0 := fun χ => by simp
  rw [z, z, sub_zero, sub_zero, abs_of_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (pos x)), abs_of_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (w0 x)), ← integral_const_mul]
  refine integral_mono (integrable (((cont (c t)).sub (cont (c s))).pow 2) hχ kχ) ((integrable (((cont (c t)).sub (cont (c s))).pow 2) cw kw).const_mul _) fun x => ?_
  show ((c t).1.1 x - (c s).1.1 x) ^ 2 * χ x ≤ |C| * (((c t).1.1 x - (c s).1.1 x) ^ 2 * w x)
  have : χ x ≤ |C| * w x := by
    by_cases hx : x ∈ tsupport χ
    · exact ((le_abs_self _).trans ((hC x).trans (le_abs_self C))).trans (le_mul_of_one_le_right C0 (w1 x hx))
    · rw [image_eq_zero_of_notMem_tsupport hx]; exact mul_nonneg C0 (w0 x)
  calc _ ≤ ((c t).1.1 x - (c s).1.1 x) ^ 2 * (|C| * w x) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
    _ = _ := by ring

/-- **No place goes back in time**, on average with any weight. -/
theorem rises {u : Y → ℝ} (su : u ∈ 𝒮) (cu : HasCompactSupport u) : ∃ d, 0 ≤ d ∧ HasDerivAt (fun t => ∫ x, (c t).1.1 x * (u x * u x) ∂m) d s := by
  have hu := S.cont u su
  let p : Test 𝒮 := ⟨fun x => √((lapse (c s) x)⁻¹) * u x, S.mul _ (S.root _ (l.even _) (l.positive _)) u su, cu.mul_left⟩
  have hp := S.cont _ p.2.1
  have sq : ∀ x, lapse (c s) x * p.1 x * p.1 x = u x * u x := fun x => by
    show lapse (c s) x * (√((lapse (c s) x)⁻¹) * u x) * (√((lapse (c s) x)⁻¹) * u x) = u x * u x
    have h₁ := Real.mul_self_sqrt (inv_nonneg.mpr (l.positive (c s) x).le)
    have h₂ := mul_inv_cancel₀ (l.positive (c s) x).ne'
    linear_combination lapse (c s) x * u x * u x * h₁ + u x * u x * h₂
  set h := ask (c s) (push p) with hh
  let F : ℝ → ℝ := fun t => ∫ x, see h ((c t).1.1 x, x) * p.1 x ∂m
  have dF : HasDerivAt F (deriv F s) s := (g.all h p).hasDerivAt
  obtain ⟨B, r, B0, r0, hB⟩ := bent oI l.joint (c s) h cu.isCompact
  have dE := g.small S l oI cI (continuous_abs.comp hp) (p.2.2.comp_left abs_zero) fun x => abs_nonneg _
  have iu := fun t => integrable (m := m) (cont (c t)) (hu.mul hu) (cu.mul_left (f := u))
  have ih := fun t => integrable (m := m) (l.along h (c t)).1 hp p.2.2
  have zero : HasDerivAt (fun t => F t - ∫ x, (c t).1.1 x * (u x * u x) ∂m) 0 s := by
    refine squeeze (C := B) dE ?_
    filter_upwards [g.stays S l cu.isCompact r0] with t ht
    have z : ∫ x, ((c s).1.1 x - (c s).1.1 x) ^ 2 * (abs ∘ p.1) x ∂m = 0 := by simp
    rw [z, sub_zero, abs_of_nonneg (a := ∫ x, ((c t).1.1 x - (c s).1.1 x) ^ 2 * (abs ∘ p.1) x ∂m) (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (abs_nonneg _)), ← integral_const_mul]
    have e : ∀ t, F t - ∫ x, (c t).1.1 x * (u x * u x) ∂m = ∫ x, (see h ((c t).1.1 x, x) * p.1 x - (c t).1.1 x * (u x * u x)) ∂m := fun t => (integral_sub (ih t) (iu t)).symm
    have it : ∀ t, Integrable (fun x => see h ((c t).1.1 x, x) * p.1 x - (c t).1.1 x * (u x * u x)) m := fun t => (ih t).sub (iu t)
    rw [e, e, ← integral_sub (it t) (it s)]
    refine norm_integral_le_of_norm_le (f := fun x => (see h ((c t).1.1 x, x) * p.1 x - (c t).1.1 x * (u x * u x)) - (see h ((c s).1.1 x, x) * p.1 x - (c s).1.1 x * (u x * u x))) ((integrable (((cont (c t)).sub (cont (c s))).pow 2) (continuous_abs.comp hp) (p.2.2.comp_left abs_zero)).const_mul B) (Eventually.of_forall fun x => ?_)
    show |(see h ((c t).1.1 x, x) * p.1 x - (c t).1.1 x * (u x * u x)) - (see h ((c s).1.1 x, x) * p.1 x - (c s).1.1 x * (u x * u x))| ≤ B * (((c t).1.1 x - (c s).1.1 x) ^ 2 * |p.1 x|)
    by_cases hx : u x = 0
    · have : p.1 x = 0 := by show √((lapse (c s) x)⁻¹) * u x = 0; rw [hx, mul_zero]
      rw [this, hx]; simp
    have tx := ht x (subset_tsupport u hx)
    have inI : ∀ τ ∈ uIcc ((c s).1.1 x) ((c t).1.1 x), τ ∈ I := fun τ hτ => cI.uIcc_subset (inn _ _) (inn _ _) hτ
    have bd : ∀ τ ∈ uIcc ((c s).1.1 x) ((c t).1.1 x), |see'' h (τ, x)| ≤ B := fun τ hτ => hB x (subset_tsupport u hx) τ (inI τ hτ) ((abs_sub_left_of_mem_uIcc hτ).trans tx)
    have rs : see' h ((c s).1.1 x, x) = lapse (c s) x * p.1 x := l.rate _ _ _
    have h₁ := above (f := fun τ => see h (τ, x) - see' h ((c s).1.1 x, x) * τ) (f' := fun τ => see' h (τ, x) - see' h ((c s).1.1 x, x) * 1) (f'' := fun τ => see'' h (τ, x)) (a := (c s).1.1 x) (b := (c t).1.1 x) (κ := -B)
      (fun τ hτ => (l.first h x τ (inI τ hτ)).sub ((hasDerivAt_id τ).const_mul _)) (fun τ hτ => (l.second h x τ (inI τ hτ)).sub_const _) (by beta_reduce; ring) (fun τ hτ => (abs_le.mp (bd τ hτ)).1)
    have h₂ := above (f := fun τ => see' h ((c s).1.1 x, x) * τ - see h (τ, x)) (f' := fun τ => see' h ((c s).1.1 x, x) * 1 - see' h (τ, x)) (f'' := fun τ => -see'' h (τ, x)) (a := (c s).1.1 x) (b := (c t).1.1 x) (κ := -B)
      (fun τ hτ => ((hasDerivAt_id τ).const_mul _).sub (l.first h x τ (inI τ hτ))) (fun τ hτ => (l.second h x τ (inI τ hτ)).const_sub _) (by beta_reduce; ring) (fun τ hτ => by linarith [(abs_le.mp (bd τ hτ)).2])
    beta_reduce at h₁ h₂
    have key : (see h ((c t).1.1 x, x) * p.1 x - (c t).1.1 x * (u x * u x)) - (see h ((c s).1.1 x, x) * p.1 x - (c s).1.1 x * (u x * u x)) = (see h ((c t).1.1 x, x) - see h ((c s).1.1 x, x) - see' h ((c s).1.1 x, x) * ((c t).1.1 x - (c s).1.1 x)) * p.1 x := by
      rw [← sq x, rs]; ring
    rw [key, abs_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
    · nlinarith [sq_nonneg ((c t).1.1 x - (c s).1.1 x), mul_nonneg B0 (sq_nonneg ((c t).1.1 x - (c s).1.1 x))]
    · nlinarith [sq_nonneg ((c t).1.1 x - (c s).1.1 x), mul_nonneg B0 (sq_nonneg ((c t).1.1 x - (c s).1.1 x))]
  refine ⟨deriv F s, g.pos p, ?_⟩
  have := dF.sub zero
  rw [sub_zero] at this
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  show _ = F t - (F t - _)
  rw [sub_sub_cancel]

end Goes

variable [m.IsOpenPosMeasure]

/-- Two functions with the same means for all weights are the same. -/
theorem alike (S : Smooth 𝒮) {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) (h : ∀ χ : Test 𝒮, ∫ x, f x * χ.1 x ∂m = ∫ x, g x * χ.1 x ∂m) (p : Y) : f p = g p := by
  by_contra no
  have d : 0 < (f p - g p) * (f p - g p) := mul_self_pos.mpr (sub_ne_zero.mpr no)
  have cd : Continuous fun x => (f p - g p) * (f x - g x) := continuous_const.mul (hf.sub hg)
  obtain ⟨u, su, cu, uo, one⟩ := weight S p (cd.continuousAt.eventually (lt_mem_nhds d))
  have hu := S.cont u su
  have ku : HasCompactSupport fun y => u y * u y := cu.mul_left
  have pos : 0 < ∫ x, (f p - g p) * (f x - g x) * (u x * u x) ∂m := by
    refine (cd.mul (hu.mul hu)).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p) ku.mul_left (fun x => ?_) ?_
    · show 0 ≤ (f p - g p) * (f x - g x) * (u x * u x)
      by_cases hx : 0 < (f p - g p) * (f x - g x)
      · exact mul_nonneg hx.le (mul_self_nonneg _)
      · rw [uo x hx, mul_zero, mul_zero]
    · show (f p - g p) * (f p - g p) * (u p * u p) ≠ 0
      rw [one.self_of_nhds, mul_one, mul_one]
      exact d.ne'
  have e : ∫ x, (f p - g p) * (f x - g x) * (u x * u x) ∂m = (f p - g p) * ((∫ x, f x * (u x * u x) ∂m) - ∫ x, g x * (u x * u x) ∂m) := by
    rw [← integral_sub (integrable hf (hu.mul hu) ku) (integrable hg (hu.mul hu) ku), ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; ring)
  have same := h ⟨fun x => u x * u x, S.mul u su u su, ku⟩
  beta_reduce at same
  rw [e, same, sub_self, mul_zero] at pos
  exact lt_irrefl _ pos

omit [BorelSpace Y] [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] in
/-- No two times at a place have the same values of all waves. -/
theorem apart (l : Waves I m see see' see'' σ ask push lapse) (x : Y) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (h : ∀ k, see k (t, x) = see k (s, x)) : t = s := by
  by_contra no
  have p : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr fun e => no e.symm)
  obtain ⟨F, η, r, η0, r0, hF⟩ := l.tells t ht x (|s - t| / 2) (by linarith)
  obtain ⟨k, -, far | far⟩ := hF s hs (by linarith)
  · have := far s hs x (by rw [sub_self, abs_zero]; exact r0.le) (by rw [dist_self]; exact r0.le)
    linarith [h k]
  · have := far s hs x (by rw [sub_self, abs_zero]; exact r0.le) (by rw [dist_self]; exact r0.le)
    linarith [h k]

/-- **Every place goes forward in time, or stays**, if no energy is negative on the way. -/
theorem forward (S : Smooth 𝒮) (l : Waves I m see see' see'' σ ask push lapse) (oI : IsOpen I) (cI : I.OrdConnected) (g : ∀ s, Goes m see ask push c s) {a b : ℝ} (ab : a ≤ b) (x : Y) : (c a).1.1 x ≤ (c b).1.1 x := by
  by_contra no
  push_neg at no
  obtain ⟨u, su, cu, uo, one⟩ := weight S x ((isOpen_lt (cont (c b)) (cont (c a))).mem_nhds no)
  have hu := S.cont u su
  have mono : Monotone fun t => ∫ y, (c t).1.1 y * (u y * u y) ∂m := by
    refine monotone_of_deriv_nonneg (fun s => ?_) fun s => ?_
    · obtain ⟨d, -, hd⟩ := (g s).rises S l oI cI su cu
      exact hd.differentiableAt
    · obtain ⟨d, d0, hd⟩ := (g s).rises S l oI cI su cu
      rwa [hd.deriv]
  have h : ∫ y, (c a).1.1 y * (u y * u y) ∂m ≤ ∫ y, (c b).1.1 y * (u y * u y) ∂m := mono ab
  have ku : HasCompactSupport fun y => u y * u y := cu.mul_left
  have pos : 0 < ∫ y, ((c a).1.1 y - (c b).1.1 y) * (u y * u y) ∂m := by
    refine (((cont (c a)).sub (cont (c b))).mul (hu.mul hu)).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) ku.mul_left (fun y => ?_) ?_
    · show 0 ≤ ((c a).1.1 y - (c b).1.1 y) * (u y * u y)
      by_cases hy : (c b).1.1 y < (c a).1.1 y
      · exact mul_nonneg (sub_nonneg.mpr hy.le) (mul_self_nonneg _)
      · rw [uo y hy, mul_zero, mul_zero]
    · show ((c a).1.1 x - (c b).1.1 x) * (u x * u x) ≠ 0
      rw [one.self_of_nhds, mul_one, mul_one]
      exact (sub_pos.mpr no).ne'
  have e : ∫ y, ((c a).1.1 y - (c b).1.1 y) * (u y * u y) ∂m = (∫ y, (c a).1.1 y * (u y * u y) ∂m) - ∫ y, (c b).1.1 y * (u y * u y) ∂m := by
    rw [← integral_sub (integrable (cont (c a)) (hu.mul hu) ku) (integrable (cont (c b)) (hu.mul hu) ku)]
    exact integral_congr_ae (Eventually.of_forall fun x => sub_mul _ _ _)
  linarith

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {W : K → J ≃ₗᵢ[ℂ] J} {μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ} {Ω : J}

/-- The questions about the field on the moment `T`, as operators. -/
noncomputable def field (W : K → J ≃ₗᵢ[ℂ] J) (ask : Moment I o 𝒮 → Q ≃ₗ[ℝ] K) (T : Moment I o 𝒮) (q : Q) : J →L[ℂ] J := (W (ask T q)).toContinuousLinearEquiv.toContinuousLinearMap

/-- **For a free field the energies say what is later, in any number of dimensions.** If on some way from the moment `S` to the moment `T` no question draws energy without limit, then `T` is at no place earlier than `S`. -/
theorem ahead [Nontrivial J] (S : Smooth 𝒮) (l : Waves I m see see' see'' σ ask push lapse) (oI : IsOpen I) (cI : I.OrdConnected) (w : Kicks.Weyl W σ) {T U : Moment I o 𝒮} (h : After (field W ask) T U) (x : Y) : T.1.1 x ≤ U.1.1 x := by
  obtain ⟨c, ca, cb, rate⟩ := Drawn.forward (ι := ask) w h
  have g : ∀ s, Goes m see ask push c s := fun s => by
    refine ⟨fun h χ => ?_, fun χ => ?_⟩
    · obtain ⟨d, hd, -⟩ := rate s (push χ) ((ask (c s)).symm h)
      simp only [(ask (c s)).apply_symm_apply, l.pair] at hd
      exact hd.differentiableAt
    · obtain ⟨d, hd, pos⟩ := rate s (push χ) (push χ)
      simp only [l.pair] at hd
      rw [hd.deriv]
      exact pos rfl
  have := forward S l oI cI g zero_le_one x
  rwa [ca, cb] at this

variable [ProperSpace Y] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **This spacetime with its smooth moments is an account of the bare questions about the field.** The two facts that are used of the vacuum are known. `Rest`: the answers have a normal distribution, and the waves lead from the vacuum to near every state. `way`: from every moment there is a way to every later one, on which the rates of the waves come from the energy that they carry through the moments. -/
theorem account [Nontrivial J] (S : Smooth 𝒮) (fine : Even.Fine fun T : Moment I o 𝒮 => T.1) (l : Waves I m see see' see'' σ ask push lapse) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment I o 𝒮, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o 𝒮, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s) :
    Account (field W ask) fun T : Moment I o 𝒮 => Even.upto T.1 :=
  ⟨Even.moments oI cI ho fine, fun T U => ⟨fun h => Even.nowhere.mpr (ahead S l oI cI w h), fun h => by
    obtain ⟨c, ca, cb, hc⟩ := way T U (Even.nowhere.mp h)
    exact Vacuum.allows (ι := ask) w e ca cb fun s => by
      obtain ⟨v, v', h⟩ := hc s
      exact ⟨_, Vacuum.flows h⟩⟩⟩

/-- **The bare questions about a free quantum field have the spacetime of the field as their only account.** Take away from every question the time and the place where it is asked. Let some spacetime `M` have moments such that one occasion is later than another one, by the energies that the questions add, if and only if its moment in `M` is nowhere earlier. Then `M` is the spacetime of the field: there is a one-to-one map that keeps nearness, that keeps which event can influence which, and that takes the moment `T` to the moment of the same occasion in `M`. Space may have any number of dimensions and any curvature, and time may have a beginning and an end. -/
theorem only [Nontrivial J] (S : Smooth 𝒮) (fine : Even.Fine fun T : Moment I o 𝒮 => T.1) (l : Waves I m see see' see'' σ ask push lapse) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment I o 𝒮, (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o 𝒮, c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s)
    {M : Type*} [TopologicalSpace M] [PartialOrder M] [T2Space M] {P : Moment I o 𝒮 → Set M} (a : Account (field W ask) P) (n : Nudges P) :
    ∃ θ : Even.Event I Y ≃ₜ M, (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ T p, p ∈ Even.upto T.1 ↔ θ p ∈ P T :=
  emerges (account S fine l oI cI ho w e way) a (Even.nudges cI fine) n

#print axioms Goes.close
#print axioms Goes.rises
#print axioms forward
#print axioms ahead
#print axioms account
#print axioms only
end Ripples
