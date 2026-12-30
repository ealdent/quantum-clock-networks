import Ends
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space

/- **Answers with a pole on the line, and weights with sharp ends.** A family of states depends smoothly on a point in a half-plane. What an instant sees of a state has a pole one step before the edge of the half-plane. If the instants are averaged with a weight that has sharp ends, then states that come near to nothing are seen as something. So the average belongs to no operator. -/
namespace Blur
open MeasureTheory Filter Topology Metric Set Ends
open scoped InnerProductSpace

/-- The half-plane of the points. -/
def far : Set ℂ := {z | 1 / 2 < z.re}

theorem far_open : IsOpen far := isOpen_lt continuous_const Complex.continuous_re

theorem far_ball {z : ℂ} (hz : z ∈ far) : ∃ r > 0, ∀ w ∈ ball z r, 1 / 2 + r ≤ w.re := by
  have h : 1 / 2 < z.re := hz
  refine ⟨(z.re - 1 / 2) / 2, by linarith, fun w hw => ?_⟩
  rw [mem_ball, dist_eq_norm] at hw
  have := (abs_le.mp (Complex.abs_re_le_norm (w - z))).1
  rw [Complex.sub_re] at this
  linarith

/-- The pole of the instant `t`. -/
noncomputable def pole (t : ℝ) : ℂ := 1 - t * Complex.I

theorem pole_re (t : ℝ) : (pole t).re = 1 := by simp [pole]

theorem pole_continuous : Continuous pole := by unfold pole; fun_prop

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A family of states that depends smoothly on the point and is bounded away from the edge. -/
structure Fair (U : ℂ → E) : Prop where
  smooth : ∀ e, DifferentiableOn ℂ (fun z => ⟪e, U z⟫_ℂ) far
  bounded : ∀ η > 0, ∃ C, 0 ≤ C ∧ ∀ z : ℂ, 1 / 2 + η ≤ z.re → ‖U z‖ ≤ C

variable {μ : Measure ℝ} {G : ℝ → E}

/-- Sums over all instants depend smoothly on the point. -/
theorem sums (m : AEStronglyMeasurable G μ) (i : Integrable (fun t => ‖G t‖) μ) {U : ℂ → E} (hU : Fair U) {k : ℂ → ℝ → ℂ} (km : ∀ z ∈ far, AEStronglyMeasurable (k z) μ)
    (ks : ∀ t, DifferentiableOn ℂ (fun z => k z t) far) (kb : ∀ z ∈ far, ∀ t, ‖k z t‖ ≤ 1) : DifferentiableOn ℂ (fun z => ∫ t, k z t * ⟪G t, U z⟫_ℂ ∂μ) far := fun z hz => by
  obtain ⟨r, r0, hr⟩ := far_ball hz
  obtain ⟨C, C0, hC⟩ := hU.bounded r r0
  have sub : ball z r ⊆ far := fun w hw => show 1 / 2 < w.re by linarith [hr w hw]
  refine (holo (F := fun z t => k z t * ⟪G t, U z⟫_ℂ) (bound := fun t => ‖G t‖ * C) r0 (i.mul_const C) (fun w hw => (km w (sub hw)).mul (m.inner aestronglyMeasurable_const)) (Eventually.of_forall fun t => ((ks t).mul (hU.smooth (G t))).mono sub) (Eventually.of_forall fun t w hw => ?_)).differentiableWithinAt
  rw [norm_mul]
  calc _ ≤ 1 * (‖G t‖ * C) := mul_le_mul (kb w (sub hw) t) ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC w (hr w hw)) (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The pole taken out. -/
noncomputable def rest (U : ℂ → E) (e : E) (t : ℝ) (z : ℂ) : ℂ := dslope (fun z => ⟪e, U z⟫_ℂ) (pole t) z

theorem rest_smooth {U : ℂ → E} (hU : Fair U) (e : E) (t : ℝ) : DifferentiableOn ℂ (rest U e t) far := fun z hz => by
  have p : pole t ∈ far := show 1 / 2 < (pole t).re by rw [pole_re]; norm_num
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases h : z = pole t
  · obtain ⟨s, hs⟩ := (hU.smooth e).analyticAt (far_open.mem_nhds p)
    rw [h]
    exact (hs.has_fpower_series_dslope_fslope).analyticAt.differentiableAt
  · exact (differentiableAt_dslope_of_ne h).mpr ((hU.smooth e z hz).differentiableAt (far_open.mem_nhds hz))

theorem rest_eq (U : ℂ → E) (e : E) {t : ℝ} {z : ℂ} (h : z ≠ pole t) : rest U e t z = (z - pole t)⁻¹ * (⟪e, U z⟫_ℂ - ⟪e, U (pole t)⟫_ℂ) := by
  rw [rest, dslope_of_ne _ h, slope_def_module, smul_eq_mul]

theorem rest_bounded {U : ℂ → E} (hU : Fair U) {η : ℝ} (e0 : 0 < η) : ∃ C, 0 ≤ C ∧ ∀ (e : E) (t : ℝ) (z : ℂ), 1 / 2 + η ≤ z.re → ‖rest U e t z‖ ≤ ‖e‖ * C := by
  obtain ⟨C, C0, hC⟩ := hU.bounded (min η (1 / 8)) (lt_min e0 (by norm_num))
  refine ⟨8 * C, by positivity, fun e t z hz => ?_⟩
  have b : ∀ w : ℂ, 1 / 2 + min η (1 / 8) ≤ w.re → ‖⟪e, U w⟫_ℂ‖ ≤ ‖e‖ * C := fun w hw => (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC w hw) (norm_nonneg _))
  have re : ∀ w ∈ ball (pole t) (1 / 4), 3 / 4 < w.re := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have := (abs_le.mp (Complex.abs_re_le_norm (w - pole t))).1
    rw [Complex.sub_re, pole_re] at this
    linarith
  have d : ∀ w ∈ ball (pole t) (1 / 4), ‖deriv (fun z => ⟪e, U z⟫_ℂ) w‖ ≤ ‖e‖ * (8 * C) := fun w hw => by
    have s : ∀ v ∈ closedBall w (1 / 8), 5 / 8 ≤ v.re := fun v hv => by
      rw [mem_closedBall, dist_eq_norm] at hv
      have := (abs_le.mp (Complex.abs_re_le_norm (v - w))).1
      rw [Complex.sub_re] at this
      linarith [re w hw]
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1 / 8) (C := ‖e‖ * C) (f := fun z => ⟪e, U z⟫_ℂ) (by norm_num) ((hU.smooth e).mono fun v hv => show 1 / 2 < v.re by linarith [s v (closure_ball_subset_closedBall hv)]).diffContOnCl fun v hv => b v (by linarith [s v (sphere_subset_closedBall hv), min_le_right η (1 / 8)])
    refine this.trans (le_of_eq ?_)
    ring
  by_cases near : z ∈ ball (pole t) (1 / 4)
  · by_cases h : z = pole t
    · rw [h, rest, dslope_same]
      exact d _ (mem_ball_self (by norm_num))
    · have m := (convex_ball (pole t) (1 / 4)).norm_image_sub_le_of_norm_deriv_le (f := fun z => ⟪e, U z⟫_ℂ) (fun w hw => ((hU.smooth e) w (show 1 / 2 < w.re by linarith [re w hw])).differentiableAt (far_open.mem_nhds (show 1 / 2 < w.re by linarith [re w hw]))) d (mem_ball_self (by norm_num)) near
      rw [rest_eq U e h, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h)), mul_comm]
      exact m
  · have q : 1 / 4 ≤ ‖z - pole t‖ := by rwa [mem_ball, dist_eq_norm, not_lt] at near
    have h : z ≠ pole t := fun h => by rw [h, sub_self, norm_zero] at q; norm_num at q
    rw [rest_eq U e h, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
    have b1 := b z (by linarith [min_le_left η (1 / 8)])
    have b2 := b (pole t) (by rw [pole_re]; linarith [min_le_right η (1 / 8)])
    have p : 0 ≤ ‖e‖ * C := by positivity
    calc _ ≤ ‖e‖ * C + ‖e‖ * C := (norm_sub_le _ _).trans (add_le_add b1 b2)
      _ ≤ _ := by nlinarith

theorem rest_sums (ac : μ ≪ volume) (m : AEStronglyMeasurable G μ) (i : Integrable (fun t => ‖G t‖) μ) {U : ℂ → E} (hU : Fair U) (c : Continuous fun t => U (pole t)) :
    DifferentiableOn ℂ (fun z => ∫ t, rest U (G t) t z ∂μ) far ∧ ∀ z ∈ far, Integrable (fun t => rest U (G t) t z) μ := by
  have ms : ∀ z, AEStronglyMeasurable (fun t => rest U (G t) t z) μ := fun z => by
    have a : AEStronglyMeasurable (fun t => (z - pole t)⁻¹ * (⟪G t, U z⟫_ℂ - ⟪G t, U (pole t)⟫_ℂ)) μ :=
      ((show Measurable fun t => (z - pole t)⁻¹ from (measurable_const.sub pole_continuous.measurable).inv).aestronglyMeasurable).mul ((m.inner aestronglyMeasurable_const).sub (m.inner c.aestronglyMeasurable))
    refine a.congr ?_
    have ne : ∀ᵐ t ∂μ, t ≠ -z.im := ac.ae_le (compl_mem_ae_iff.mpr (measure_singleton _))
    filter_upwards [ne] with t ht
    refine (rest_eq U (G t) fun h => ht ?_).symm
    rw [h]
    simp [pole]
  have key : ∀ z ∈ far, ∃ r > 0, ball z r ⊆ far ∧ ∃ C, ∀ w ∈ ball z r, ∀ t, ‖rest U (G t) t w‖ ≤ ‖G t‖ * C := fun z hz => by
    obtain ⟨r, r0, hr⟩ := far_ball hz
    obtain ⟨C, -, hC⟩ := rest_bounded hU r0
    exact ⟨r, r0, fun w hw => show 1 / 2 < w.re by linarith [hr w hw], C, fun w hw t => hC (G t) t w (hr w hw)⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨r, r0, sub, C, hC⟩ := key z hz
    exact (holo (F := fun z t => rest U (G t) t z) r0 (i.mul_const C) (fun w _ => ms w) (Eventually.of_forall fun t => (rest_smooth hU (G t) t).mono sub) (Eventually.of_forall fun t w hw => hC w hw t)).differentiableWithinAt
  · obtain ⟨r, r0, sub, C, hC⟩ := key z hz
    exact (i.mul_const C).mono' (ms z) (Eventually.of_forall fun t => hC z (mem_ball_self r0) t)

/-- **States that come near to nothing are seen as something.** Let the weight `f` vanish on a stretch, and let `G` be such that no state is seen by it, among the states that belong to points far to the right. What an instant sees of the state at `z` is `P z + A z / (2 (s - 1)) + D z / (2 (s + 1))` with `s = z + i t`. Then `G` does not see `A` at the poles either. -/
theorem blind {f : ℝ → ℝ} (fi : Integrable f) (f0 : ∀ t, 0 ≤ f t) {a b : ℝ} (ab : a < b) (fz : ∀ t ∈ Ioo a b, f t = 0) (hμ : μ = volume.withDensity fun t => ENNReal.ofReal (f t))
    (m : AEStronglyMeasurable G μ) (i : Integrable (fun t => ‖G t‖) μ) {P A D : ℂ → E} (hP : Fair P) (hA : Fair A) (hD : Fair D) (c : Continuous fun t => A (pole t)) {R : ℝ}
    (h : ∀ z : ℂ, R < z.re → ∫ t, ⟪G t, P z + (2 * (z - pole t))⁻¹ • A z + (2 * (z - pole t + 2))⁻¹ • D z⟫_ℂ ∂μ = 0) : ∫ t, ⟪G t, A (pole t)⟫_ℂ ∂μ = 0 := by
  have ac : μ ≪ volume := hμ ▸ withDensity_absolutelyContinuous _ _
  have fm : AEMeasurable (fun t => ENNReal.ofReal (f t)) volume := fi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have turn : ∀ g : ℝ → ℂ, ∫ t, g t ∂μ = ∫ t, (f t : ℂ) * g t := fun g => by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul₀ fm (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show (ENNReal.ofReal (f t)).toReal • g t = _
    rw [ENNReal.toReal_ofReal (f0 t), Complex.real_smul]
  have turn' : ∀ g : ℝ → ℂ, Integrable g μ → Integrable fun t => (f t : ℂ) * g t := fun g hg => by
    rw [hμ, integrable_withDensity_iff_integrable_smul₀' fm (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)] at hg
    refine hg.congr (Eventually.of_forall fun t => ?_)
    show (ENNReal.ofReal (f t)).toReal • g t = _
    rw [ENNReal.toReal_ofReal (f0 t), Complex.real_smul]
  have re : ∀ (z : ℂ) (t : ℝ), (z - pole t).re = z.re - 1 := fun z t => by rw [Complex.sub_re, pole_re]
  have re2 : ∀ (z : ℂ) (t : ℝ), (z - pole t + 2).re = z.re + 1 := fun z t => by rw [Complex.add_re, re]; norm_num; ring
  have pm : Measurable pole := pole_continuous.measurable
  -- the three parts
  obtain ⟨rs, ri⟩ := rest_sums ac m i hA c
  have s1 := sums (k := fun _ _ => 1) m i hP (fun _ _ => aestronglyMeasurable_const) (fun _ => differentiableOn_const _) fun _ _ _ => by simp
  have s2 := sums (k := fun z t => (z - pole t + 2)⁻¹) m i hD (fun z _ => ((measurable_const.sub pm).add_const 2).inv.aestronglyMeasurable) (fun t z hz => by
      have h : 1 / 2 < z.re := hz
      have : z - pole t + 2 ≠ 0 := fun e => by
        have := congrArg Complex.re e
        rw [re2, Complex.zero_re] at this
        linarith
      exact (((differentiableAt_id.sub_const _).add_const _).inv this).differentiableWithinAt) fun z hz t => by
    have h : 1 / 2 < z.re := hz
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have := Complex.abs_re_le_norm (z - pole t + 2)
    rw [re2, abs_of_pos (by linarith)] at this
    linarith
  simp only [one_mul] at s1
  have int : ∀ {U : ℂ → E}, Fair U → ∀ z : ℂ, 1 / 2 < z.re → Integrable (fun t => ⟪G t, U z⟫_ℂ) μ := fun {U} _ z _ =>
    (i.mul_const ‖U z‖).mono' (m.inner aestronglyMeasurable_const) (Eventually.of_forall fun t => norm_inner_le_norm _ _)
  have intk : ∀ {U : ℂ → E}, Fair U → ∀ z : ℂ, 1 / 2 < z.re → ∀ k : ℝ → ℂ, AEStronglyMeasurable k μ → (∃ K, ∀ t, ‖k t‖ ≤ K) → Integrable (fun t => k t * ⟪G t, U z⟫_ℂ) μ := fun {U} _ z _ k hk ⟨K, hK⟩ => by
    refine ((i.mul_const ‖U z‖).const_mul K).mono' (hk.mul (m.inner aestronglyMeasurable_const)) (Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul (hK t) (norm_inner_le_norm _ _) (norm_nonneg _) ((norm_nonneg _).trans (hK t))
  obtain ⟨C, C0, hC⟩ := hA.bounded (1 / 2) (by norm_num)
  have ia : Integrable (fun t => ⟪G t, A (pole t)⟫_ℂ) μ := (i.mul_const C).mono' (m.inner c.aestronglyMeasurable) (Eventually.of_forall fun t =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC _ (by rw [pole_re]; norm_num)) (norm_nonneg _)))
  have inv1 : ∀ z : ℂ, 1 < z.re → AEStronglyMeasurable (fun t => (z - pole t)⁻¹) μ ∧ ∃ K, ∀ t, ‖(z - pole t)⁻¹‖ ≤ K := fun z hz => ⟨(measurable_const.sub pm).inv.aestronglyMeasurable, (z.re - 1)⁻¹, fun t => by
    rw [norm_inv]
    refine inv_anti₀ (by linarith) ?_
    have := Complex.abs_re_le_norm (z - pole t)
    rwa [re, abs_of_pos (by linarith)] at this⟩
  have inv2 : ∀ z : ℂ, 1 < z.re → AEStronglyMeasurable (fun t => (z - pole t + 2)⁻¹) μ ∧ ∃ K, ∀ t, ‖(z - pole t + 2)⁻¹‖ ≤ K := fun z hz => ⟨((measurable_const.sub pm).add_const 2).inv.aestronglyMeasurable, (z.re + 1)⁻¹, fun t => by
    rw [norm_inv]
    refine inv_anti₀ (by linarith) ?_
    have := Complex.abs_re_le_norm (z - pole t + 2)
    rwa [re2, abs_of_pos (by linarith)] at this⟩
  let g : ℝ → ℂ := fun t => (f t : ℂ) * ⟪G t, A (pole t)⟫_ℂ
  have gi : Integrable g := turn' _ ia
  have gz : ∀ t ∈ Ioo a b, g t = 0 := fun t ht => by simp [g, fz t ht]
  let S₁ : ℂ → ℂ := fun z => ∫ t, ⟪G t, P z⟫_ℂ ∂μ
  let S₂ : ℂ → ℂ := fun z => ∫ t, (z - pole t + 2)⁻¹ * ⟪G t, D z⟫_ℂ ∂μ
  let S₃ : ℂ → ℂ := fun z => ∫ t, rest A (G t) t z ∂μ
  have tr : ∀ z : ℂ, trace g (z - 1) = ∫ t, (z - pole t)⁻¹ * ⟪G t, A (pole t)⟫_ℂ ∂μ := fun z => by
    rw [turn, trace]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show (f t : ℂ) * ⟪G t, A (pole t)⟫_ℂ * (z - 1 + t * Complex.I)⁻¹ = (f t : ℂ) * ((z - pole t)⁻¹ * ⟪G t, A (pole t)⟫_ℂ)
    rw [show z - pole t = z - 1 + t * Complex.I by unfold pole; ring]
    ring
  have split : ∀ z : ℂ, 1 < z.re → ∫ t, (z - pole t)⁻¹ * ⟪G t, A z⟫_ℂ ∂μ = trace g (z - 1) + S₃ z := fun z hz => by
    rw [tr, ← integral_add (ia.bdd_mul' (inv1 z hz).1 (Eventually.of_forall (inv1 z hz).2.choose_spec)) (ri z (show 1 / 2 < z.re by linarith))]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have : z ≠ pole t := fun e => by rw [e, pole_re] at hz; exact lt_irrefl _ hz
    show _ = (z - pole t)⁻¹ * ⟪G t, A (pole t)⟫_ℂ + rest A (G t) t z
    rw [rest_eq A (G t) this]
    ring
  have zero : ∀ z : ℂ, 1 < z.re → 2 * S₁ z + S₂ z + (trace g (z - 1) + S₃ z) = 0 := fun z hz => by
    have right : {z : ℂ | 1 < z.re} ⊆ far := fun w hw => show 1 / 2 < w.re by linarith [show 1 < w.re from hw]
    have d : DifferentiableOn ℂ (fun z => 2 * S₁ z + S₂ z + (trace g (z - 1) + S₃ z)) {z | 1 < z.re} := by
      refine (((s1.mono right).const_mul 2).add (s2.mono right)).add (DifferentiableOn.add (fun w hw => ?_) (rs.mono right))
      have : (w - 1).re ≠ 0 := by rw [Complex.sub_re, Complex.one_re]; linarith [show 1 < w.re from hw]
      exact ((trace_smooth gi gz (Or.inl this)).comp w (differentiableAt_id.sub_const 1)).differentiableWithinAt
    refine unique (c := 1) (d := max R 1) d (differentiableOn_const 0) (fun w hw => ?_) hz
    have w1 : 1 < w.re := (le_max_right _ _).trans_lt hw
    have w2 : 1 / 2 < w.re := by linarith
    have e := h w ((le_max_left _ _).trans_lt hw)
    have j1 := int hP w w2
    have j2 := intk hD w w2 _ (inv2 w w1).1 (inv2 w w1).2
    have j3 := intk hA w w2 _ (inv1 w w1).1 (inv1 w w1).2
    show 2 * S₁ w + S₂ w + (trace g (w - 1) + S₃ w) = 0
    rw [← split w w1]
    have e' : ∫ t, ⟪G t, P w + (2 * (w - pole t))⁻¹ • A w + (2 * (w - pole t + 2))⁻¹ • D w⟫_ℂ ∂μ = S₁ w + 2⁻¹ * (∫ t, (w - pole t)⁻¹ * ⟪G t, A w⟫_ℂ ∂μ) + 2⁻¹ * S₂ w := by
      have k3 : Integrable (fun t => 2⁻¹ * ((w - pole t)⁻¹ * ⟪G t, A w⟫_ℂ)) μ := j3.const_mul _
      have k2 : Integrable (fun t => 2⁻¹ * ((w - pole t + 2)⁻¹ * ⟪G t, D w⟫_ℂ)) μ := j2.const_mul _
      have k1 : Integrable (fun t => ⟪G t, P w⟫_ℂ + 2⁻¹ * ((w - pole t)⁻¹ * ⟪G t, A w⟫_ℂ)) μ := j1.add k3
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add j1 k3, ← integral_add k1 k2]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      show ⟪G t, P w + (2 * (w - pole t))⁻¹ • A w + (2 * (w - pole t + 2))⁻¹ • D w⟫_ℂ = ⟪G t, P w⟫_ℂ + 2⁻¹ * ((w - pole t)⁻¹ * ⟪G t, A w⟫_ℂ) + 2⁻¹ * ((w - pole t + 2)⁻¹ * ⟪G t, D w⟫_ℂ)
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, mul_inv, mul_inv]
      ring
    rw [e'] at e
    linear_combination 2 * e
  have goes : ∀ z : ℂ, z.re ≠ 0 → trace g z = 0 := fun z hz => by
    refine across gi ab gz (δ := 1 / 2) (by norm_num) (H := fun z => -(2 * S₁ (z + 1) + S₂ (z + 1) + S₃ (z + 1))) ?_ (fun w hw => ?_) hz
    · have goes_in : MapsTo (fun z : ℂ => z + 1) {z | -(1 / 2) < z.re} far := fun w hw => by
        show 1 / 2 < (w + 1).re
        rw [Complex.add_re, Complex.one_re]
        linarith [show -(1 / 2) < w.re from hw]
      have q : DifferentiableOn ℂ (fun z => 2 * S₁ z + S₂ z + S₃ z) far := ((s1.const_mul 2).add s2).add rs
      exact (q.comp (differentiableOn_id.add_const 1) goes_in).neg
    · have := zero (w + 1) (by rw [Complex.add_re, Complex.one_re]; linarith)
      rw [add_sub_cancel_right] at this
      linear_combination -this
  rw [turn]
  exact total gi fun x x0 => goes x (by simpa using x0.ne')

#print axioms far_open
#print axioms far_ball
#print axioms pole_re
#print axioms pole_continuous
#print axioms sums
#print axioms rest_smooth
#print axioms rest_eq
#print axioms rest_bounded
#print axioms rest_sums
#print axioms blind
end Blur
