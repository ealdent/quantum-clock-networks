import Origin
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/- The squares of the momenta on smooth states: they are symmetric and real, and smooth states come close to every state. -/
namespace Byparts
open Kasner MeasureTheory Filter Metric Flight
open scoped Topology InnerProductSpace ComplexConjugate

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A state moved by `s` steps in the quantity `x i`. -/
def shift (i : I) (s : ℝ) (f : State (volume : Measure (I → ℝ))) : State (volume : Measure (I → ℝ)) :=
  ⟨fun x => f (x + s • dir i), f.2.1.comp (by fun_prop), f.2.2.comp_homeomorph (Homeomorph.addRight (s • dir i))⟩

theorem shift_swap (i : I) (s : ℝ) (f g : State (volume : Measure (I → ℝ))) : ⟪shift i s f, g⟫_ℂ = ⟪f, shift i (-s) g⟫_ℂ := by
  rw [inner_eq, inner_eq, ← integral_add_right_eq_self (μ := (volume : Measure (I → ℝ))) (fun x => conj (f x) * shift i (-s) g x) (s • dir i)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show conj (f (x + s • dir i)) * g x = conj (f (x + s • dir i)) * g (x + s • dir i + -s • dir i)
  rw [neg_smul, add_neg_cancel_right]

/-- The slope of a smooth state, as a state. -/
noncomputable def sl (i : I) (f : State (volume : Measure (I → ℝ))) (h : ContDiff ℝ 1 f) : State (volume : Measure (I → ℝ)) := ⟨slope i f, (slope_smooth (m := 0) h i).continuous, slope_out h f.2.2 i⟩

theorem shift_path (i : I) (f : State (volume : Measure (I → ℝ))) (h : ContDiff ℝ 1 f) : HasDerivAt (fun s => shift i s f) (sl i f h) 0 := by
  have dh := h.differentiable le_rfl
  obtain ⟨R, hR⟩ : ∃ R, ∀ x, R < ‖x‖ → f x = 0 := by
    obtain ⟨R, hR⟩ := f.2.2.isBounded.subset_closedBall 0
    refine ⟨R, fun x hx => by_contra fun q => ?_⟩
    have := hR (subset_tsupport _ q)
    rw [mem_closedBall, dist_zero_right] at this; linarith
  refine Tracks.path (μ := (volume : Measure (I → ℝ))) (F := fun s x => f (x + s • dir i)) (F' := fun s x => slope i f (x + s • dir i)) (a := -1) (R := R + ‖dir i‖) (r := 1) (by norm_num) (fun _ _ _ => rfl) (fun x => by show slope i f x = slope i f (x + (0 : ℝ) • dir i); rw [zero_smul, add_zero]) (fun t _ x => ?_)
    ((((slope_smooth (m := 0) h i).continuous).comp (by fun_prop : Continuous fun q : ℝ × (I → ℝ) => q.2 + q.1 • dir i)).continuousOn) one_pos fun t ht x hx => hR _ ?_
  · have a := (dh (x + t • dir i)).hasFDerivAt.comp_hasDerivAt t (((hasDerivAt_id t).smul_const (dir i)).const_add x)
    rw [one_smul, ← slope_at dh] at a; exact a
  · rw [sub_zero] at ht
    have := norm_sub_norm_le x (-(t • dir i))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs] at this
    nlinarith [norm_nonneg (dir i)]

/-- Moving a slope from one state to the other changes the sign. -/
theorem slope_swap (i : I) (f g : State (volume : Measure (I → ℝ))) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : ⟪sl i f hf, g⟫_ℂ = -⟪f, sl i g hg⟫_ℂ := by
  have a : HasDerivAt (fun s => ⟪shift i s f, g⟫_ℂ) ⟪sl i f hf, g⟫_ℂ 0 := by
    simpa using (shift_path i f hf).inner ℂ (hasDerivAt_const (0 : ℝ) g)
  have b : HasDerivAt (fun s => ⟪f, shift i (-s) g⟫_ℂ) (-⟪f, sl i g hg⟫_ℂ) 0 := by
    have p : HasDerivAt (fun s => shift i (-s) g) (-sl i g hg) 0 := by
      have q := (show HasDerivAt (fun s => shift i s g) (sl i g hg) (-0) by rw [neg_zero]; exact shift_path i g hg).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa using q
    simpa using (hasDerivAt_const (0 : ℝ) f).inner ℂ p
  exact a.unique (b.congr_of_eventuallyEq (Eventually.of_forall fun s => shift_swap i s f g))

/-- **The squares of the momenta are symmetric.** -/
theorem kin_swap (c : I → ℝ) (f g : State (volume : Measure (I → ℝ))) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) : ⟪moved c f hf, g⟫_ℂ = ⟪f, moved c g hg⟫_ℂ := by
  have h1 : ∀ {f : State (volume : Measure (I → ℝ))}, ContDiff ℝ 2 f → ContDiff ℝ 1 f := fun h => h.of_le one_le_two
  have s : ∀ (f : State (volume : Measure (I → ℝ))) (hf : ContDiff ℝ 2 f), moved c f hf = -∑ i, (c i : ℂ) • sl i (sl i f (h1 hf)) (slope_smooth (m := 1) hf i) := fun f hf => ext fun x => by
    have e : ∀ (F : Finset I) (G : I → State (volume : Measure (I → ℝ))), (∑ i ∈ F, G i) x = ∑ i ∈ F, G i x := fun F G => by
      induction F using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; rfl
      | insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_at, ih]
    show kin c f x = -((∑ i, (c i : ℂ) • sl i (sl i f (h1 hf)) (slope_smooth (m := 1) hf i)) x)
    rw [e]; rfl
  rw [s f hf, s g hg, inner_neg_left, inner_neg_right, sum_inner, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, slope_swap i (sl i f _) g _ (h1 hg), slope_swap i f (sl i g _) (h1 hf) (slope_smooth (m := 1) hg i), neg_neg]

/-- The mirror image of a state. -/
def mirror (f : State (volume : Measure (I → ℝ))) : State (volume : Measure (I → ℝ)) := ⟨fun x => conj (f x), Complex.continuous_conj.comp f.2.1, f.2.2.comp_left (g := conj) (map_zero _)⟩

omit [DecidableEq I] in
theorem mirror_smooth {f : State (volume : Measure (I → ℝ))} (h : ContDiff ℝ 2 f) : ContDiff ℝ 2 (mirror f) := Complex.conjCLE.contDiff.comp h

omit [Fintype I] in
theorem slope_mirror {f : (I → ℝ) → ℂ} (i : I) (x : I → ℝ) : slope i (fun x => conj (f x)) x = conj (slope i f x) := by
  unfold Flight.slope
  by_cases d : DifferentiableAt ℝ (fun s : ℝ => f (x + s • dir i)) 0
  · exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) d.hasDerivAt).deriv
  · have d' : ¬DifferentiableAt ℝ (fun s : ℝ => conj (f (x + s • dir i))) 0 := fun h => d (by
      have := Complex.conjCLE.differentiableAt.comp (0 : ℝ) h
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      show f _ = conj (conj (f _)); rw [Complex.conj_conj])
    rw [deriv_zero_of_not_differentiableAt d, deriv_zero_of_not_differentiableAt d', map_zero]

/-- The squares of the momenta are real. -/
theorem kin_mirror (c : I → ℝ) (f : (I → ℝ) → ℂ) (x : I → ℝ) : kin c (fun x => conj (f x)) x = conj (kin c f x) := by
  unfold kin
  rw [map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show slope i (fun x => conj (f x)) = fun x => conj (slope i f x) from funext (slope_mirror i), slope_mirror, map_mul, Complex.conj_ofReal]

/-- A smooth step from one down to zero. -/
noncomputable def step (t : ℝ) : ℝ := 1 - Origin.cube (1 - Origin.cube (1 - t))

theorem step_smooth : ContDiff ℝ 2 step := contDiff_const.sub (Origin.cube_smooth.comp (contDiff_const.sub (Origin.cube_smooth.comp (contDiff_const.sub contDiff_id))))

theorem cube_mem {t : ℝ} (h : t ≤ 1) : 0 ≤ Origin.cube t ∧ Origin.cube t ≤ 1 := by
  unfold Origin.cube
  exact ⟨by positivity, pow_le_one₀ (le_max_left _ _) (max_le zero_le_one h)⟩

theorem step_one {t : ℝ} (h : t ≤ 0) : step t = 1 := by
  have : 1 ≤ Origin.cube (1 - t) := by unfold Origin.cube; exact one_le_pow₀ (le_max_of_le_right (by linarith))
  unfold step
  rw [show Origin.cube (1 - Origin.cube (1 - t)) = 0 by unfold Origin.cube at *; rw [max_eq_left (by linarith), zero_pow (by norm_num)], sub_zero]

theorem step_zero {t : ℝ} (h : 1 ≤ t) : step t = 0 := by
  unfold step Origin.cube
  rw [max_eq_left (by linarith : 1 - t ≤ 0)]; norm_num

theorem step_mem (t : ℝ) : 0 ≤ step t ∧ step t ≤ 1 := by
  have a : 0 ≤ Origin.cube (1 - t) := by unfold Origin.cube; positivity
  have := cube_mem (t := 1 - Origin.cube (1 - t)) (by linarith)
  unfold step; constructor <;> linarith

/-- The functions on a ball that come from smooth functions. -/
def tame (R : ℝ) : Subalgebra ℝ C(closedBall (0 : I → ℝ) R, ℝ) where
  carrier := {g | ∃ G : (I → ℝ) → ℝ, ContDiff ℝ 2 G ∧ ∀ x, g x = G x}
  mul_mem' := by rintro a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩; exact ⟨fun x => A x * B x, hA.mul hB, fun x => by rw [ContinuousMap.mul_apply, ha, hb]⟩
  add_mem' := by rintro a b ⟨A, hA, ha⟩ ⟨B, hB, hb⟩; exact ⟨fun x => A x + B x, hA.add hB, fun x => by rw [ContinuousMap.add_apply, ha, hb]⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiff_const, fun _ => rfl⟩

omit [DecidableEq I] in
theorem near {f : (I → ℝ) → ℝ} (c : Continuous f) (R : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ G : (I → ℝ) → ℝ, ContDiff ℝ 2 G ∧ ∀ x, ‖x‖ ≤ R → |f x - G x| ≤ ε := by
  haveI : CompactSpace (closedBall (0 : I → ℝ) R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have sep : (tame (I := I) R).SeparatesPoints := fun x y ne => by
    obtain ⟨i, hi⟩ : ∃ i, (x : I → ℝ) i ≠ (y : I → ℝ) i := by by_contra h; push_neg at h; exact ne (Subtype.ext (funext h))
    exact ⟨_, ⟨⟨fun x : closedBall (0 : I → ℝ) R => (x : I → ℝ) i, (continuous_apply i).comp continuous_subtype_val⟩, ⟨fun x => x i, contDiff_apply ℝ ℝ i, fun _ => rfl⟩, rfl⟩, hi⟩
  obtain ⟨⟨g, G, hG, hg⟩, h⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints (tame (I := I) R) sep (fun x => f x) (by fun_prop) ε e
  refine ⟨G, hG, fun x hx => ?_⟩
  have := h ⟨x, by rwa [mem_closedBall, dist_zero_right]⟩
  rw [Real.norm_eq_abs, abs_sub_comm] at this
  rw [← hg ⟨x, by rwa [mem_closedBall, dist_zero_right]⟩]; exact this.le

omit [DecidableEq I] in
/-- **Smooth states come close to every state.** -/
theorem close (f : State (volume : Measure (I → ℝ))) {ε : ℝ} (e : 0 < ε) : ∃ g : State (volume : Measure (I → ℝ)), ContDiff ℝ 2 g ∧ ‖f - g‖ ≤ ε := by
  obtain ⟨R, R0, hR⟩ : ∃ R, 0 ≤ R ∧ ∀ x, R < ‖x‖ → f x = 0 := by
    obtain ⟨R, hR⟩ := f.2.2.isBounded.subset_closedBall 0
    refine ⟨max R 0, le_max_right _ _, fun x hx => by_contra fun q => ?_⟩
    have := hR (subset_tsupport _ q)
    rw [mem_closedBall, dist_zero_right] at this; linarith [le_max_left R 0]
  let χ : (I → ℝ) → ℝ := fun x => ∏ i, step (x i ^ 2 - R ^ 2)
  have cχ : ContDiff ℝ 2 χ := contDiff_prod fun i _ => step_smooth.comp (((contDiff_apply ℝ ℝ i).pow 2).sub contDiff_const)
  have χ1 : ∀ x, ‖x‖ ≤ R → χ x = 1 := fun x hx => Finset.prod_eq_one fun i _ => step_one (by
    have := (norm_le_pi_norm x i).trans hx
    rw [Real.norm_eq_abs] at this
    nlinarith [sq_abs (x i), abs_nonneg (x i)])
  have χ0 : ∀ x, R + 1 < ‖x‖ → χ x = 0 := fun x hx => by
    obtain ⟨i, hi⟩ : ∃ i, R + 1 < ‖x i‖ := by
      by_contra h; push_neg at h
      exact absurd ((pi_norm_le_iff_of_nonneg (by linarith)).mpr h) (not_le.mpr hx)
    refine Finset.prod_eq_zero (Finset.mem_univ i) (step_zero ?_)
    rw [Real.norm_eq_abs] at hi
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  have χm : ∀ x, |χ x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => (step_mem _).1)]
    exact Finset.prod_le_one (fun i _ => (step_mem _).1) fun i _ => (step_mem _).2
  let N := ‖Tracks.flat (volume : Measure (I → ℝ)) (R + 1)‖
  have N0 : 0 ≤ N := norm_nonneg _
  let η := ε / (2 * (N + 1))
  have η0 : 0 < η := by positivity
  obtain ⟨A, hA, a⟩ := near (Complex.continuous_re.comp f.2.1) (R + 1) η0
  obtain ⟨B, hB, b⟩ := near (Complex.continuous_im.comp f.2.1) (R + 1) η0
  let G : (I → ℝ) → ℂ := fun x => (χ x : ℂ) * ((A x : ℂ) + (B x : ℂ) * Complex.I)
  have hG : ContDiff ℝ 2 G := (Complex.ofRealCLM.contDiff.comp cχ).mul ((Complex.ofRealCLM.contDiff.comp hA).add ((Complex.ofRealCLM.contDiff.comp hB).mul contDiff_const))
  have G0 : ∀ x, R + 1 < ‖x‖ → G x = 0 := fun x hx => by show (χ x : ℂ) * _ = 0; rw [χ0 x hx, Complex.ofReal_zero, zero_mul]
  let g : State (volume : Measure (I → ℝ)) := ⟨G, hG.continuous, HasCompactSupport.intro (isCompact_closedBall 0 (R + 1)) fun x hx => G0 x (by rwa [mem_closedBall, dist_zero_right, not_le] at hx)⟩
  refine ⟨g, hG, (Tracks.small (c := 2 * η) (R := R + 1) (by positivity) (fun x => ?_) fun x hx => ?_).trans ?_⟩
  · show ‖f x - G x‖ ≤ 2 * η
    rcases le_or_gt ‖x‖ (R + 1) with h | h
    · have e : f x - G x = (χ x : ℂ) * (((f x).re - A x : ℝ) + ((f x).im - B x : ℝ) * Complex.I) := by
        have q : f x = (χ x : ℂ) * f x := by
          rcases le_or_gt ‖x‖ R with h | h
          · rw [χ1 x h, Complex.ofReal_one, one_mul]
          · rw [hR x h, mul_zero]
        conv_lhs => rw [q]
        show (χ x : ℂ) * f x - (χ x : ℂ) * _ = _
        rw [← mul_sub]; congr 1
        conv_lhs => rw [← Complex.re_add_im (f x)]
        push_cast; ring
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have t := norm_add_le (((f x).re - A x : ℝ) : ℂ) (((f x).im - B x : ℝ) * Complex.I)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at t
      have a := a x h
      have b := b x h
      calc _ ≤ 1 * (η + η) := mul_le_mul (χm x) (t.trans (add_le_add a b)) (norm_nonneg _) zero_le_one
        _ = 2 * η := by ring
    · rw [hR x (by linarith), G0 x h, sub_zero, norm_zero]; positivity
  · show f x - G x = 0
    rw [hR x (by linarith), G0 x hx, sub_zero]
  · show 2 * (ε / (2 * (N + 1))) * N ≤ ε
    rw [show 2 * (ε / (2 * (N + 1))) * N = ε * (N / (N + 1)) by field_simp]
    exact mul_le_of_le_one_right e.le ((div_le_one (by positivity)).mpr (by linarith))

#print axioms close
#print axioms slope_swap
#print axioms kin_swap
#print axioms kin_mirror
end Byparts
