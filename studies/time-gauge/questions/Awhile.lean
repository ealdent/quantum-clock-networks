import Untold
import Mathlib.Topology.Order.IntermediateValue

/- A question may come back. How much of time is left then? As long as it has not come back, its readings fix the time, in every universe. -/
namespace Awhile
open Typical Untold Pace Filter
open scoped InnerProductSpace Topology

/-- The lemma `straight` for an interval. -/
theorem straight {φ : ℝ → ℝ} {a b k k' : ℝ} (ab : a ≤ b) (inj : Set.InjOn φ (Set.Icc a b)) (k0 : 0 < k) (k0' : 0 < k')
    (st : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| < δ → |k' * (|φ x - φ y|) - k * (|x - y|)| ≤ ε * |x - y|) :
    ∃ s : ℝ, (s = k / k' ∨ s = -(k / k')) ∧ ∀ x ∈ Set.Icc a b, φ x = φ a + s * (x - a) := by
  have cont : ContinuousOn φ (Set.Icc a b) := fun x hx => by
    rw [Metric.continuousWithinAt_iff]
    intro ε e
    obtain ⟨δ, d, f⟩ := st k k0
    refine ⟨min δ (ε * k' / (2 * k)), lt_min d (by positivity), fun {y} hy l => ?_⟩
    rw [Real.dist_eq] at l ⊢
    have g := (abs_le.mp (f y hy x hx (l.trans_le (min_le_left _ _)))).2
    have h := l.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h
    have : k' * |φ y - φ x| < k' * ε := by linarith
    exact lt_of_mul_lt_mul_left this k0'.le
  have up : ∀ {φ : ℝ → ℝ}, StrictMonoOn φ (Set.Icc a b) → (∀ ε > 0, ∃ δ > 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| < δ → |k' * (|φ x - φ y|) - k * (|x - y|)| ≤ ε * |x - y|) →
      ∀ x ∈ Set.Icc a b, φ x = φ a + k / k' * (x - a) := fun {φ} mono st x hx => by
    have d : ∀ x ∈ Set.Icc a b, HasDerivWithinAt (fun x => φ x - k / k' * x) 0 (Set.Icc a b) x := fun x hx => by
      rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε e
      obtain ⟨δ, d, f⟩ := st (ε * k') (by positivity)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x d), self_mem_nhdsWithin] with y hy hyI
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have g := f y hyI x hx hy
      -- Both steps go the same way.
      have e₁ : |k' * (|φ y - φ x|) - k * (|y - x|)| = |k' * (φ y - φ x) - k * (y - x)| := by
        rcases le_total x y with l | l
        · rw [abs_of_nonneg (sub_nonneg.mpr l), abs_of_nonneg (sub_nonneg.mpr (mono.monotoneOn hx hyI l))]
        · rw [abs_of_nonpos (sub_nonpos.mpr l), abs_of_nonpos (sub_nonpos.mpr (mono.monotoneOn hyI hx l)), ← abs_neg]; congr 1; ring
      rw [e₁, show k' * (φ y - φ x) - k * (y - x) = k' * (φ y - k / k' * y - (φ x - k / k' * x)) by field_simp; ring, abs_mul, abs_of_pos k0'] at g
      rw [smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      exact le_of_mul_le_mul_left (by linarith) k0'
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := 0) d (fun _ _ => by rw [norm_zero]) (convex_Icc a b) (Set.left_mem_Icc.mpr ab) hx
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    linarith
  rcases cont.strictMonoOn_of_injOn_Icc' ab inj with mono | anti
  · exact ⟨_, Or.inl rfl, up mono st⟩
  · refine ⟨_, Or.inr rfl, fun x hx => ?_⟩
    have := up (φ := fun x => -φ x) (fun _ hx _ hy l => neg_lt_neg (anti hx hy l)) (fun ε e => by
      obtain ⟨δ, d, f⟩ := st ε e
      refine ⟨δ, d, fun x hx y hy l => ?_⟩
      rw [show -φ x - -φ y = -(φ x - φ y) by ring, abs_neg]
      exact f x hx y hy l) x hx
    linarith

/-- **Times on an interval.** Let the times `t` fill an interval, and let `t'` be any other times that fit the same differences. They differ by the choice of the zero point, the unit and the direction, and by nothing else. -/
theorem one_time {R : Type*} {p : R → R → ℝ} {k k' : ℝ} {t t' : R → ℝ} {a b : ℝ} (ab : a ≤ b) (fill : Set.range t = Set.Icc a b) (h : Part p k t) (h' : Part p k' t') : ∃ z s : ℝ, (s = k / k' ∨ s = -(k / k')) ∧ ∀ r, t' r = z + s * t r := by
  have : Nonempty R := by
    obtain ⟨r, -⟩ : a ∈ Set.range t := by rw [fill]; exact Set.left_mem_Icc.mpr ab
    exact ⟨r⟩
  let g := Function.invFun t
  have gt : ∀ r, g (t r) = r := Function.leftInverse_invFun h.inj
  have tg : ∀ x ∈ Set.Icc a b, t (g x) = x := fun x hx => by
    rw [← fill] at hx
    exact Function.invFun_eq hx
  obtain ⟨s, hs, f⟩ := straight (φ := fun x => t' (g x)) ab (fun x hx y hy e => by rw [← tg x hx, ← tg y hy, h'.inj e]) h.pos h'.pos fun ε e0 => by
    obtain ⟨δ, d, f⟩ := steps h h' e0
    refine ⟨δ, d, fun x hx y hy l => ?_⟩
    have := f (g x) (g y) (by rwa [tg x hx, tg y hy])
    rwa [tg x hx, tg y hy] at this
  refine ⟨t' (g a) - s * a, s, hs, fun r => ?_⟩
  have := f (t r) (by rw [← fill]; exact ⟨r, rfl⟩)
  simp only [gt] at this
  rw [this]; ring

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k : ℕ}

/-- **As long as a question has not come back, its readings fix the time.** Let the question not come back within the time `T`. Take its readings in an interval that is not longer than `T`, without order and without numbers. The time `t` fits the
    differences between them, and every other time that fits them is the same up to the zero point, the unit and the direction. -/
theorem awhile (w : World V ι U H ψ) {c : Fin k → D} {T : ℝ} (T0 : 0 < T) (not : ∀ x, |x| ≤ T → asked V ι c x = asked V ι c 0 → x = 0) {R : Type*} {t : R → ℝ} (it : Function.Injective t) {a b : ℝ} (ab : a ≤ b) (short : b - a ≤ T)
    (fill : Set.range t = Set.Icc a b) :
    (∃ κ, Part (fun x y => ‖asked V ι c (t x) - asked V ι c (t y)‖) κ t) ∧ ∀ (κ : ℝ) (t' : R → ℝ), Part (fun x y => ‖asked V ι c (t x) - asked V ι c (t y)‖) κ t' → ∃ z s : ℝ, s ≠ 0 ∧ ∀ r, t' r = z + s * t r := by
  obtain ⟨E', d⟩ := smooth w c
  have ne : E' ≠ 0 := by
    rintro rfl
    exact T0.ne' (not T (abs_of_pos T0).le (still (moved w c) d T))
  have near : ∀ x y, |t x - t y| ≤ T := fun x y => by
    have hx : t x ∈ Set.Icc a b := by rw [← fill]; exact ⟨x, rfl⟩
    have hy : t y ∈ Set.Icc a b := by rw [← fill]; exact ⟨y, rfl⟩
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have part : Part (fun x y => ‖asked V ι c (t x) - asked V ι c (t y)‖) ‖E'‖ t :=
    { inj := it
      pos := norm_pos_iff.mpr ne
      first := fun ε e => by
        have d := d
        rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at d
        obtain ⟨δ, d0, f⟩ := Metric.eventually_nhds_iff.mp (d e)
        refine ⟨δ, d0, fun x y l => ?_⟩
        have := f (y := t x - t y) (by rwa [Real.dist_eq, sub_zero])
        rw [sub_zero, Real.norm_eq_abs] at this
        have n : ‖E'‖ * |t x - t y| = ‖(t x - t y) • E'‖ := by
          have := norm_smul ((t x - t y : ℝ) : ℂ) E'
          rw [Complex.norm_real, Real.norm_eq_abs, mul_comm] at this
          rw [← this]; rfl
        rw [moved w, n]
        exact (abs_norm_sub_norm_le _ _).trans this
      small := fun ε e => by
        -- Between `ε` and `T` the difference has a smallest value, and this is not zero.
        let A : Set ℝ := {x | ε ≤ |x|} ∩ Metric.closedBall 0 T
        have cA : IsCompact A := (isCompact_closedBall 0 T).inter_left (isClosed_le continuous_const continuous_abs)
        have cf : Continuous fun x => ‖asked V ι c x - asked V ι c 0‖ := ((even w c).sub continuous_const).norm
        by_cases ne : A.Nonempty
        · obtain ⟨x₀, h₀, mn⟩ := cA.exists_isMinOn ne cf.continuousOn
          have p : 0 < ‖asked V ι c x₀ - asked V ι c 0‖ := norm_pos_iff.mpr fun z => by
            have := not x₀ (by have := h₀.2; rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this) (sub_eq_zero.mp z)
            have h := h₀.1
            rw [this] at h
            simp only [Set.mem_setOf_eq, abs_zero] at h
            linarith
          refine ⟨_, p, fun x y l => ?_⟩
          by_contra q; push_neg at q
          rw [moved w] at l
          exact absurd l (not_lt.mpr (mn ⟨q, by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact near x y⟩))
        · refine ⟨1, one_pos, fun x y _ => ?_⟩
          by_contra q; push_neg at q
          exact ne ⟨t x - t y, q, by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact near x y⟩ }
  refine ⟨⟨_, part⟩, fun κ t' g => ?_⟩
  obtain ⟨z, s, hs, e⟩ := one_time ab fill part g
  have p : 0 < ‖E'‖ / κ := div_pos part.pos g.pos
  exact ⟨z, s, by rcases hs with h | h <;> rw [h] <;> [exact p.ne'; exact (neg_lt_zero.mpr p).ne], e⟩

/-- **Every question that changes has such a time `T`.** So in every universe, also in a finite one, every question that is not the same for ever tells the time for a while. -/
theorem always (w : World V ι U H ψ) (c : Fin k → D) : (∀ x, asked V ι c x = asked V ι c 0) ∨ ∃ T > 0, ∀ x, |x| ≤ T → asked V ι c x = asked V ι c 0 → x = 0 := by
  obtain ⟨E', d⟩ := smooth w c
  by_cases ne : E' = 0
  · subst ne
    exact Or.inl (still (moved w c) d)
  · right
    have := d.eventually_ne (c := asked V ι c 0) ne
    obtain ⟨δ, d0, f⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp this)
    refine ⟨δ / 2, half_pos d0, fun x hx e => ?_⟩
    by_contra x0
    exact f (by rw [Real.dist_eq, sub_zero]; linarith) x0 e

#print axioms straight
#print axioms one_time
#print axioms awhile
#print axioms always
end Awhile
