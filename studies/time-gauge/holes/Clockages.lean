import Askedbody

/- **At the same sizes of space a clock has different ages in different black holes.**

Inside of a black hole the two sizes of space, `b = r - s` and `c = a ^ 2 * b`, do not say which black hole it is. For each unit `q` of length along the tube there is one known black hole that has these sizes. Its mass is `2 m = b + c / q ^ 2`.

**What is proved.** `age r q s c` is the proper time of relativity in this black hole since the sphere had its first size `r`. It is strictly larger for a larger unit `q`, that is, for a smaller mass (`ages_differ`). It is continuous in both sizes (`age_cont`). So for finitely many black holes the ages stay apart by at least some `δ > 0` over a whole range of sizes (`stay_apart`). And the story of a body in such a black hole is its own law, taken at this age (`told`).

A clock that is carried along is thus a record of which black hole it is in. `Clockapart` uses this.

What this does not show. At the first size of the sphere all ages are zero, so there the clock knows nothing. -/
namespace Clockages
open scoped InnerProductSpace
open MeasureTheory Set OneTime ContinuousLinearMap Anyinside Everyinside Timeinside Bodyinside Askedsizes Askedbody Topology

/-- **The age of a clock at the sizes `(s, c)` of space in the black hole with the unit `q`.** It is the proper time of relativity since the first size of the sphere. The same sizes belong to one black hole for each unit `q`, with the mass `2 m = r - s + c / q ^ 2`. -/
noncomputable def age (r q s c : ℝ) : ℝ := proper r (c / q ^ 2 - s) s

/-- **At the same sizes of space a clock has different ages in different black holes.** In the black hole with the larger unit, which is the one with the smaller mass, the clock is older. -/
theorem ages_differ {r q p s c : ℝ} (r0 : 0 < r) (q0 : 0 < q) (qp : q < p) (s0 : 0 < s) (c0 : 0 < c) (from_start : 0 < c / p ^ 2 - s) : age r q s c < age r p s c := by
  have pp : 0 < p := q0.trans qp
  have less : c / p ^ 2 < c / q ^ 2 := div_lt_div_of_pos_left c0 (by positivity) (pow_lt_pow_left₀ qp q0.le two_ne_zero)
  have co : ∀ n, 0 < n → ContinuousOn (fun x => √(r - x) / √(n + x)) (Icc 0 s) := fun n n0 =>
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (Real.sqrt_pos.mpr (by linarith [hx.1])).ne'
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt s0 (co _ (from_start.trans (by linarith))) (co _ from_start) (fun x hx => ?_) ⟨0, left_mem_Icc.mpr s0.le, ?_⟩
  · exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by linarith [hx.1])) (Real.sqrt_le_sqrt (by linarith))
  · exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_lt_sqrt (by linarith) (by linarith))

/-- The pace, continued to all sizes. -/
noncomputable def held (r a : ℝ) (z : ℝ × ℝ) : ℝ := √(r - z.2) / √(max (z.1 + z.2) a)

theorem held_cont (r : ℝ) {a : ℝ} (a0 : 0 < a) : Continuous (held r a) :=
  Continuous.div (by fun_prop) (by fun_prop) fun _ => (Real.sqrt_pos.mpr (lt_max_of_lt_right a0)).ne'

theorem proper_held {r a n s : ℝ} (s0 : 0 ≤ s) (n0 : a ≤ n) : proper r n s = ∫ x in (0 : ℝ)..s, held r a (n, x) := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le s0] at hx
  show √(r - x) / √(n + x) = √(r - x) / √(max (n + x) a)
  rw [max_eq_left (by linarith [hx.1])]

/-- The age, continued to all sizes. -/
noncomputable def aged_on (r q a : ℝ) (p : ℝ × ℝ) : ℝ := ∫ x in (0 : ℝ)..p.1, held r a (p.2 / q ^ 2 - p.1, x)

theorem aged_on_cont (r q : ℝ) {a : ℝ} (a0 : 0 < a) : Continuous (aged_on r q a) := by
  have m : Continuous fun z : (ℝ × ℝ) × ℝ => (z.1.2 / q ^ 2 - z.1.1, z.2) := by fun_prop
  have f : Continuous (Function.uncurry fun (p : ℝ × ℝ) (x : ℝ) => held r a (p.2 / q ^ 2 - p.1, x)) := (held_cont r a0).comp m
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous f continuous_fst

theorem age_is {r q c₀ : ℝ} (q0 : 0 < q) {p : ℝ × ℝ} (s0 : 0 ≤ p.1) (hp : c₀ ≤ p.2 - q ^ 2 * p.1) : age r q p.1 p.2 = aged_on r q (c₀ / q ^ 2) p := by
  have q2 : 0 < q ^ 2 := by positivity
  refine proper_held s0 ?_
  rw [div_le_iff₀ q2, sub_mul, div_mul_cancel₀ _ q2.ne']
  linarith

/-- The age is continuous in both sizes of space. -/
theorem age_cont {r q c₀ : ℝ} (q0 : 0 < q) (c0 : 0 < c₀) : ContinuousOn (fun p : ℝ × ℝ => age r q p.1 p.2) {p | 0 ≤ p.1 ∧ c₀ ≤ p.2 - q ^ 2 * p.1} :=
  (aged_on_cont r q (a := c₀ / q ^ 2) (by positivity)).continuousOn.congr fun _ hp => age_is q0 hp.1 hp.2

/-- **The ages in finitely many black holes stay apart.** After the first size of the sphere there are a smallest and a largest difference of the ages over a whole range of the sizes of space. -/
theorem stay_apart {ι : Type*} [Finite ι] {q : ι → ℝ} (q0 : ∀ i, 0 < q i) (diff : Function.Injective q) {r c₀ s₀ T u v : ℝ} (r0 : 0 < r) (c0 : 0 < c₀) (s0 : 0 < s₀) (far : ∀ i, c₀ + q i ^ 2 * T ≤ u) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ M ∧ ∀ i j, i ≠ j → ∀ s ∈ Icc s₀ T, ∀ c ∈ Icc u v, δ ≤ |age r (q i) s c - age r (q j) s c| ∧ |age r (q i) s c - age r (q j) s c| ≤ M := by
  have k : IsCompact (Icc s₀ T ×ˢ Icc u v) := isCompact_Icc.prod isCompact_Icc
  have inn : ∀ i, Icc s₀ T ×ˢ Icc u v ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ c₀ ≤ p.2 - q i ^ 2 * p.1} := fun i p hp => by
    have : q i ^ 2 * p.1 ≤ q i ^ 2 * T := mul_le_mul_of_nonneg_left hp.1.2 (sq_nonneg _)
    exact ⟨s0.le.trans hp.1.1, by linarith [far i, hp.2.1]⟩
  have co : ∀ i j, ContinuousOn (fun p : ℝ × ℝ => |age r (q i) p.1 p.2 - age r (q j) p.1 p.2|) (Icc s₀ T ×ˢ Icc u v) := fun i j => (((age_cont (q0 i) c0).mono (inn i)).sub ((age_cont (q0 j) c0).mono (inn j))).abs
  have start : ∀ i, ∀ p ∈ Icc s₀ T ×ˢ Icc u v, 0 < p.2 / q i ^ 2 - p.1 := fun i p hp => by
    have q2 : 0 < q i ^ 2 := pow_pos (q0 i) 2
    rw [sub_pos, lt_div_iff₀ q2]
    linarith [(inn i hp).2]
  have big : ∀ i, ∀ p ∈ Icc s₀ T ×ˢ Icc u v, 0 < p.2 := fun i p hp => by
    have : 0 ≤ q i ^ 2 * p.1 := mul_nonneg (sq_nonneg _) (inn i hp).1
    linarith [(inn i hp).2]
  have pos : ∀ i j, i ≠ j → ∀ p ∈ Icc s₀ T ×ˢ Icc u v, 0 < |age r (q i) p.1 p.2 - age r (q j) p.1 p.2| := fun i j ne p hp => by
    rcases lt_or_gt_of_ne (diff.ne ne) with h | h
    · exact abs_pos.mpr (sub_neg.mpr (ages_differ r0 (q0 i) h (s0.trans_le hp.1.1) (big i p hp) (start j p hp))).ne
    · exact abs_pos.mpr (sub_pos.mpr (ages_differ r0 (q0 j) h (s0.trans_le hp.1.1) (big i p hp) (start i p hp))).ne'
  have each : ∀ i j, ∃ δ M : ℝ, 0 < δ ∧ δ ≤ M ∧ (i ≠ j → ∀ p ∈ Icc s₀ T ×ˢ Icc u v, δ ≤ |age r (q i) p.1 p.2 - age r (q j) p.1 p.2| ∧ |age r (q i) p.1 p.2 - age r (q j) p.1 p.2| ≤ M) := fun i j => by
    by_cases ne : i ≠ j
    · rcases (Icc s₀ T ×ˢ Icc u v).eq_empty_or_nonempty with e | e
      · exact ⟨1, 1, one_pos, le_refl _, fun _ p hp => absurd (e ▸ hp) (notMem_empty _)⟩
      · obtain ⟨a, ha, la⟩ := k.exists_isMinOn e (co i j)
        obtain ⟨b, hb, lb⟩ := k.exists_isMaxOn e (co i j)
        exact ⟨_, _, pos i j ne a ha, la hb, fun _ p hp => ⟨la hp, lb hp⟩⟩
    · exact ⟨1, 1, one_pos, le_refl _, fun h => absurd h ne⟩
  choose δ M δ0 δM hδ using each
  rcases isEmpty_or_nonempty ι with e | e
  · exact ⟨1, 1, one_pos, le_refl _, fun i => e.elim i⟩
  · haveI := Fintype.ofFinite ι
    obtain ⟨a, ha⟩ := Finite.exists_min fun z : ι × ι => δ z.1 z.2
    obtain ⟨b, hb⟩ := Finite.exists_max fun z : ι × ι => M z.1 z.2
    exact ⟨δ a.1 a.2, M b.1 b.2, δ0 _ _, (ha b).trans (δM _ _), fun i j ne s hs c hc => ⟨(ha (i, j)).trans (hδ i j ne (s, c) ⟨hs, hc⟩).1, (hδ i j ne (s, c) ⟨hs, hc⟩).2.trans (hb (i, j))⟩⟩

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **The story of a body at rest in its black hole is its own law, taken at its age.** -/
theorem told {H : W →L[ℂ] W} (hH : adjoint H = H) {U : ℝ → W →L[ℂ] W} (U0 : U 0 = ContinuousLinearMap.id ℂ W) (Ut : ∀ t, HasDerivAt U (-(Complex.I • (H ∘L U t))) t) {r q c₀ : ℝ} (q0 : 0 < q) (c0 : 0 < c₀) {φ : ℝ → ℝ → W}
    (law : ∀ n s, c₀ ≤ n + q ^ 2 * s → HasDerivAt (fun s => φ s (n + q ^ 2 * s)) (-(Complex.I • q • calm r H s (n + q ^ 2 * s) (φ s (n + q ^ 2 * s)))) s) {s c : ℝ} (s0 : 0 ≤ s) (from_start : c₀ ≤ c - q ^ 2 * s) :
    φ s c = U (age r q s c) (φ 0 (c - q ^ 2 * s)) := by
  have q2 : 0 < q ^ 2 := by positivity
  obtain ⟨n, hn⟩ : ∃ n, n = c - q ^ 2 * s := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have e1 : c / q ^ 2 - s = n / q ^ 2 := by rw [hn]; field_simp
  have e2 : c = n + q ^ 2 * s := by rw [hn]; ring
  rw [age, e1, ← hn]
  rcases s0.eq_or_lt with z | sp
  · rw [← z, proper, intervalIntegral.integral_same, U0, ContinuousLinearMap.id_apply, e2, ← z, mul_zero, add_zero]
  have self : ∀ x ∈ Icc 0 s, adjoint (calm r H x (n + q ^ 2 * x)) = calm r H x (n + q ^ 2 * x) := fun x _ => by
    show adjoint (pace r x (n + q ^ 2 * x) • H) = pace r x (n + q ^ 2 * x) • H
    rw [← Complex.coe_smul, map_smulₛₗ, hH, Complex.conj_ofReal]
  have d := slow (W := W) sp (right_mem_Icc.mpr sp.le) self q (f := fun x => φ x (n + q ^ 2 * x) - U (proper r (n / q ^ 2) x) (φ 0 n)) (R := fun _ => 0) continuous_const fun x hx => by
    have lo : c₀ ≤ n + q ^ 2 * x := by
      have : 0 ≤ q ^ 2 * x := mul_nonneg q2.le hx.1
      linarith
    refine ((law n x lo).sub (own_life Ut q0 n0 hx.1 (φ 0 n))).congr_deriv ?_
    rw [add_zero, map_sub, smul_sub, smul_sub]
    show _ = -(Complex.I • q • (pace r x (n + q ^ 2 * x) • H) (φ x (n + q ^ 2 * x)) - Complex.I • q • (pace r x (n + q ^ 2 * x) • H) (U (proper r (n / q ^ 2) x) (φ 0 n)))
    rw [neg_sub, neg_sub_neg]
    rfl
  have z : U (proper r (n / q ^ 2) 0) (φ 0 n) = φ 0 n := by
    rw [proper, intervalIntegral.integral_same, U0, ContinuousLinearMap.id_apply]
  simp only [z, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, intervalIntegral.integral_zero, mul_zero, add_zero] at d
  have f : ‖φ s (n + q ^ 2 * s) - U (proper r (n / q ^ 2) s) (φ 0 n)‖ = 0 := by nlinarith [norm_nonneg (φ s (n + q ^ 2 * s) - U (proper r (n / q ^ 2) s) (φ 0 n))]
  rw [e2]
  exact sub_eq_zero.mp (norm_eq_zero.mp f)

#print axioms ages_differ
#print axioms held_cont
#print axioms proper_held
#print axioms aged_on_cont
#print axioms age_is
#print axioms age_cont
#print axioms stay_apart
#print axioms told
end Clockages
