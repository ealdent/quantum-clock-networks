import Typical
import Pace
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.InnerProductSpace.PiL2

/- Was the time put in by hand, with the numbers `t` of the questions? Take the numbers away. What is left is a set of questions and how much any two of them differ. If the universe never comes back close to an earlier
   state, this is enough to find the time. -/
namespace Untold
open Typical Filter
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k : ℕ}

/-- The operator that takes the part along `u` and gives back `v` instead. -/
noncomputable def swap (u v : J) : J →L[ℂ] J := (innerSL ℂ u).smulRight v

theorem swap_apply (u v x : J) : swap u v x = ⟪u, x⟫_ℂ • v := rfl

theorem bilinear : IsBoundedBilinearMap ℝ fun p : J × J => swap p.1 p.2 where
  add_left u u' v := by ext x; simp only [ContinuousLinearMap.add_apply, swap_apply, inner_add_left, add_smul]
  smul_left r u v := by
    ext x
    show ⟪(r : ℂ) • u, x⟫_ℂ • v = (r : ℂ) • ⟪u, x⟫_ℂ • v
    rw [inner_smul_left, Complex.conj_ofReal, smul_smul]
  add_right u v v' := by ext x; simp only [ContinuousLinearMap.add_apply, swap_apply, smul_add]
  smul_right r u v := by
    ext x
    show ⟪u, x⟫_ℂ • (r : ℂ) • v = (r : ℂ) • ⟪u, x⟫_ℂ • v
    rw [smul_comm]
  bound := ⟨1, one_pos, fun x y => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => by
    rw [swap_apply, norm_smul, one_mul]
    calc _ ≤ ‖x‖ * ‖z‖ * ‖y‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = _ := by ring⟩

/-- The questions as bounded operators. -/
noncomputable def asked (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (c : Fin k → D) (t : ℝ) : J →L[ℂ] J :=
  (V t).toContinuousLinearMap ∘L (LinearMap.range (put ι c).toLinearMap).starProjection ∘L (V (-t)).toContinuousLinearMap

theorem asked_apply (c : Fin k → D) (t : ℝ) (x : J) : asked V ι c t x = ask V ι c t x := rfl

/-- The universe never comes back: every state becomes, in the long run, as different as possible from every given state. -/
def Leaves (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) : Prop := ∀ x y : D, Tendsto (fun t => ⟪ι x, V t (ι y)⟫_ℂ) (comap (fun t : ℝ => |t|) atTop) (𝓝 0)

/-- If a family that is moved along evenly does not change at one place, it never changes. -/
theorem still {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {E : ℝ → A} (moved : ∀ x y, ‖E x - E y‖ = ‖E (x - y) - E 0‖) (d : HasDerivAt E 0 0) (t : ℝ) : E t = E 0 := by
  have all : ∀ x, HasDerivAt E 0 x := fun x => by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at d ⊢
    intro ε e
    obtain ⟨δ, δ0, f⟩ := Metric.eventually_nhds_iff.mp (d e)
    filter_upwards [Metric.ball_mem_nhds x δ0] with y hy
    have := f (y := y - x) (by rwa [Real.dist_eq, sub_zero, ← Real.dist_eq])
    rw [smul_zero, sub_zero, sub_zero] at this
    rwa [smul_zero, sub_zero, moved]
  exact is_const_of_deriv_eq_zero (fun x => (all x).differentiableAt) (fun x => (all x).deriv) t 0

theorem swapped {x : ℝ → J} {x' : J} (d : HasDerivAt x x' 0) : HasDerivAt (fun t => swap (x t) (x t)) (swap (x 0) x' + swap x' (x 0)) 0 :=
by
  have h : HasDerivAt (fun t => (x t, x t)) (x', x') 0 := d.prodMk d
  have g : HasFDerivAt (fun p : J × J => swap p.1 p.2) (bilinear.deriv (x 0, x 0)) ((fun t => (x t, x t)) 0) := bilinear.hasFDerivAt (x 0, x 0)
  have := g.comp_hasDerivAt (0 : ℝ) h
  exact this

variable (w : World V ι U H ψ)
include w

theorem adj (t : ℝ) (x y : J) : ⟪V t x, y⟫_ℂ = ⟪x, V (-t) y⟫_ℂ := by rw [← (V t).inner_map_map x, ← w.add, add_neg_cancel, w.none]

/-- The questions written with states at right angles to each other. -/
theorem parts (c : Fin k → D) : ∃ (m : ℕ) (b : Fin m → D), (∀ i, ‖b i‖ = 1) ∧ ((∃ i, c i ≠ 0) → 0 < m) ∧ (∀ i x, asked V ι c 0 (ι (b i)) = ι (b i) ∧ (x ∈ Yes c → asked V ι c 0 (ι x) = ι x)) ∧ ∀ t, asked V ι c t = ∑ i, swap (V t (ι (b i))) (V t (ι (b i))) := by
  let K := LinearMap.range (put ι c).toLinearMap
  let β := stdOrthonormalBasis ℂ (Yes c)
  let e : Yes c ≃ₗᵢ[ℂ] K := (put ι c).equivRange
  let γ := β.map e
  have hγ : ∀ i, ((γ i : K) : J) = ι (β i) := fun i => by simp only [γ, OrthonormalBasis.map_apply]; rfl
  have E0 : ∀ x, asked V ι c 0 x = K.starProjection x := fun x => by
    show V 0 (K.starProjection (V (-0) x)) = _
    rw [neg_zero, w.none, w.none]
  have sy : ∀ x y, ⟪K.starProjection x, y⟫_ℂ = ⟪x, K.starProjection y⟫_ℂ := fun x y => K.starProjection_isSymmetric x y
  have fix : ∀ x ∈ Yes c, asked V ι c 0 (ι x) = ι x := fun x hx => by rw [E0]; exact Submodule.starProjection_eq_self_iff.mpr ⟨⟨x, hx⟩, rfl⟩
  refine ⟨_, fun i => (β i : D), fun i => β.orthonormal.1 i, fun ⟨i, hi⟩ => ?_, fun i x => ⟨fix _ (β i).2, fix x⟩, fun t => ?_⟩
  · have : Nontrivial (Yes c) := ⟨⟨⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩, 0, fun h => hi (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  · ext x
    show V t (K.starProjection (V (-t) x)) = _
    have : K.starProjection (V (-t) x) = ∑ i, ⟪ι (β i), V (-t) x⟫_ℂ • ι (β i) := by
      rw [Submodule.starProjection_apply, ← γ.sum_repr (K.orthogonalProjection (V (-t) x))]
      rw [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, hγ, γ.repr_apply_apply, ← hγ, Submodule.coe_inner, ← Submodule.starProjection_apply, ← sy, Submodule.starProjection_eq_self_iff.mpr (γ i).2]
    rw [this, map_sum, ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, swap_apply, adj w]

/-- The questions change smoothly. -/
theorem smooth (c : Fin k → D) : ∃ E' : J →L[ℂ] J, HasDerivAt (asked V ι c) E' 0 := by
  obtain ⟨m, b, -, -, -, h⟩ := parts w c
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => swapped (w.energy (b i))
  exact ⟨_, this.congr_of_eventuallyEq (Eventually.of_forall h)⟩

theorem split (c : Fin k → D) (s t : ℝ) (x : J) : asked V ι c (s + t) x = V s (asked V ι c t (V (-s) x)) := by
  show V (s + t) ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-(s + t)) x)) = V s (V t ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-t) (V (-s) x))))
  rw [neg_add_rev, w.add (-t) (-s) x, w.add s t]

/-- How much two questions differ depends on the time between them only. -/
theorem moved (c : Fin k → D) (x y : ℝ) : ‖asked V ι c x - asked V ι c y‖ = ‖asked V ι c (x - y) - asked V ι c 0‖ := by
  have e : ∀ z, (asked V ι c x - asked V ι c y) z = V y ((asked V ι c (x - y) - asked V ι c 0) (V (-y) z)) := fun z => by
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, map_sub, ← split w, ← split w, add_sub_cancel, add_zero]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    rw [e, (V y).norm_map, ← (V (-y)).norm_map z]
    exact ContinuousLinearMap.le_opNorm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    have := e (V y z)
    rw [← w.add, neg_add_cancel, w.none] at this
    rw [← (V y).norm_map, ← this, ← (V y).norm_map z]
    exact ContinuousLinearMap.le_opNorm _ _

/-- The question does not come back: in the long run the questions differ from the first one by at least a fixed amount. -/
def Far (V : ℝ → J →ₗᵢ[ℂ] J) (ι : D →ₗᵢ[ℂ] J) (c : Fin k → D) : Prop := ∃ η > 0, ∃ T, ∀ t, T < |t| → η < ‖asked V ι c t - asked V ι c 0‖

/-- If the universe never comes back, no question does. The amount is one half. -/
theorem far (l : Leaves V ι) {c : Fin k → D} (c0 : ∃ i, c i ≠ 0) : Far V ι c := by
  obtain ⟨m, b, n, pos, fix, h⟩ := parts w c
  let i₀ : Fin m := ⟨0, pos c0⟩
  let e := ι (b i₀)
  have e1 : ‖e‖ = 1 := by rw [ι.norm_map, n]
  have lim : Tendsto (fun t => ⟪e, asked V ι c t e⟫_ℂ) (comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
    have : ∀ t, ⟪e, asked V ι c t e⟫_ℂ = ∑ i, starRingEnd ℂ ⟪e, V t (ι (b i))⟫_ℂ * ⟪e, V t (ι (b i))⟫_ℂ := fun t => by
      rw [h, ContinuousLinearMap.sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [swap_apply, inner_smul_right, inner_conj_symm]
    simp only [this]
    rw [show (0 : ℂ) = ∑ i : Fin m, starRingEnd ℂ 0 * 0 by simp]
    exact tendsto_finset_sum _ fun i _ => ((Complex.continuous_conj.tendsto 0).comp (l _ _)).mul (l _ _)
  have ev : ∀ᶠ t in comap (fun t : ℝ => |t|) atTop, ‖⟪e, asked V ι c t e⟫_ℂ‖ < 1 / 2 := by
    have := lim.norm
    rw [norm_zero] at this
    exact this.eventually_lt_const (by norm_num)
  rw [eventually_comap, eventually_atTop] at ev
  obtain ⟨T, hT⟩ := ev
  refine ⟨1 / 2, by norm_num, T, fun t ht => ?_⟩
  have s : ‖⟪e, asked V ι c t e⟫_ℂ‖ < 1 / 2 := hT _ ht.le t rfl
  have one : ⟪e, asked V ι c 0 e⟫_ℂ = 1 := by rw [(fix i₀ 0).1, inner_self_eq_norm_sq_to_K, e1]; simp
  have up : ‖⟪e, (asked V ι c t - asked V ι c 0) e⟫_ℂ‖ ≤ ‖asked V ι c t - asked V ι c 0‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    have := (asked V ι c t - asked V ι c 0).le_opNorm e
    rwa [e1, mul_one, ← one_mul ‖(asked V ι c t - asked V ι c 0) e‖, ← e1] at this
  rw [ContinuousLinearMap.sub_apply, inner_sub_right, one, norm_sub_rev] at up
  have := norm_sub_norm_le (1 : ℂ) ⟪e, asked V ι c t e⟫_ℂ
  rw [norm_one] at this
  linarith

/-- No question comes back. -/
theorem once {c : Fin k → D} (f : Far V ι c) {a : ℝ} (h : asked V ι c a = asked V ι c 0) : a = 0 := by
  by_contra a0
  obtain ⟨η, η0, T, hT⟩ := f
  have all : ∀ n : ℕ, asked V ι c (n * a) = asked V ι c 0 := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul]
    | succ n i =>
      have := moved w c ((n + 1 : ℕ) * a) (n * a)
      rw [show ((n + 1 : ℕ) : ℝ) * a - n * a = a by push_cast; ring, h, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at this
      rw [this, i]
  obtain ⟨n, hn⟩ := exists_nat_gt (T / |a|)
  rw [div_lt_iff₀ (abs_pos.mpr a0)] at hn
  have := hT (n * a) (by rwa [abs_mul, Nat.abs_cast])
  rw [all, sub_self, norm_zero] at this
  exact lt_asymm this η0

theorem even (c : Fin k → D) : Continuous (asked V ι c) := by
  obtain ⟨E', d⟩ := smooth w c
  refine continuous_iff_continuousAt.mpr fun x => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have a := tendsto_iff_norm_sub_tendsto_zero.mp d.continuousAt.tendsto
  have b : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by simpa using ((continuous_id (X := ℝ)).sub (continuous_const (y := x))).tendsto x
  exact (a.comp b).congr fun y => (moved w c y x).symm

theorem away {c : Fin k → D} (f : Far V ι c) : ∀ ε > 0, ∃ δ > 0, ∀ x, ‖asked V ι c x - asked V ι c 0‖ < δ → |x| < ε := by
  intro ε e
  obtain ⟨η, η0, T, hT⟩ := id f
  -- Between `ε` and `T` the difference has a smallest value, and this is not zero.
  let A : Set ℝ := {x | ε ≤ |x|} ∩ Metric.closedBall 0 T
  have cA : IsCompact A := (isCompact_closedBall 0 T).inter_left (isClosed_le continuous_const continuous_abs)
  have cf : Continuous fun x => ‖asked V ι c x - asked V ι c 0‖ := ((even w c).sub continuous_const).norm
  have out : ∀ x, ε ≤ |x| → x ∉ A → η < ‖asked V ι c x - asked V ι c 0‖ := fun x h n => hT x (by
    by_contra q; push_neg at q
    exact n ⟨h, by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]⟩)
  by_cases ne : A.Nonempty
  · obtain ⟨x₀, h₀, mn⟩ := cA.exists_isMinOn ne cf.continuousOn
    have p : 0 < ‖asked V ι c x₀ - asked V ι c 0‖ := norm_pos_iff.mpr fun z => by
      have := once w f (sub_eq_zero.mp z)
      have h := h₀.1
      rw [this] at h
      simp only [Set.mem_setOf_eq, abs_zero] at h
      linarith
    refine ⟨min η ‖asked V ι c x₀ - asked V ι c 0‖, lt_min η0 p, fun x hx => ?_⟩
    by_contra q; push_neg at q
    by_cases i : x ∈ A
    · exact absurd (hx.trans_le (min_le_right _ _)) (not_lt.mpr (mn i))
    · exact absurd (hx.trans_le (min_le_left _ _)) (not_lt.mpr (out x q i).le)
  · refine ⟨η, η0, fun x hx => ?_⟩
    by_contra q; push_neg at q
    exact absurd hx (not_lt.mpr (out x q fun i => ne ⟨x, i⟩).le)

/-- **The time is in the questions, not in their numbers.** Take any question with finitely many "yes" states that does not come back, and let `Q r` be the questions that the symmetry makes of it, in any
    order and with any names `r`. Somebody who only knows how much each two of them differ can find the time: any two times that fit the differences are the same, up to the zero point, the unit and the direction. And the
    time `t` of the symmetry is one that fits. -/
theorem untold {c : Fin k → D} (f : Far V ι c) {R : Type*} {t : R → ℝ} (bij : Function.Bijective t) {Q : R → J →L[ℂ] J} (hQ : ∀ r, Q r = asked V ι c (t r)) :
    (∃ κ, Pace.Fits (fun a b => ‖Q a - Q b‖) κ t) ∧ ∀ (κ : ℝ) (t' : R → ℝ), Pace.Fits (fun a b => ‖Q a - Q b‖) κ t' → ∃ a s : ℝ, s ≠ 0 ∧ ∀ r, t' r = a + s * t r := by
  obtain ⟨E', d⟩ := smooth w c
  have ne : E' ≠ 0 := by
    rintro rfl
    exact one_ne_zero (once w f (still (moved w c) d 1))
  have fits : Pace.Fits (fun a b => ‖Q a - Q b‖) ‖E'‖ t := by
    simp only [hQ]
    exact Pace.clocks d ne (moved w c) (away w f) bij
  refine ⟨⟨_, fits⟩, fun κ t' g => ?_⟩
  obtain ⟨a, s, hs, e⟩ := Pace.one_time fits g
  have p : 0 < ‖E'‖ / κ := div_pos fits.pos g.pos
  exact ⟨a, s, by rcases hs with h | h <;> rw [h] <;> [exact p.ne'; exact (neg_lt_zero.mpr p).ne], e⟩

#print axioms parts
#print axioms smooth
#print axioms moved
#print axioms far
#print axioms away
#print axioms untold
end Untold
