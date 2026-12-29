import Criterion
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Real.Cardinality

/- One question comes back, another does not. How are the two kinds spread in one universe? -/
namespace AllOrNone
open Typical Untold Filter
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k : ℕ}

/-- The states that come back along the times `s`. -/
def Along (V : ℝ → J →ₗᵢ[ℂ] J) (s : ℕ → ℝ) : Submodule ℂ J where
  carrier := {x | Tendsto (fun n => V (s n) x) atTop (𝓝 x)}
  add_mem' := fun {x y} hx hy => by
    have := Tendsto.add hx hy
    exact this.congr fun n => (map_add _ _ _).symm
  zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact tendsto_const_nhds
  smul_mem' := fun z x hx => by
    have := Tendsto.const_smul hx z
    exact this.congr fun n => (map_smul _ _ _).symm

theorem mem {s : ℕ → ℝ} {x : J} : x ∈ Along V s ↔ Tendsto (fun n => V (s n) x) atTop (𝓝 x) := Iff.rfl

theorem closed (s : ℕ → ℝ) : IsClosed (Along V s : Set J) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  refine Metric.tendsto_atTop.mpr fun ε ε0 => ?_
  obtain ⟨y, hy, d⟩ := Metric.mem_closure_iff.mp hx (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (mem.mp hy) (ε / 3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have a := hN n hn
  have b := dist_triangle4 (V (s n) x) (V (s n) y) y x
  rw [(V (s n)).dist_map, dist_comm y x] at b
  linarith

/-- What keeps a space of states, together with its adjoint, commutes with the projection to it. -/
theorem commute (M : Submodule ℂ J) [M.HasOrthogonalProjection] {T T' : J → J} (sub : ∀ x y, T (x - y) = T x - T y) (ad : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T' y⟫_ℂ) (h : ∀ m ∈ M, T m ∈ M) (h' : ∀ m ∈ M, T' m ∈ M) (x : J) :
    M.starProjection (T x) = T (M.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (h _ (Submodule.starProjection_apply_mem _ _)) fun m hm => ?_
  rw [← sub, ad]
  exact Submodule.starProjection_inner_eq_zero _ _ (h' m hm)

variable [CompleteSpace J]

instance (s : ℕ → ℝ) : (Along V s).HasOrthogonalProjection :=
  haveI : CompleteSpace (Along V s) := (closed s).completeSpace_coe
  inferInstance

variable (w : World V ι U H ψ)
include w

omit [CompleteSpace J] in
theorem swapT (a b : ℝ) (x : J) : V a (V b x) = V b (V a x) := by rw [← w.add, ← w.add, add_comm]

omit [CompleteSpace J] in
theorem moves (s : ℕ → ℝ) (t : ℝ) : ∀ m ∈ Along V s, V t m ∈ Along V s := fun m hm => by
  have := ((V t).continuous.tendsto m).comp (mem.mp hm)
  exact this.congr fun n => swapT w t (s n) m

theorem keeps (r s : ℕ → ℝ) : ∀ m ∈ Along V s, (Along V r).starProjection m ∈ Along V s := fun m hm => by
  have := ((Along V r).starProjection.continuous.tendsto m).comp (mem.mp hm)
  exact this.congr fun n => commute (Along V r) (T := V (s n)) (T' := V (-s n)) (map_sub _) (adj w (s n)) (moves w r _) (moves w r _) m

/-- **Two states and their sums.** If `y + ε x` comes back along some times and `x` does not, then `ε` is one of countably many numbers. -/
theorem few (x y : J) : {ε : ℝ | ∃ s, y + (ε : ℂ) • x ∈ Along V s ∧ x ∉ Along V s}.Countable := by
  let B := {ε : ℝ | ∃ s, y + (ε : ℂ) • x ∈ Along V s ∧ x ∉ Along V s}
  choose s hs using fun ε : B => ε.2
  let P : B → J →L[ℂ] J := fun ε => (Along V (s ε)).starProjection
  let a : B → J := fun ε => x - P ε x
  have sy : ∀ ε u v, ⟪P ε u, v⟫_ℂ = ⟪u, P ε v⟫_ℂ := fun ε u v => (Along V (s ε)).starProjection_isSymmetric u v
  have co : ∀ ε δ u, P ε (P δ u) = P δ (P ε u) := fun ε δ u => commute (Along V (s ε)) (map_sub _) (sy δ) (keeps w _ _) (keeps w _ _) u
  have a0 : ∀ ε, a ε ≠ 0 := fun ε h => (hs ε).2 (by
    have : x = P ε x := sub_eq_zero.mp h
    rw [this]; exact Submodule.starProjection_apply_mem _ _)
  have ya : ∀ ε, y - P ε y = -((ε : ℝ) : ℂ) • a ε := fun ε => by
    have : P ε (y + ((ε : ℝ) : ℂ) • x) = y + ((ε : ℝ) : ℂ) • x := Submodule.starProjection_eq_self_iff.mpr (hs ε).1
    rw [map_add, map_smul] at this
    have e : y = P ε y + ((ε : ℝ) : ℂ) • P ε x - ((ε : ℝ) : ℂ) • x := eq_sub_of_add_eq this.symm
    show y - P ε y = -((ε : ℝ) : ℂ) • (x - P ε x)
    nth_rw 1 [e]
    rw [neg_smul, smul_sub]
    abel
  -- The parts of `x` that do not come back are at right angles to each other.
  have ex : ∀ ε δ u v, ⟪u - P ε u, v - P δ v⟫_ℂ = ⟪u - P δ u, v - P ε v⟫_ℂ := fun ε δ u v => by
    simp only [inner_sub_left, inner_sub_right, sy, co ε δ]
    ring
  have or : ∀ ε δ, ε ≠ δ → ⟪a ε, a δ⟫_ℂ = 0 := fun ε δ n => by
    have h₁ := ex ε δ y x
    rw [ya, ya, inner_smul_left, inner_smul_left] at h₁
    have h₂ : ⟪a ε, a δ⟫_ℂ = ⟪a δ, a ε⟫_ℂ := ex ε δ x x
    change _ * ⟪a ε, a δ⟫_ℂ = _ * ⟪a δ, a ε⟫_ℂ at h₁
    rw [← h₂, ← sub_eq_zero, ← sub_mul] at h₁
    refine (mul_eq_zero.mp h₁).resolve_left fun h => n (Subtype.ext ?_)
    simp only [map_neg, Complex.conj_ofReal] at h
    have : ((ε : ℝ) : ℂ) = ((δ : ℝ) : ℂ) := by linear_combination -h
    exact_mod_cast this
  let e : B → J := fun ε => ((‖a ε‖⁻¹ : ℝ) : ℂ) • a ε
  have on : Orthonormal ℂ e := ⟨fun ε => by simp only [e]; rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (a0 ε))],
    fun ε δ n => by simp only [e]; rw [inner_smul_left, inner_smul_right, or ε δ n, mul_zero, mul_zero]⟩
  have c := (on.inner_products_summable x).countable_support
  have all : Function.support (fun ε => ‖⟪e ε, x⟫_ℂ‖ ^ 2) = Set.univ := Set.eq_univ_of_forall fun ε => by
    have h : ⟪a ε, x⟫_ℂ = ⟪a ε, a ε⟫_ℂ := by
      have := Submodule.starProjection_inner_eq_zero (K := Along V (s ε)) x _ (Submodule.starProjection_apply_mem _ x)
      show _ = ⟪a ε, x - P ε x⟫_ℂ
      rw [inner_sub_right, show ⟪a ε, P ε x⟫_ℂ = 0 from this, sub_zero]
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)
    simp only [e]
    rw [inner_smul_left, h]
    exact mul_ne_zero (by rw [Complex.conj_ofReal]; exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr (a0 ε))) (inner_self_ne_zero.mpr (a0 ε))
  rw [all] at c
  exact Set.countable_coe_iff.mp (Set.countable_univ_iff.mp c)

/-- Among the sums of finitely many states there is one that comes back only when all of them do. -/
theorem one (F : Finset J) : ∃ u ∈ Submodule.span ℂ (F : Set J), ∀ s, u ∈ Along V s → ∀ x ∈ F, x ∈ Along V s := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, Submodule.zero_mem _, fun s _ x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert x F _ ih =>
    obtain ⟨u, hu, h⟩ := ih
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε ∉ {ε : ℝ | ∃ s, u + (ε : ℂ) • x ∈ Along V s ∧ x ∉ Along V s} := by
      by_contra n
      push_neg at n
      exact Cardinal.not_countable_real ((few w x u).mono fun ε _ => n ε)
    rw [Finset.coe_insert]
    refine ⟨u + (ε : ℂ) • x, Submodule.add_mem _ (Submodule.span_mono (Set.subset_insert _ _) hu) (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))), fun s hs => ?_⟩
    have hx : x ∈ Along V s := by by_contra q; exact hε ⟨s, hs, q⟩
    have := Submodule.sub_mem _ hs (Submodule.smul_mem _ (ε : ℂ) hx)
    rw [add_sub_cancel_right] at this
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hx
    · exact h s this y hy

omit [CompleteSpace J] w in
theorem inside {c : Fin k → D} {s : ℕ → ℝ} (h : ∀ i, ι (c i) ∈ Along V s) {x : D} (hx : x ∈ Yes c) : ι x ∈ Along V s := by
  refine Submodule.span_induction (p := fun x _ => ι x ∈ Along V s) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩; exact h j
  · show ι 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ a b; show ι (x + y) ∈ _; rw [map_add]; exact Submodule.add_mem _ a b
  · intro z x _ a; show ι (z • x) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ _ a

omit [CompleteSpace J] in
theorem yes {c : Fin k → D} {x : D} (h : asked V ι c 0 (ι x) = ι x) : x ∈ Yes c := by
  have e : (LinearMap.range (put ι c).toLinearMap).starProjection (ι x) = ι x := by
    rw [← h]
    show _ = V 0 ((LinearMap.range (put ι c).toLinearMap).starProjection (V (-0) (ι x)))
    rw [neg_zero, w.none, w.none, h]
  obtain ⟨v, hv⟩ := Submodule.starProjection_eq_self_iff.mp e
  have hv' : ι (v : D) = ι x := hv
  rw [← ι.injective hv']
  exact v.2

omit [CompleteSpace J] w in
theorem size (u v : J) : ‖swap u u - swap v v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have e : (swap u u - swap v v) z = ⟪u, z⟫_ℂ • (u - v) + ⟪u - v, z⟫_ℂ • v := by
    rw [ContinuousLinearMap.sub_apply, swap_apply, swap_apply, inner_sub_left, sub_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have a := mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) u z) (norm_nonneg (u - v))
  have b := mul_le_mul_of_nonneg_right (norm_inner_le_norm (𝕜 := ℂ) (u - v) z) (norm_nonneg v)
  linarith

omit [CompleteSpace J] w in
theorem follow {m : ℕ} {f : ℕ → Fin m → J} {v : Fin m → J} (l : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (v i))) : Tendsto (fun n => ∑ i, swap (f n i) (f n i)) atTop (𝓝 (∑ i, swap (v i) (v i))) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (g := fun n => ∑ i, (‖f n i‖ + ‖v i‖) * ‖f n i - v i‖) (fun _ => norm_nonneg _) (fun n => ?_) ?_)
  · rw [← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => size _ _)
  · have := tendsto_finset_sum Finset.univ fun i _ => ((l i).norm.add_const ‖v i‖).mul (tendsto_iff_norm_sub_tendsto_zero.mp (l i))
    simpa using this

omit [CompleteSpace J] in
/-- If all "yes" states come back along some times, the question comes back. -/
theorem back {c : Fin k → D} {s : ℕ → ℝ} (h : ∀ i, ι (c i) ∈ Along V s) : Tendsto (fun n => asked V ι c (s n)) atTop (𝓝 (asked V ι c 0)) := by
  obtain ⟨m, b, -, -, fix, p⟩ := parts w c
  have hb : ∀ i, Tendsto (fun n => V (s n) (ι (b i))) atTop (𝓝 (V 0 (ι (b i)))) := fun i => by
    rw [w.none]; exact mem.mp (inside h (yes w (fix i 0).1))
  have e : (fun n => asked V ι c (s n)) = fun n => ∑ i, swap (V (s n) (ι (b i))) (V (s n) (ι (b i))) := funext fun n => p (s n)
  rw [e, p 0]
  exact follow (f := fun n i => V (s n) (ι (b i))) (v := fun i => V 0 (ι (b i))) hb

omit [CompleteSpace J] in
/-- If a question comes back, then all its "yes" states come back together. -/
theorem returns {c : Fin k → D} (nf : ¬Far V ι c) : ∃ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop ∧ ∀ i, ι (c i) ∈ Along V s := by
  unfold Far at nf
  push_neg at nf
  choose t ht ht' using fun n : ℕ => nf (1 / ((n : ℝ) + 1)) (by positivity) n
  let K := LinearMap.range (put ι c).toLinearMap
  haveI : FiniteDimensional ℂ K := LinearMap.finiteDimensional_range _
  haveI : ProperSpace K := FiniteDimensional.proper ℂ K
  -- What the first question makes of the "yes" states of the others stays bounded, so a part of it settles.
  let q : ℕ → Fin k → K := fun n i => K.orthogonalProjection (V (t n) (ι (c i)))
  have bd : ∀ n, q n ∈ Metric.closedBall (0 : Fin k → K) (∑ i, ‖c i‖) := fun n => by
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i => ?_
    refine (K.norm_orthogonalProjection_apply_le _).trans ?_
    rw [(V (t n)).norm_map, ι.norm_map]
    exact Finset.single_le_sum (f := fun i => ‖c i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  obtain ⟨a, -, φ, mono, lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bd
  have E0 : ∀ x, asked V ι c 0 x = K.starProjection x := fun x => by
    show V 0 (K.starProjection (V (-0) x)) = _
    rw [neg_zero, w.none, w.none]
  have near : ∀ n i, ‖V (t n) (ι (c i)) - q n i‖ ≤ 1 / ((n : ℝ) + 1) * ‖c i‖ := fun n i => by
    have yes : asked V ι c (t n) (V (t n) (ι (c i))) = V (t n) (ι (c i)) := by
      show V (t n) (K.starProjection (V (-t n) (V (t n) (ι (c i))))) = _
      have own : ι (c i) ∈ K := ⟨⟨c i, Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
      rw [← w.add, neg_add_cancel, w.none, Submodule.starProjection_eq_self_iff.mpr own]
    have e : V (t n) (ι (c i)) - q n i = (asked V ι c (t n) - asked V ι c 0) (V (t n) (ι (c i))) := by
      rw [ContinuousLinearMap.sub_apply, yes, E0]; rfl
    rw [e]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [(V (t n)).norm_map, ι.norm_map]
    exact mul_le_mul_of_nonneg_right (ht' n) (norm_nonneg _)
  have settle : ∀ i, Tendsto (fun n => V (t (φ n)) (ι (c i))) atTop (𝓝 (a i : J)) := fun i => by
    have l₁ : Tendsto (fun n => ((q (φ n) i : K) : J)) atTop (𝓝 (a i : J)) := (continuous_subtype_val.tendsto _).comp ((tendsto_pi_nhds.mp lim) i)
    have l₂ : Tendsto (fun n => V (t (φ n)) (ι (c i)) - q (φ n) i) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => near (φ n) i) ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).mul_const ‖c i‖
      rw [zero_mul] at this
      exact this.comp mono.tendsto_atTop
    have := l₂.add l₁
    rw [zero_add] at this
    exact this.congr fun n => sub_add_cancel _ _
  -- Two late times of this part differ by a time along which all "yes" states nearly come back.
  have pick : ∀ N : ℕ, ∃ x : ℝ, (N : ℝ) ≤ |x| ∧ ∀ i, ‖V x (ι (c i)) - ι (c i)‖ ≤ 1 / ((N : ℝ) + 1) := fun N => by
    have ev : ∀ᶠ n in atTop, ∀ i, ‖V (t (φ n)) (ι (c i)) - a i‖ < 1 / ((N : ℝ) + 1) / 2 := by
      rw [eventually_all]
      intro i
      have := tendsto_iff_norm_sub_tendsto_zero.mp (settle i)
      exact this.eventually_lt_const (by positivity)
    obtain ⟨M, hM⟩ := eventually_atTop.mp ev
    obtain ⟨L, hL⟩ := exists_nat_ge ((N : ℝ) + |t (φ M)|)
    let n := max M L
    have big : (L : ℝ) ≤ |t (φ n)| := by
      have h₁ : (L : ℝ) ≤ (φ n : ℕ) := by exact_mod_cast (le_max_right M L).trans mono.le_apply
      exact h₁.trans (ht (φ n)).le
    refine ⟨t (φ n) - t (φ M), ?_, fun i => ?_⟩
    · have := abs_sub_abs_le_abs_sub (t (φ n)) (t (φ M))
      linarith
    · have e : ‖V (t (φ n) - t (φ M)) (ι (c i)) - ι (c i)‖ = ‖V (t (φ n)) (ι (c i)) - V (t (φ M)) (ι (c i))‖ := by
        rw [← (V (t (φ M))).norm_map, map_sub, ← w.add, add_sub_cancel]
      rw [e]
      have h₁ := hM n (le_max_left _ _) i
      have h₂ := hM M le_rfl i
      have := norm_sub_le_norm_sub_add_norm_sub (V (t (φ n)) (ι (c i))) (a i : J) (V (t (φ M)) (ι (c i)))
      rw [norm_sub_rev (a i : J)] at this
      linarith
  choose s hs hs' using pick
  refine ⟨s, tendsto_atTop_mono hs tendsto_natCast_atTop_atTop, fun i => ?_⟩
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun N => hs' N i) tendsto_one_div_add_atTop_nhds_zero_nat)

omit [CompleteSpace J] in
theorem not_far {c : Fin k → D} {s : ℕ → ℝ} (inf : Tendsto (fun n => |s n|) atTop atTop) (h : ∀ i, ι (c i) ∈ Along V s) : ¬Far V ι c := fun ⟨η, η0, T, f⟩ => by
  have a := (tendsto_iff_norm_sub_tendsto_zero.mp (back w h)).eventually_lt_const η0
  obtain ⟨n, h₁, h₂⟩ := (a.and (inf.eventually_gt_atTop T)).exists
  exact lt_asymm h₁ (f _ h₂)

/-- **All or none.** Take any universe with an energy operator, and all questions with finitely many "yes" states. If one of them does not come back, then near every question there is one that does not come back. More is true: on a suitable
    straight line through any question all but countably many do not come back. -/
theorem spread {m : ℕ} {c₁ : Fin m → D} (f : Far V ι c₁) (k : ℕ) :
    Dense {c : Fin (k + 1) → D | Far V ι c} ∧ ∃ d : Fin (k + 1) → D, ∀ c : Fin (k + 1) → D, {ε : ℝ | ¬Far V ι (fun i => c i + (ε : ℂ) • d i)}.Countable := by
  classical
  -- One state that does not come back.
  obtain ⟨u, hu, h⟩ := one w (Finset.univ.image fun i => ι (c₁ i))
  obtain ⟨x, rfl⟩ : ∃ x : D, ι x = u := by
    have : Submodule.span ℂ ((Finset.univ.image fun i => ι (c₁ i) : Finset J) : Set J) ≤ LinearMap.range ι.toLinearMap := Submodule.span_le.mpr fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact ⟨c₁ i, rfl⟩
    exact this hu
  have away : ∀ s : ℕ → ℝ, Tendsto (fun n => |s n|) atTop atTop → ι x ∉ Along V s := fun s inf hs =>
    not_far w inf (fun i => h s hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) f
  let d : Fin (k + 1) → D := fun _ => x
  have cnt : ∀ c : Fin (k + 1) → D, {ε : ℝ | ¬Far V ι (fun i => c i + (ε : ℂ) • d i)}.Countable := fun c => by
    refine (few w (ι x) (ι (c 0))).mono fun ε hε => ?_
    obtain ⟨s, inf, hs⟩ := returns w hε
    exact ⟨s, by have := hs 0; simpa only [map_add, map_smul] using this, away s inf⟩
  refine ⟨fun c => ?_, d, cnt⟩
  refine mem_closure_iff_nhds.mpr fun O hO => ?_
  have t : Continuous fun ε : ℝ => fun i => c i + (ε : ℂ) • d i := by fun_prop
  have O' : (fun ε : ℝ => fun i => c i + (ε : ℂ) • d i) ⁻¹' O ∈ 𝓝 (0 : ℝ) := t.continuousAt.preimage_mem_nhds (by simpa using hO)
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.mp O'
  obtain ⟨ε, hε, g⟩ : ∃ ε ∈ Metric.ball (0 : ℝ) δ, Far V ι fun i => c i + (ε : ℂ) • d i := by
    by_contra n
    push_neg at n
    have co : (Metric.ball (0 : ℝ) δ).Countable := (cnt c).mono fun ε hε => n ε hε
    rw [Real.ball_eq_Ioo] at co
    have := Cardinal.mk_Ioo_real (show 0 - δ < 0 + δ by linarith)
    have l := Cardinal.le_aleph0_iff_set_countable.mpr co
    rw [this] at l
    exact absurd l (not_le.mpr Cardinal.aleph0_lt_continuum)
  exact ⟨_, hδ hε, g⟩

/-- **Time for ever: from almost every question, or from none.** Take any universe with an energy operator. The readings of a question come without order and without numbers, and only the differences between them are known. There are two cases.
    Either no time at all fits the readings of any question with finitely many "yes" states. Or near every such question there is one whose readings fit one time, and every other time that fits them is the same up to the zero point, the
    unit and the direction. -/
theorem all_or_none :
    (∀ (m : ℕ) (c : Fin m → D) (R : Type) (t : R → ℝ), Function.Bijective t → ¬∃ κ t', Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t') ∨
      ∀ k, Dense {c : Fin (k + 1) → D | ∀ (R : Type) (t : R → ℝ), Function.Bijective t → (∃ κ, Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t) ∧
        ∀ (κ : ℝ) (t' : R → ℝ), Pace.Fits (fun a b => ‖asked V ι c (t a) - asked V ι c (t b)‖) κ t' → ∃ a s : ℝ, s ≠ 0 ∧ ∀ r, t' r = a + s * t r} := by
  by_cases h : ∃ (m : ℕ) (c : Fin m → D), Far V ι c
  · obtain ⟨m, c₁, f⟩ := h
    exact Or.inr fun k => (spread w f k).1.mono fun c hc R t bij => untold w hc bij fun _ => rfl
  · push_neg at h
    exact Or.inl fun m c R t bij q => h m c ((Criterion.exactly w c bij).mp q)

#print axioms few
#print axioms one
#print axioms returns
#print axioms spread
#print axioms all_or_none
end AllOrNone
