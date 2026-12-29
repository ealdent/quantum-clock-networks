import Untold

/- Two questions, each with its own set of readings. Each set fixes its own time. Is it the same time? -/
namespace Common
open Typical Untold Filter
open scoped InnerProductSpace Topology

variable {D J : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [NormedAddCommGroup J] [InnerProductSpace ℂ J]
variable {V : ℝ → J →ₗᵢ[ℂ] J} {ι : D →ₗᵢ[ℂ] J} {U : ℝ → D → D} {H : D →ₗ[ℂ] J} {ψ : D →ₗ[ℂ] ℂ} {k m : ℕ}

/-- How likely it is at most that the one question answers "yes" after the other has: the size of the product. It depends on the time between the two readings only. -/
theorem mixed (w : World V ι U H ψ) (c : Fin k → D) (c' : Fin m → D) (x y : ℝ) : ‖asked V ι c x ∘L asked V ι c' y‖ = ‖asked V ι c (x - y) ∘L asked V ι c' 0‖ := by
  have e : ∀ z, (asked V ι c x ∘L asked V ι c' y) z = V y ((asked V ι c (x - y) ∘L asked V ι c' 0) (V (-y) z)) := fun z => by
    have a := split w c y (x - y) (asked V ι c' y z)
    have b := split w c' y 0 z
    rw [add_sub_cancel] at a
    rw [add_zero] at b
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, a, b, ← w.add, neg_add_cancel, w.none]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    rw [e, (V y).norm_map, ← (V (-y)).norm_map z]
    exact ContinuousLinearMap.le_opNorm _ _
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    have := e (V y z)
    rw [← w.add, neg_add_cancel, w.none] at this
    rw [← (V y).norm_map, ← this, ← (V y).norm_map z]
    exact ContinuousLinearMap.le_opNorm _ _

/-- In the long run the two questions exclude each other. -/
theorem apart (w : World V ι U H ψ) (l : Leaves V ι) (c : Fin k → D) (c' : Fin m → D) : Tendsto (fun t => ‖asked V ι c t ∘L asked V ι c' 0‖) (comap (fun t : ℝ => |t|) atTop) (𝓝 0) := by
  obtain ⟨p, b, n, -, -, h⟩ := parts w c
  obtain ⟨q, b', n', -, -, h'⟩ := parts w c'
  have le : ∀ t, ‖asked V ι c t ∘L asked V ι c' 0‖ ≤ ∑ j, ∑ i, ‖⟪ι (b' j), V t (ι (b i))⟫_ℂ‖ := fun t => by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) fun z => ?_
    rw [ContinuousLinearMap.comp_apply, h' 0, ContinuousLinearMap.sum_apply, map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have one : ‖asked V ι c t (ι (b' j))‖ ≤ ∑ i, ‖⟪ι (b' j), V t (ι (b i))⟫_ℂ‖ := by
      rw [h, ContinuousLinearMap.sum_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [swap_apply, norm_smul, (V t).norm_map, ι.norm_map, n, mul_one, norm_inner_symm]
    rw [swap_apply, w.none, map_smul, norm_smul, mul_comm]
    refine mul_le_mul one ?_ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [ι.norm_map, n', one_mul]
  refine squeeze_zero (fun _ => norm_nonneg _) le ?_
  rw [show (0 : ℝ) = ∑ j : Fin q, ∑ i : Fin p, ‖(0 : ℂ)‖ by simp]
  exact tendsto_finset_sum _ fun j _ => tendsto_finset_sum _ fun i _ => (l _ _).norm

/-- **All questions share one time.** Let `Q r` be the readings of one question and `Q' r'` those of another, both without numbers. Somebody finds a time `t'` for the first and a time `s'` for the second, each up to its own zero point,
    unit and direction. They only ask that the size of the product of a reading of the one and a reading of the other depends on the time between them. If the two questions do not exclude each other for ever, then the two
    times run at the same rate and in the same direction. -/
theorem common (w : World V ι U H ψ) (l : Leaves V ι) {c : Fin k → D} {c' : Fin m → D} (c0 : ∃ i, c i ≠ 0) (c0' : ∃ i, c' i ≠ 0) {R R' : Type*} {t : R → ℝ} {s : R' → ℝ} (bt : Function.Bijective t) (bs : Function.Bijective s)
    {Q : R → J →L[ℂ] J} {Q' : R' → J →L[ℂ] J} (hQ : ∀ r, Q r = asked V ι c (t r)) (hQ' : ∀ r, Q' r = asked V ι c' (s r)) (related : ∃ r r', Q r ∘L Q' r' ≠ 0)
    {κ κ' : ℝ} {t' : R → ℝ} {s' : R' → ℝ} (ft : Pace.Fits (fun a b => ‖Q a - Q b‖) κ t') (fs : Pace.Fits (fun a b => ‖Q' a - Q' b‖) κ' s') {g : ℝ → ℝ} (hg : ∀ r r', ‖Q r ∘L Q' r'‖ = g (t' r - s' r')) :
    ∃ a a' u : ℝ, u ≠ 0 ∧ (∀ r, t' r = a + u * t r) ∧ ∀ r, s' r = a' + u * s r := by
  obtain ⟨a, u, u0, e⟩ := (untold w (far w l c0) bt hQ).2 κ t' ft
  obtain ⟨a', u', u0', e'⟩ := (untold w (far w l c0') bs hQ').2 κ' s' fs
  suffices u = u' by subst this; exact ⟨a, a', u, u0, e, e'⟩
  by_contra ne
  obtain ⟨r, r', h⟩ := related
  -- With different rates one can go to any time between the two readings and still have the same time between them for `t'` and `s'`.
  have all : ∀ x : ℝ, ‖asked V ι c x ∘L asked V ι c' 0‖ = ‖Q r ∘L Q' r'‖ := fun x => by
    have d : u' - u ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
    let y := (x - (t r - s r')) / (u' - u)
    obtain ⟨r₁, h₁⟩ := bt.2 (t r + u' * y)
    obtain ⟨r₂, h₂⟩ := bs.2 (s r' + u * y)
    have same : t' r₁ - s' r₂ = t' r - s' r' := by rw [e, e, e', e', h₁, h₂]; ring
    have := (hg r₁ r₂).trans ((congrArg g same).trans (hg r r').symm)
    rw [hQ r₁, hQ' r₂, mixed w, h₁, h₂] at this
    rw [← this]
    congr 3
    have : (u' - u) * y = x - (t r - s r') := mul_div_cancel₀ _ d
    linear_combination -this
  have ne : (comap (fun t : ℝ => |t|) atTop).NeBot := comap_neBot fun s hs => by
    obtain ⟨T, hT⟩ := mem_atTop_sets.mp hs
    exact ⟨max T 0, by rw [abs_of_nonneg (le_max_right _ _)]; exact hT _ (le_max_left _ _)⟩
  have := tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (all x).symm) (apart w l c c')
  exact h (norm_eq_zero.mp this)

#print axioms mixed
#print axioms apart
#print axioms common
end Common
