import Stays

/- The bound on errors, when the constraint gets a new term at some sizes. -/
namespace Joint
open Filter Topology Complex Stays

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The bound on errors between two sizes at which something new enters. The
    states need a rate only strictly between them. -/
theorem stays_open {x y z r : ℝ → F} {N ω ε₁ ε₂ ℓ L R : ℝ → ℝ} {N' : ℝ → ℝ} {a t : ℝ} (at' : a ≤ t)
    (cx : ContinuousOn x (Set.Icc a t)) (cy : ContinuousOn y (Set.Icc a t)) (cN : ContinuousOn N (Set.Icc a t)) (cL : ContinuousOn L (Set.Icc a t)) (cR : ContinuousOn R (Set.Icc a t))
    (ω0 : ∀ s ∈ Set.Ioo a t, 0 ≤ ω s) (hx : ∀ s ∈ Set.Ioo a t, HasDerivAt x ((ω s : ℂ) • y s) s)
    (hy : ∀ s ∈ Set.Ioo a t, HasDerivAt y (-((ω s : ℂ) • (x s + z s + r s))) s)
    (hN : ∀ s ∈ Set.Ioo a t, HasDerivAt N (N' s) s) (fall : ∀ s ∈ Set.Ioo a t, N' s ≤ 2 * ω s * (inner ℂ (y s) (z s)).re + ℓ s * ‖x s‖ ^ 2)
    (low : ∀ s ∈ Set.Ioo a t, -(1 / 2) * ‖x s‖ ^ 2 ≤ N s) (hr : ∀ s ∈ Set.Ioo a t, ‖r s‖ ≤ ε₁ s * ‖x s‖ + ε₂ s)
    (e1 : ∀ s ∈ Set.Ioo a t, 0 ≤ ε₁ s) (e2 : ∀ s ∈ Set.Ioo a t, 0 ≤ ε₂ s) (l0 : ∀ s ∈ Set.Ioo a t, 0 ≤ ℓ s)
    (hL : ∀ s ∈ Set.Ioo a t, HasDerivAt L (2 * ω s * ε₁ s + ℓ s) s) (hR : ∀ s ∈ Set.Ioo a t, HasDerivAt R (ω s * ε₂ s) s) :
    Real.sqrt (total x y N t) ≤ Real.exp (L t - L a) * (Real.sqrt (total x y N a) + (R t - R a)) := by
  rcases at'.eq_or_lt with e | lt
  · subst e; simp
  have cT : ContinuousOn (total x y N) (Set.Icc a t) := ((cy.norm.pow 2).add (cx.norm.pow 2)).add cN
  have inner' : ∀ u ∈ Set.Ioo a t, ∀ v ∈ Set.Ioo a t, u ≤ v → Real.sqrt (total x y N v) ≤ Real.exp (L v - L u) * (Real.sqrt (total x y N u) + (R v - R u)) := fun u hu v hv uv => by
    have i : ∀ {s}, s ∈ Set.Icc u v → s ∈ Set.Ioo a t := fun {s} h => ⟨hu.1.trans_le h.1, h.2.trans_lt hv.2⟩
    exact stays uv (fun s h => ω0 s (i h)) (fun s h => hx s (i h)) (fun s h => hy s (i h)) (fun s h => hN s (i h)) (fun s h => fall s (i h)) (fun s h => low s (i h))
      (fun s h => hr s (i h)) (fun s h => e1 s (i h)) (fun s h => e2 s (i h)) (fun s h => l0 s (i h)) (fun s h => hL s (i h)) (fun s h => hR s (i h))
  -- first the lower end, then the upper end
  have ta : 𝓝[>] a ≤ 𝓝[Set.Icc a t] a := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT lt]; exact nhdsWithin_mono a Set.Ioo_subset_Icc_self
  have tt : 𝓝[<] t ≤ 𝓝[Set.Icc a t] t := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT lt]; exact nhdsWithin_mono t Set.Ioo_subset_Icc_self
  have ha : a ∈ Set.Icc a t := ⟨le_rfl, lt.le⟩
  have ht : t ∈ Set.Icc a t := ⟨lt.le, le_rfl⟩
  have step : ∀ v ∈ Set.Ioo a t, Real.sqrt (total x y N v) ≤ Real.exp (L v - L a) * (Real.sqrt (total x y N a) + (R v - R a)) := fun v hv => by
    have l : Tendsto (fun u => Real.exp (L v - L u) * (Real.sqrt (total x y N u) + (R v - R u))) (𝓝[>] a) (𝓝 (Real.exp (L v - L a) * (Real.sqrt (total x y N a) + (R v - R a)))) := by
      have t1 := (cL a ha).mono_left ta
      have t2 := (cT a ha).mono_left ta
      have t3 := (cR a ha).mono_left ta
      exact ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub t1)).mul (((Real.continuous_sqrt.tendsto _).comp t2).add (tendsto_const_nhds.sub t3))
    refine ge_of_tendsto l ?_
    filter_upwards [Ioo_mem_nhdsGT hv.1] with u hu
    exact inner' u ⟨hu.1, hu.2.trans hv.2⟩ v hv hu.2.le
  have l1 : Tendsto (fun v => Real.sqrt (total x y N v)) (𝓝[<] t) (𝓝 (Real.sqrt (total x y N t))) := (Real.continuous_sqrt.tendsto _).comp ((cT t ht).mono_left tt)
  have l2 : Tendsto (fun v => Real.exp (L v - L a) * (Real.sqrt (total x y N a) + (R v - R a))) (𝓝[<] t) (𝓝 (Real.exp (L t - L a) * (Real.sqrt (total x y N a) + (R t - R a)))) := by
    have t1 := (cL t ht).mono_left tt
    have t3 := (cR t ht).mono_left tt
    exact ((Real.continuous_exp.tendsto _).comp (t1.sub tendsto_const_nhds)).mul (tendsto_const_nhds.add (t3.sub tendsto_const_nhds))
  refine le_of_tendsto_of_tendsto l1 l2 ?_
  filter_upwards [Ioo_mem_nhdsLT lt] with v hv
  exact step v hv

omit [InnerProductSpace ℂ F] in
/-- If the rate jumps by d, the root of the total grows by at most ‖d‖. -/
theorem jump {x y d : F} {N : ℝ} (low : -(1 / 2) * ‖x‖ ^ 2 ≤ N) :
    Real.sqrt (‖y + d‖ ^ 2 + ‖x‖ ^ 2 + N) ≤ Real.sqrt (‖y‖ ^ 2 + ‖x‖ ^ 2 + N) + ‖d‖ := by
  set c := ‖x‖ ^ 2 + N with hc
  have c0 : 0 ≤ c := by nlinarith [sq_nonneg ‖x‖]
  rw [add_assoc, add_assoc, ← hc]
  have r0 : 0 ≤ ‖y‖ ^ 2 + c := by positivity
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have q := Real.sq_sqrt r0
  have ge : ‖y‖ ≤ Real.sqrt (‖y‖ ^ 2 + c) := Real.le_sqrt_of_sq_le (by linarith)
  have tri : ‖y + d‖ ^ 2 ≤ (‖y‖ + ‖d‖) ^ 2 := by gcongr; exact norm_add_le _ _
  have := mul_le_mul_of_nonneg_right ge (norm_nonneg d)
  nlinarith

#print axioms stays_open
#print axioms jump
end Joint
