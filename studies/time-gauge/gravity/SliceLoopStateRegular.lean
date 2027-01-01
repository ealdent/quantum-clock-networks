import SliceLoopStateNear

/-! # Vanishing first-order holonomy on a set of states -/
noncomputable section
namespace ADM.Slice.Holonomy.State
open Pair Filter Set
open ContinuousMeter (Readout SmoothFamily)
open LocalAction.Torus (EU Periodic spatial chord chord_nonneg)
open Events (component component_local)
open Reduction (Fixed Moves Response)
open ContinuousLinearMap (adjoint)
open scoped Topology ContDiff InnerProductSpace InnerProduct Real
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1800000

variable {E W Ω : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [TopologicalSpace Ω] [CompactSpace Ω]
  {F : Ω → Frame} {M : Surface → X → Readout Ω E} {T : Transport E}
  {O B : Surface} {h b k R r t c D σ : ℝ} {x y z v w : X}
  {ξ : W} {u : E} {G : ℝ → Op W} {U : Set W} {J : W →ₗᵢ[ℂ] E} {τ : X → (E →ₗᵢ[ℂ] E)}

/-- Little-o of the time spacing on S, jointly as the intermediate
surface tends to the anchor in the uniform first jet. -/
def Small (T : Transport E) (F : Ω → Frame) (r : ℝ) (S : Set E) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ B ∈ EU F spatial,
    (∀ u, ‖jet B u - jet (horizontal r) u‖ < δ) →
    ∀ t, |t-r| < δ → ∀ a ∈ S, error T r B t a ≤ ε * |t-r|

/-- Strong differentiability in time, with derivatives continuous at
the collapsed leg uniformly on S. No bounded generator is required. -/
def StrongTime (T : Transport E) (F : Ω → Frame) (r : ℝ) (S : Set E) : Prop :=
  ∃ V : E → E, ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ B ∈ EU F spatial,
    (∀ u, ‖jet B u - jet (horizontal r) u‖ < δ) →
    ∀ s, |s-r| < δ → ∀ a ∈ S,
      DifferentiableAt ℝ (fun t => forward T r B t a) s ∧
      ‖deriv (fun t => forward T r B t a) s - V a‖ ≤ ε

omit [CompleteSpace E] [TopologicalSpace Ω] [CompactSpace Ω] in
theorem Small.mono {S S' : Set E} (hT : Small T F r S) (hs : S' ⊆ S) : Small T F r S' := by
  intro ε he
  obtain ⟨δ,hδ,h⟩ := hT ε he
  exact ⟨δ,hδ,fun B hB hj t ht a ha => h B hB hj t ht a (hs ha)⟩

omit [CompleteSpace E] [TopologicalSpace Ω] [CompactSpace Ω] in
theorem StrongTime.small {S : Set E} (hT : StrongTime T F r S)
    (ha : horizontal r ∈ EU F spatial) : Small T F r S := by
  obtain ⟨V,hV⟩ := hT
  intro ε he
  obtain ⟨δ,hδ,hc⟩ := hV _ (half_pos he)
  refine ⟨δ,hδ,?_⟩
  intro B hB hnear t ht a hA
  have hi (s : ℝ) (hs : s ∈ Metric.ball r δ) : |s-r| < δ := by
    rwa [Metric.mem_ball,Real.dist_eq] at hs
  have h₁ (s : ℝ) (hs : s ∈ Metric.ball r δ) := hc _ ha
    (fun _ => by simpa using hδ) s (hi s hs) a hA
  have h₂ (s : ℝ) (hs : s ∈ Metric.ball r δ) := hc B hB hnear s (hi s hs) a hA
  have h := (convex_ball r δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => forward T r (horizontal r) s a - forward T r B s a)
    (f' := fun s => deriv (fun t => forward T r (horizontal r) t a) s -
      deriv (fun t => forward T r B t a) s) (C := ε)
    (fun s hs => ((h₁ s hs).1.hasDerivAt.sub (h₂ s hs).1.hasDerivAt).hasDerivWithinAt)
    (fun s hs => (norm_sub_le_norm_sub_add_norm_sub _ (V a) _).trans (by
      rw [norm_sub_rev (V a)]
      linarith only [(h₁ s hs).2,(h₂ s hs).2]))
    (Metric.mem_ball_self hδ) (show t ∈ Metric.ball r δ by rwa [Metric.mem_ball,Real.dist_eq])
  dsimp only at h
  rw [forward_zero,forward_zero,sub_self,sub_zero,forward_direct,Real.norm_eq_abs] at h
  exact h

/-- The skew form of the inferred outputs must be little-o in the
time spacing uniformly in the second site. No metric calibration used. -/
theorem Small.skew_bound (p : Patch F T M v w b k R) (H : SmoothFamily F)
    (hp : Periodic F spatial) (hr : |r-b| < k) (q : Fixed J τ)
    (m : Orbit τ (observed F T M v w r r) (J ξ))
    (hT : Small T F r (cloud (observed F T M v w r r) (J ξ)))
    (x : X) (hc : 0 < c) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y,
      skew (compress J (observed F T M v w r r x) ξ)
           (compress J (observed F T M v w r t y) ξ) ≤ c*‖ξ‖^2*|t-r| := by
  by_cases hn : ξ = 0
  · simp [hn,skew]
  have hR := p.size
  have hp' : 0 < 2*R*(1+R) := by positivity
  obtain ⟨σ,hσ,hσ'⟩ := exists_between (div_pos hc hp')
  obtain ⟨α,L,_,_,hu⟩ := shrinking_skew x p H hp hr q m hσ.le ((lt_div_iff₀' hp').mp hσ')
  have hj : 0 < ‖J ξ‖ := by rw [J.norm_map]; exact norm_pos_iff.mpr hn
  obtain ⟨δ,hδ,hsmall⟩ := hT _ (mul_pos hσ hj)
  have hnear : ∀ᶠ t in 𝓝 r, L*scale r t^2 < δ := (((scale_limit r).pow 2).const_mul L).eventually
    (gt_mem_nhds (show L*(0:ℝ)^2 < δ by simpa using hδ))
  filter_upwards [hu,hnear.filter_mono nhdsWithin_le_nhds] with t hut ht y
  by_contra! hy
  obtain ⟨z,_,h₀,⟨B,hB⟩,h⟩ := hut y hy
  have hs := hsmall B hB.1 (fun a => (hB.2.2.2 a).trans ht) t (h₀.trans_lt ht)
  rcases h B hB.1 z y (congrArg Prod.fst hB.2.1) (congrArg Prod.fst hB.2.2.1) with h₁|h₂
  · exact (hs _ (Or.inl rfl)).not_gt h₁
  · exact (hs _ (Or.inr ⟨z,rfl⟩)).not_gt h₂

/-- Even after a perfect comparison at just one starting event,
the later vector calibration error has a linear lower bound. -/
theorem Small.price (p : Patch F T M v w b k R) (H : SmoothFamily F)
    (hp : Periodic F spatial) (hr : |r-b| < k) (q : Fixed J τ)
    (m : Orbit τ (observed F T M v w r r) (J ξ))
    (hx : compress J (observed F T M v w r r x) ξ = G r ξ)
    (hsk : LocalForm.sensitive G (c*‖ξ‖^2) ξ r)
    (hT : Small T F r (cloud (observed F T M v w r r) (J ξ)))
    {η : ℝ} (he : 2*R*η < c) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y,
      η*‖ξ‖*|t-r| < ‖compress J (observed F T M v w r t y) ξ - G t ξ‖ := by
  have hR := p.size
  have hX : ‖G r ξ‖ ≤ R * ‖ξ‖ := by
    rw [← hx]
    exact ((compress J _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((Leak.norm_compress J _).trans (p.norm _ hr x)) (norm_nonneg _))
  filter_upwards [hT.skew_bound p H hp hr q m x (sub_pos.mpr he),hsk] with t hut ht y
  by_contra! h
  rw [norm_sub_rev] at h
  have hu := hut y
  rw [hx] at hu
  have hl := LocalForm.calibration (G r ξ) (G t ξ) (G r ξ)
    (compress J (observed F T M v w r t y) ξ)
  rw [sub_self,norm_zero,zero_mul,zero_add] at hl
  exact ht.not_ge (hl.trans ((add_le_add hu
    (mul_le_mul_of_nonneg_left (mul_le_mul hX h (norm_nonneg _) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2))).trans (by ring_nf; exact le_rfl)))

/-- One fixed input suffices to exclude calibration at every point of
each sufficiently close, distinct time slice. -/
theorem Small.isolated (p : Patch F T M v w b k R) (H : SmoothFamily F)
    (hp : Periodic F spatial) (hr : |r-b| < k) (q : Fixed J τ)
    (m : Orbit τ (observed F T M v w r r) (J ξ))
    (hx : compress J (observed F T M v w r r x) ξ = G r ξ)
    (hc : 0 < c) (hsk : LocalForm.sensitive G (c*‖ξ‖^2) ξ r)
    (hT : Small T F r (cloud (observed F T M v w r r) (J ξ))) :
    ∀ᶠ t : ℝ in 𝓝[≠] r, ∀ y, compress J (observed F T M v w r t y) ξ ≠ G t ξ := by
  filter_upwards [hT.price p H hp hr q m hx hsk (η:=0) (by simpa using hc)] with t ht y
  exact sub_ne_zero.mp (norm_pos_iff.mp (by simpa using ht y))

#print axioms Small.skew_bound
#print axioms Small.price
#print axioms StrongTime.small
#print axioms Small.isolated
end ADM.Slice.Holonomy.State
