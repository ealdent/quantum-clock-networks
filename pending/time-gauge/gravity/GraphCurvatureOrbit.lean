import GraphCurvature

/-! # An extension-independent obstruction to mixed time evolution

An ordered rectangular quotient can be moved onto a first derivative
of each of two test vectors. If its norms had a bounded subnet, this
would place the inner normal output in the outer adjoint domain.
-/
noncomputable section
namespace ADM.GraphKinematics.Curvature
open Filter MeasureTheory
open scoped Topology InnerProductSpace
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000

variable {D : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def step (t : ℝ) (U : E ≃ₗᵢ[ℂ] E) (x : E) := t⁻¹ • (U x - x)

theorem step_pair (t : ℝ) (U : E ≃ₗᵢ[ℂ] E) (x y : E) :
    ⟪step t U x,y⟫_ℂ = ⟪x,step t U.symm y⟫_ℂ := by
  unfold step
  rw [← Complex.coe_smul,← Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,inner_sub_left,inner_sub_right,U.inner_map_eq_flip]

theorem step_limit {U : ℝ → E ≃ₗᵢ[ℂ] E} {x y : E} (hu : U 0 x = x)
    (h : HasDerivAt (fun t => U t x) y 0) :
    Tendsto (fun t => step t (U t) x) (𝓝[≠] (0:ℝ)) (𝓝 y) := by
  simpa only [step,zero_add,hu] using hasDerivAt_iff_tendsto_slope_zero.mp h

variable [CompleteSpace E] {s : Positions D E} {H : s.Operator} {x : E}

theorem large_pair (hx : ¬s.Accepts H x) (C : ℝ) (hc : 0 ≤ C) :
    ∃ b, C * ‖s.J b‖ < ‖⟪x,H (s.insertion b)⟫_ℂ‖ := by
  by_contra! h
  let L := (innerSL ℂ x).toLinearMap.comp (H.comp s.J.rangeRestrict)
  obtain ⟨y,_,hy⟩ := s.toTests.represent (l:=L) hc h
  exact hx ⟨y,fun b => (hy b).symm⟩

/-- The indices may vary the extension as well as the time steps.
Only first-order convergence on the original tests is needed. -/
theorem mixed_large {ι : Type*} {l : Filter ι}
    {t : ι → ℝ} {U : ι → E ≃ₗᵢ[ℂ] E} {v : ι → E}
    (hx : ¬s.Accepts H x)
    (hu : ∀ b, Tendsto (fun i => step (t i) (U i).symm (s.J b)) l
      (𝓝 (Complex.I • H (s.insertion b))))
    (hv : Tendsto v l (𝓝 (-Complex.I • x))) :
    Tendsto (fun i => ‖step (t i) (U i) (v i)‖) l atTop := by
  refine tendsto_atTop.2 fun C => ?_
  obtain ⟨b,hb⟩ := large_pair hx (max C 0) (le_max_right _ _)
  have ht := (hv.inner (𝕜:=ℂ) (hu b)).norm
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj,
    norm_neg,Complex.norm_I,one_mul,one_mul] at ht
  filter_upwards [ht.eventually (lt_mem_nhds hb)] with i hi
  change max C 0 * ‖s.J b‖ < ‖⟪v i,step (t i) (U i).symm (s.J b)⟫_ℂ‖ at hi
  rw [←step_pair] at hi
  exact (le_max_left C 0).trans
    (lt_of_mul_lt_mul_right (hi.trans_le (norm_inner_le_norm _ _)) (norm_nonneg _)).le

/-- Limit over the product of two punctured neighborhoods. In particular,
the two increments may be equal, of opposite sign, or of unrelated sizes. -/
theorem mixed {U V : ℝ → E ≃ₗᵢ[ℂ] E}
    (hx : ¬s.Accepts H x) (hu : ∀ z, U 0 z = z) (hv : ∀ z, V 0 z = z)
    (hU : ∀ b, HasDerivAt (fun t => (U t).symm (s.J b)) (Complex.I • H (s.insertion b)) 0)
    (hV : HasDerivAt (fun t => V t (s.J 1)) (-Complex.I • x) 0) :
    Tendsto (fun p : ℝ × ℝ => ‖step p.1 (U p.1) (step p.2 (V p.2) (s.J 1))‖)
      (𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ)) atTop := by
  have hu' (z : E) : (U 0).symm z = z := (U 0).injective (by rw [LinearIsometryEquiv.apply_symm_apply,hu])
  exact mixed_large (U:=fun p : ℝ × ℝ => U p.1) (t:=Prod.fst)
    (v:=fun p => step p.2 (V p.2) (s.J 1)) hx
    (fun b => (step_limit (U:=fun t => (U t).symm) (hu' _) (hU b)).comp tendsto_fst)
    ((step_limit (hv _) hV).comp tendsto_snd)

variable {Ω X C : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [TopologicalSpace X] {κ : ℂ} {N M : X → ℂ}

/-- Specialization to the overlap of curvature lapses. -/
theorem Criterion.mixed {s : Positions D (Lp ℂ 2 μ)} {d : D → Lp ℂ 2 μ}
    {q : Tensor D} {W : s.Potential} {H : s.Operator} {x y : Lp ℂ 2 μ}
    (w : Criterion s q W x y d C κ N M) (h : s.Develops q W H)
    (ho : ∃ p, N p * M p ≠ 0) {U V : ℝ → Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ}
    (hu : ∀ z, U 0 z = z) (hv : ∀ z, V 0 z = z)
    (hU : ∀ b, HasDerivAt (fun t => (U t).symm (s.J b)) (Complex.I • H (s.insertion b)) 0)
    (hV : HasDerivAt (fun t => V t (s.J 1)) (-Complex.I • x) 0) :
    Tendsto (fun p : ℝ × ℝ => ‖step p.1 (U p.1) (step p.2 (V p.2) (s.J 1))‖)
      (𝓝[≠] (0:ℝ) ×ˢ 𝓝[≠] (0:ℝ)) atTop := by
  obtain ⟨p,hp⟩ := ho
  exact Curvature.mixed (fun hx => hp ((w.accepts h).mp hx p)) hu hv hU hV

#print axioms step_pair
#print axioms step_limit
#print axioms large_pair
#print axioms mixed_large
#print axioms mixed
#print axioms Criterion.mixed
end ADM.GraphKinematics.Curvature
