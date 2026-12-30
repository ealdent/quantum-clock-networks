import GowdySpectrumForward

/-!
# A bounded regularizer criterion

A sequence of contractions approaching the identity, mapping all vectors
into the closed graph domain, yields self-adjointness if the skew parts
of the regularized operators are uniformly bounded. The proof uses weak
closedness of the original graph. No semiboundedness is required.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Criterion
open UniformSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 800000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T : LinearPMap ℂ E E} {b : ℝ}

variable [CompleteSpace E]

theorem graph_limit (hc : IsClosed (T.graph : Set (E × E)))
    {u v : ℕ → E} {x y : E} (hm : ∀ n, (u n,v n) ∈ T.graph)
    (hu : Tendsto u atTop (𝓝 x))
    (hv : ∀ w, Tendsto (fun n => ⟪w,v n⟫_ℂ) atTop (𝓝 ⟪w,y⟫_ℂ)) :
    (x,y) ∈ T.graph := by
  letI := NormedSpace.restrictScalars ℝ ℂ E
  by_contra h
  obtain ⟨f,a,hs,hlt⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (T.graph.restrictScalars ℝ).convex hc h
  obtain ⟨w,hw⟩ := (InnerProductSpace.toDual ℂ E).surjective
    (f.comp (ContinuousLinearMap.inr ℂ E E))
  have eq (z : E) : ⟪w,z⟫_ℂ = f (0,z) := DFunLike.congr_fun hw z
  have lim : Tendsto (fun n => f (u n,v n)) atTop (𝓝 (f (x,y))) := by
    have hh : Tendsto (fun n => f (u n,0)) atTop (𝓝 (f (x,0))) :=
      f.continuous.continuousAt.tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
    simpa only [eq,←map_add,Prod.mk_add_mk,add_zero,zero_add] using hh.add (hv w)
  exact hlt.not_ge (le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp lim)
    (Eventually.of_forall fun n => (hs _ (hm n)).le))

omit [CompleteSpace E] in
theorem weak_of_dense {v : ℕ → E} {y : E} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ n, ‖v n‖ ≤ M) (hd : Dense (T.domain : Set E))
    (ht : ∀ z : T.domain, Tendsto (fun n => ⟪z.val,v n⟫_ℂ) atTop (𝓝 ⟪z.val,y⟫_ℂ))
    (w : E) : Tendsto (fun n => ⟪w,v n⟫_ℂ) atTop (𝓝 ⟪w,y⟫_ℂ) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ha : 0 < M + ‖y‖ + 1 := by positivity
  obtain ⟨z,hz,h⟩ := hd.exists_dist_lt w (div_pos (half_pos hε) ha)
  rw [dist_eq_norm,lt_div_iff₀ ha] at h
  filter_upwards [Metric.tendsto_nhds.mp (ht ⟨z,hz⟩) _ (half_pos hε)] with n hn
  change dist ⟪z,v n⟫_ℂ ⟪z,y⟫_ℂ < _ at hn
  apply lt_of_le_of_lt (dist_triangle4 _ ⟪z,v n⟫_ℂ ⟪z,y⟫_ℂ _)
  rw [dist_comm ⟪z,y⟫_ℂ,dist_eq_norm,←inner_sub_left,dist_eq_norm ⟪w,y⟫_ℂ,←inner_sub_left]
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) (w-z) (v n)).trans
    (mul_le_mul_of_nonneg_left (hv n) (norm_nonneg _))
  linarith [h₁,norm_inner_le_norm (𝕜 := ℂ) (w-z) y,norm_nonneg (w-z)]

theorem selfAdjoint (hc : IsClosed (T.graph : Set (E × E)))
    (hd : Dense (T.domain : Set E)) (hs : T.IsFormalAdjoint T)
    (B L : ℕ → E →L[ℂ] E)
    (hB : ∀ n x, ‖B n x‖ ≤ ‖x‖)
    (ht : ∀ x, Tendsto (fun n => B n x) atTop (𝓝 x))
    (hL : ∀ n x, (B n x,L n x) ∈ T.graph)
    {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n z x, ‖⟪z,L n x⟫_ℂ - ⟪L n z,x⟫_ℂ‖ ≤ C * ‖z‖ * ‖x‖) :
    IsSelfAdjoint T := by
  have hmem (n : ℕ) (x : E) : ∃ z : T.domain, z.val = B n x ∧ T z = L n x :=
    T.mem_graph_iff.mp (hL n x)
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hs.le_adjoint hd)
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨x,hx,hy⟩ := T.adjoint.mem_graph_iff.mp hp
  change (p.1,p.2) ∈ T.graph
  rw [←hx,←hy]
  refine graph_limit hc (fun n => hL n x.val) (ht _) ?_
  let M := C * ‖x.val‖ + ‖T.adjoint x‖
  have hM : 0 ≤ M := by unfold M; positivity
  refine weak_of_dense hM ?_ hd ?_
  · intro n
    let z := L n x.val
    have hh := hu n z x.val
    obtain ⟨v,hv,e⟩ := hmem n z
    have e' : ⟪L n z,x.val⟫_ℂ = ⟪B n z,T.adjoint x⟫_ℂ := by
      rw [←e,←hv]
      exact (LinearPMap.adjoint_isFormalAdjoint hd).symm v x
    have aux : ‖⟪L n z,x.val⟫_ℂ‖ ≤ ‖z‖ * ‖T.adjoint x‖ := by
      rw [e']
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _))
    have he : ‖z‖^2 = (⟪z,z⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) z
    have hh' : ‖z‖^2 ≤ C * ‖z‖ * ‖x.val‖ + ‖z‖ * ‖T.adjoint x‖ := by
      rw [he]
      exact (Complex.re_le_norm _).trans
        ((norm_le_norm_sub_add _ _).trans (add_le_add hh aux))
    rcases (norm_nonneg z).eq_or_lt with e₀|e₀
    · exact e₀.ge.trans hM
    apply (mul_le_mul_iff_right₀ e₀).mp
    change ‖z‖ * ‖z‖ ≤ ‖z‖ * M
    unfold M
    linarith
  · intro z
    have h := (tendsto_const_nhds (x := T z)).inner (𝕜 := ℂ) (ht x.val)
    rw [(LinearPMap.adjoint_isFormalAdjoint hd).symm z x] at h
    exact h.congr' (Eventually.of_forall fun n => by
      obtain ⟨v,hv,e⟩ := hmem n x.val
      dsimp only
      rw [←hv,←e]
      exact hs z v)

#print axioms graph_limit
#print axioms selfAdjoint
end ADM.Gowdy.Operator.Criterion
