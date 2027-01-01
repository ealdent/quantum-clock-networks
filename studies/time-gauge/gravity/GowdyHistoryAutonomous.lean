import GowdyHistoryAutonomousBase

/-! # Self-adjointness from dense complete Schrödinger orbits

The graph norm controls the inverse of either imaginary translate. The
closed graph therefore gives closed ranges. The two deficiency spaces
vanish by the orbit argument, so both translates are onto.
-/
noncomputable section
namespace ADM.Gowdy.History
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 650000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem symmetric_translate_norm (H : LinearPMap ℂ E E) (hs : H.IsFormalAdjoint H)
    (σ : ℝ) (z : H.domain) :
    ‖H z + ((σ:ℂ) * Complex.I) • z.val‖ ^ 2 = ‖H z‖ ^ 2 + σ^2 * ‖z.val‖ ^ 2 := by
  let v := ((σ:ℂ) * Complex.I) • z.val
  have h : ⟪H z + v,H z + v⟫_ℂ = ⟪H z,H z⟫_ℂ + ⟪v,v⟫_ℂ := by
    unfold v
    rw [inner_add_left,inner_add_right,inner_add_right,inner_smul_right,inner_smul_left,
      hs z z,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  simp only [inner_self_eq_norm_sq_to_K] at h
  have hn : ‖H z + v‖ ^ 2 = ‖H z‖ ^ 2 + ‖v‖ ^ 2 := by exact_mod_cast h
  change ‖H z + v‖ ^ 2 = _
  rw [hn]
  unfold v
  rw [norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]

variable [CompleteSpace E]

/-- Surjectivity of both imaginary translates, before using the adjoint. -/
theorem autonomous_onto (H : LinearPMap ℂ E E) (hc : H.IsClosed)
    (hs : H.IsFormalAdjoint H)
    (hd : Dense {x : E | ∃ u : ℝ → E, u 0 = x ∧ (∀ t, ‖u t‖ = ‖x‖) ∧
      ∀ t, ∃ hx : u t ∈ H.domain, HasDerivAt u ((-Complex.I) • H ⟨u t,hx⟩) t})
    {σ : ℝ} (hσ : σ^2 = 1) (v : E) : ∃ z : H.domain,
    H z + ((σ:ℂ) * Complex.I) • z.val = v := by
  let c := (σ:ℂ) * Complex.I
  let T : H.graph →L[ℂ] E :=
    (ContinuousLinearMap.snd ℂ E E + c • ContinuousLinearMap.fst ℂ E E).comp H.graph.subtypeL
  have ht : AntilipschitzWith 1 T := by
    apply T.antilipschitz_of_bound
    intro p
    obtain ⟨z,hz,hy⟩ := H.mem_graph_iff.mp p.property
    change max ‖p.val.1‖ ‖p.val.2‖ ≤ (1:ℝ) * ‖p.val.2 + c • p.val.1‖
    rw [←hz,←hy,one_mul]
    have he := symmetric_translate_norm H hs σ z
    rw [hσ,one_mul] at he
    apply max_le <;> apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <;>
      rw [he] <;> simp
  let K := LinearMap.range T.toLinearMap
  haveI : CompleteSpace H.graph :=
    (show IsClosed (H.graph : Set (E × E)) from hc).completeSpace_coe
  have hK : IsClosed (K : Set E) := ht.isClosed_range T.uniformContinuous
  haveI : CompleteSpace K := hK.completeSpace_coe
  have he : K = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro w hw
    apply autonomous_deficiency H hd (σ := σ) (by intro h; simp [h] at hσ)
    intro z
    exact (K.mem_orthogonal w).mp hw _ ⟨⟨(z.val,H z),H.mem_graph_iff.mpr ⟨z,rfl,rfl⟩⟩,rfl⟩
  have hv : v ∈ K := by rw [he]; exact Submodule.mem_top
  obtain ⟨p,hp⟩ := hv
  obtain ⟨z,hz,hy⟩ := H.mem_graph_iff.mp p.property
  refine ⟨z,?_⟩
  rw [hz,hy]
  exact hp

/-- A closed symmetric generator is self-adjoint if a dense set of states
has norm-preserving strong trajectories on the whole time axis. -/
theorem autonomous_selfAdjoint (H : LinearPMap ℂ E E) (hc : H.IsClosed)
    (hs : H.IsFormalAdjoint H)
    (hd : Dense {x : E | ∃ u : ℝ → E, u 0 = x ∧ (∀ t, ‖u t‖ = ‖x‖) ∧
      ∀ t, ∃ hx : u t ∈ H.domain, HasDerivAt u ((-Complex.I) • H ⟨u t,hx⟩) t}) :
    IsSelfAdjoint H := by
  have hdom : Dense (H.domain : Set E) := by
    apply hd.mono
    rintro x ⟨u,h₀,_,hu⟩
    rw [←h₀]
    exact (hu 0).choose
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm ?_ (hs.le_adjoint hdom)
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨z,hz,hy⟩ := H.adjoint.mem_graph_iff.mp hp
  change (p.1,p.2) ∈ H.graph
  rw [←hz,←hy]
  obtain ⟨q,hq⟩ := autonomous_onto H hc hs hd (σ := 1) (by norm_num)
    (H.adjoint z + Complex.I • z.val)
  rw [Complex.ofReal_one,one_mul] at hq
  have he : q.val = z.val := by
    apply ext_inner_left ℂ
    intro u
    obtain ⟨r,hr⟩ := autonomous_onto H hc hs hd (σ := -1) (by norm_num) u
    rw [Complex.ofReal_neg,Complex.ofReal_one,neg_mul,one_mul,neg_smul,←sub_eq_add_neg] at hr
    have ht := congrArg (fun x : E => ⟪r.val,x⟫_ℂ) hq
    dsimp only at ht
    rw [inner_add_right,inner_add_right,inner_smul_right,inner_smul_right] at ht
    rw [←hr,inner_sub_left,inner_sub_left,inner_smul_left,inner_smul_left,
      Complex.conj_I,neg_mul,neg_mul,sub_neg_eq_add,sub_neg_eq_add,hs r q,
      (LinearPMap.adjoint_isFormalAdjoint hdom).symm r z]
    exact ht
  rw [he] at hq
  exact H.mem_graph_iff.mpr ⟨q,he,add_right_cancel hq⟩

#print axioms symmetric_translate_norm
#print axioms autonomous_onto
#print axioms autonomous_selfAdjoint

end ADM.Gowdy.History
