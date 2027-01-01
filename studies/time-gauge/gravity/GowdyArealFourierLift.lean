import GowdyArealFourierBase

/-! # Transporting arbitrary scalar unitaries to vector-valued sections

Take the closure of the graph on finite sums of elementary sections.
The tensor inner product makes both projections isometries in the
product maximum norm. Their ranges are closed and contain all elementary
sections, so they are onto.
-/
noncomputable section
namespace ADM.Gowdy.ArealFourier
open History MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem surjective_of_tensors {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (T : F →ₗᵢ[ℂ] Kin E) (h : ∀ f v, ∃ x, T x = tensor f v) :
    Function.Surjective T := by
  intro x
  refine tensor_induction (fun y => y ∈ Set.range T)
    T.isometry.isClosedEmbedding.isClosed_range ?_ h x
  rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
  exact ⟨u+v,map_add T u v⟩

private theorem finite_norm {J : Type} (a b : J → Kin E)
    (he : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ) (x : J →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ a x‖ = ‖Finsupp.linearCombination ℂ b x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,he]

variable [CompleteSpace E]

private theorem transport_exists (A : Weyl.Unitary) :
    ∃ T : Op (Kin E), ∀ f v, T (tensor f v) = tensor (A f) v := by
  let a := fun z : Weyl.H × E => tensor z.1 z.2
  let b := fun z : Weyl.H × E => tensor (A z.1) z.2
  have he (i j : Weyl.H × E) : ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ := by
    simp only [a,b,tensor_inner,LinearIsometryEquiv.inner_map_map]
  let G := LinearMap.range
    ((Finsupp.linearCombination ℂ a).prod (Finsupp.linearCombination ℂ b))
  have hn : (G.topologicalClosure : Set (Kin E × Kin E)) ⊆ {z | ‖z.1‖ = ‖z.2‖} := by
    refine closure_minimal ?_ (isClosed_eq continuous_fst.norm continuous_snd.norm)
    rintro _ ⟨x,rfl⟩
    exact finite_norm a b he x
  have hg (f : Weyl.H) (v : E) : (tensor f v,tensor (A f) v) ∈ G.topologicalClosure := by
    apply G.le_topologicalClosure
    refine ⟨Finsupp.single (f,v) 1,?_⟩
    change (Finsupp.linearCombination ℂ a (Finsupp.single (f,v) 1),
      Finsupp.linearCombination ℂ b (Finsupp.single (f,v) 1)) = (a (f,v),b (f,v))
    rw [Finsupp.linearCombination_single,Finsupp.linearCombination_single,one_smul,one_smul]
  let L : G.topologicalClosure →ₗᵢ[ℂ] Kin E :=
    ⟨(LinearMap.fst ℂ _ _).comp G.topologicalClosure.subtype,fun z => by
      change ‖z.val.1‖ = ‖z.val‖
      rw [Prod.norm_def,show ‖z.val.1‖ = ‖z.val.2‖ from hn z.property,max_self]⟩
  let R : G.topologicalClosure →ₗᵢ[ℂ] Kin E :=
    ⟨(LinearMap.snd ℂ _ _).comp G.topologicalClosure.subtype,fun z => by
      change ‖z.val.2‖ = ‖z.val‖
      rw [Prod.norm_def,show ‖z.val.1‖ = ‖z.val.2‖ from hn z.property,max_self]⟩
  have hL : Function.Surjective L :=
    surjective_of_tensors L fun f v => ⟨⟨_,hg f v⟩,rfl⟩
  have hR : Function.Surjective R := by
    refine surjective_of_tensors R fun f v => ?_
    obtain ⟨g,rfl⟩ := A.surjective f
    exact ⟨⟨_,hg g v⟩,rfl⟩
  let U := LinearIsometryEquiv.ofSurjective L hL
  let V := LinearIsometryEquiv.ofSurjective R hR
  refine ⟨U.symm.trans V,fun f v => ?_⟩
  let z : G.topologicalClosure := ⟨_,hg f v⟩
  change V (U.symm (U z)) = V z
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- The tensor product of a scalar unitary with the identity on the other modes. -/
def transport (A : Weyl.Unitary) : Op (Kin E) := (transport_exists A).choose

theorem transport_tensor (A : Weyl.Unitary) (f : Weyl.H) (v : E) :
    transport A (tensor f v) = tensor (A f) v :=
  (transport_exists A).choose_spec f v

theorem transport_lift (A : Weyl.Unitary) (V : Op E) (x : Kin E) :
    transport A (ArealFree.lift V x) = ArealFree.lift V (transport A x) := by
  refine LinearIsometryEquiv.congr_fun (tensor_ext
    (A := (ArealFree.lift V).trans (transport A))
    (B := (transport A).trans (ArealFree.lift V)) ?_) x
  intro f v
  simp only [LinearIsometryEquiv.trans_apply,lift_tensor,transport_tensor]

theorem transport_trans (A B : Weyl.Unitary) :
    (transport (E := E) A).trans (transport B) = transport (A.trans B) := by
  apply tensor_ext
  intro f v
  simp only [LinearIsometryEquiv.trans_apply,transport_tensor]

theorem transport_symm (A : Weyl.Unitary) :
    (transport (E := E) A).symm = transport A.symm := by
  apply tensor_ext
  intro f v
  apply (transport A).injective
  rw [LinearIsometryEquiv.apply_symm_apply,transport_tensor,transport_tensor,
    LinearIsometryEquiv.apply_symm_apply]

theorem transport_W (a b : ℝ) :
    transport (E := E) (Weyl.W a b) = ArealFree.W a b := by
  apply tensor_ext
  exact fun f v => (transport_tensor _ f v).trans (W_tensor a b f v).symm

theorem transport_tendsto {ι : Type*} {l : Filter ι} {A : ι → Weyl.Unitary}
    {B : Weyl.Unitary} (h : ∀ f, Tendsto (fun i => A i f) l (𝓝 (B f))) (x : Kin E) :
    Tendsto (fun i => transport (A i) x) l (𝓝 (transport B x)) := by
  have he : UniformEquicontinuous (fun i => ⇑(transport (E := E) (A i))) :=
    LipschitzWith.uniformEquicontinuous _ 1 fun i => (transport _).isometry.lipschitz
  refine tensor_induction
    (fun y => Tendsto (fun i => transport (A i) y) l (𝓝 (transport B y)))
    (he.equicontinuous.isClosed_setOf_tendsto (transport B).continuous) ?_ ?_ x
  · intro _ _ ha hb
    simpa only [map_add] using ha.add hb
  · intro f v
    simp only [transport_tensor]
    exact ((tensor_continuous v).tendsto _).comp (h f)

theorem transport_joint {ι : Type*} [TopologicalSpace ι] (A : ι → Weyl.Unitary)
    (h : ∀ f, Continuous (fun i => A i f)) :
    Continuous (fun p : ι × Kin E => transport (A p.1) p.2) := by
  apply ArealFree.joint_of_strong (fun i => transport (A i))
  intro x
  exact continuous_iff_continuousAt.mpr fun i => transport_tendsto (fun f => (h f).tendsto i) x

#print axioms transport
#print axioms transport_tensor
#print axioms transport_lift
#print axioms transport_trans
#print axioms transport_symm
#print axioms transport_W
#print axioms transport_tendsto
#print axioms transport_joint

end ADM.Gowdy.ArealFourier
