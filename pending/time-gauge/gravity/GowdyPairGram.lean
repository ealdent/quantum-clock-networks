import GowdyPairSpace

/-! # Extending a map of total two-mode families

Finite linear combinations are allowed to have nonunique presentations.
Matching Gram matrices prove their images are well defined before extension.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000


variable {J : Type} {a b : J → H₂}

def Total₂ (a : J → H₂) : Prop := DenseRange (Finsupp.linearCombination ℂ a)

theorem total₂_iff : Total₂ a ↔ (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤ := by
  rw [← Finsupp.range_linearCombination]
  constructor
  · intro h
    apply eq_top_iff.mpr
    exact fun x _ => h x
  · intro h x
    change x ∈ (LinearMap.range (Finsupp.linearCombination ℂ a)).topologicalClosure
    rw [h]
    exact Submodule.mem_top

theorem Total₂.induction (ha : Total₂ a) (P : H₂ → Prop) (hc : IsClosed {x | P x})
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x+y)) (hsmul : ∀ c : ℂ, ∀ x, P x → P (c • x))
    (h : ∀ i, P (a i)) (x : H₂) : P x := by
  unfold Total₂ at ha
  refine ha.induction_on x hc (fun f => ?_)
  rw [Finsupp.linearCombination_apply,Finsupp.sum]
  exact Finset.sum_induction _ P hadd h0 (fun i _ => hsmul _ _ (h i))

theorem Total₂.ext (ha : Total₂ a) {A B : Unitary₂}
    (h : ∀ i, A (a i) = B (a i)) (x : H₂) : A x = B x := by
  refine ha.induction (fun f => A f = B f) (isClosed_eq A.continuous B.continuous)
    ?_ ?_ ?_ h x
  · simp
  · intro u v hu hv
    rw [map_add,map_add,hu,hv]
  · intro c u hu
    rw [map_smul,map_smul,hu]

theorem Total₂.reindex (ha : Total₂ a) {I : Type} (f : I → J) (hf : Function.Surjective f) :
    Total₂ (fun i => a (f i)) := by
  rw [total₂_iff] at ha ⊢
  simpa only [← Function.comp_def,Set.range_comp,Set.range_eq_univ.mpr hf,
    Set.image_univ] using ha

private theorem finite_inner (he : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ) (x : J →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ a x‖ = ‖Finsupp.linearCombination ℂ b x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,he]

private theorem extend₂ {E : Type} [AddCommGroup E] [Module ℂ E]
    (a b : E →ₗ[ℂ] H₂) (C : ℝ) (hd : DenseRange a)
    (hb : ∀ x, ‖b x‖ ≤ C * ‖a x‖) :
    ∃ T : H₂ →L[ℂ] H₂, ∀ x, T (a x) = b x := by
  let K := LinearMap.range a
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective
    a.rangeRestrict (LinearMap.range_rangeRestrict a)
  have hr' (x : K) : a (r x) = x := congrArg Subtype.val (LinearMap.congr_fun hr x)
  let S : K →L[ℂ] H₂ := (b.comp r).mkContinuous C (by
    intro x
    change ‖b (r x)‖ ≤ C * ‖(x : H₂)‖
    simpa only [hr' x] using hb (r x))
  have hd' : DenseRange K.subtypeL := by
    intro w
    apply closure_mono _ (hd w)
    rintro _ ⟨x,rfl⟩
    exact ⟨a.rangeRestrict x,rfl⟩
  refine ⟨S.extend K.subtypeL hd' K.subtypeₗᵢ.isometry.isUniformInducing, fun x => ?_⟩
  change S.extend _ _ _ (K.subtypeL (a.rangeRestrict x)) = _
  rw [ContinuousLinearMap.extend_eq]
  change b (r (a.rangeRestrict x)) = b x
  have he : a (r (a.rangeRestrict x)) = a x := hr' _
  have h := hb (r (a.rangeRestrict x) - x)
  rw [map_sub a, he, sub_self, norm_zero, mul_zero, norm_le_zero_iff, map_sub] at h
  exact sub_eq_zero.mp h


theorem gram₂ (ha : Total₂ a) (hb : Total₂ b)
    (he : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ) :
    ∃ A : Unitary₂, ∀ i, A (a i) = b i := by
  unfold Total₂ at ha hb
  let A := Finsupp.linearCombination ℂ a
  let B := Finsupp.linearCombination ℂ b
  obtain ⟨T,ht⟩ := extend₂ A B 1 ha (by
    intro x
    rw [one_mul]
    exact (finite_inner he x).ge)
  have hn (x : H₂) : ‖T x‖ = ‖x‖ := by
    refine ha.induction_on x (isClosed_eq T.continuous.norm continuous_norm) ?_
    intro y
    change ‖T (A y)‖ = ‖A y‖
    rw [ht]
    exact (finite_inner he y).symm
  let V : H₂ →ₗᵢ[ℂ] H₂ := ⟨T.toLinearMap,hn⟩
  have hv : Function.Surjective V := by
    intro y
    refine hb.induction_on (p := fun z => z ∈ Set.range V) y
      V.isometry.isClosedEmbedding.isClosed_range ?_
    exact fun x => ⟨A x,ht x⟩
  refine ⟨LinearIsometryEquiv.ofSurjective V hv,fun i => ?_⟩
  change T (a i) = b i
  simpa only [A,B,Finsupp.linearCombination_single,one_smul] using ht (Finsupp.single i 1)

theorem Total₂.tendsto {ι : Type*} {l : Filter ι} (ha : Total₂ a)
    (V : ι → Unitary₂) (A : Unitary₂)
    (ht : ∀ j, Tendsto (fun i => V i (a j)) l (𝓝 (A (a j)))) (f : H₂) :
    Tendsto (fun i => V i f) l (𝓝 (A f)) := by
  have hs (x : H₂) (hx : x ∈ Submodule.span ℂ (Set.range a)) :
      Tendsto (fun i => V i x) l (𝓝 (A x)) := by
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact ht j
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
    | smul c x _ hx => simp only [map_smul]; exact tendsto_const_nhds.smul hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  unfold Total₂ at ha
  obtain ⟨x,hd⟩ := ha.exists_dist_lt f hp
  have hx : Finsupp.linearCombination ℂ a x ∈ Submodule.span ℂ (Set.range a) := by
    rw [← Finsupp.range_linearCombination]
    exact LinearMap.mem_range_self _ _
  filter_upwards [Metric.tendsto_nhds.mp (hs _ hx) (ε/3) hp] with i hi
  let y := Finsupp.linearCombination ℂ a x
  change dist f y < _ at hd
  change dist (V i y) (A y) < _ at hi
  apply lt_of_le_of_lt (dist_triangle4 _ (V i y) (A y) _)
  rw [(V i).isometry.dist_eq,A.isometry.dist_eq,dist_comm y]
  linarith

#print axioms Total₂.induction
#print axioms Total₂.tendsto
#print axioms gram₂
end ADM.Gowdy.Weyl
