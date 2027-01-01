import GowdyWeylAction
import Mathlib.Analysis.Normed.Operator.Completeness

/-! # Matching Gram matrices on two total families

The families may be linearly dependent. Their joint graph gives the
well-defined linear isometry before extension to the entire Hilbert space.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000


private theorem extend_of_bound {E : Type} [AddCommGroup E] [Module ℂ E]
    (a b : E →ₗ[ℂ] H) (C : ℝ) (hd : DenseRange a)
    (hb : ∀ x, ‖b x‖ ≤ C * ‖a x‖) :
    ∃ T : H →L[ℂ] H, ∀ x, T (a x) = b x := by
  let K := LinearMap.range a
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective
    a.rangeRestrict (LinearMap.range_rangeRestrict a)
  have hr' (x : K) : a (r x) = x := congrArg Subtype.val (LinearMap.congr_fun hr x)
  let S : K →L[ℂ] H := (b.comp r).mkContinuous C (by
    intro x
    change ‖b (r x)‖ ≤ C * ‖(x : H)‖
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

variable {ι : Type} {a b : ι → H}

def Total (a : ι → H) : Prop :=
  (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤

theorem Total.induction (ha : Total a) (P : H → Prop) (hc : IsClosed {x | P x})
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x+y)) (hsmul : ∀ c : ℂ, ∀ x, P x → P (c • x))
    (h : ∀ i, P (a i)) (x : H) : P x := by
  have hh : ↑(Submodule.span ℂ (Set.range a)) ⊆ {x | P x} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
    | zero => exact h0
    | add x y _ _ hx hy => exact hadd x y hx hy
    | smul c x _ hx => exact hsmul c x hx
  apply closure_minimal hh hc
  change x ∈ (Submodule.span ℂ (Set.range a)).topologicalClosure
  rw [show (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤ from ha]
  exact Submodule.mem_top

private theorem range_dense {E : Type} [AddCommGroup E] [Module ℂ E] (f : E →ₗ[ℂ] H)
    (ha : Total a) (h : ∀ i, a i ∈ Set.range f) : DenseRange f := by
  have hs : Submodule.span ℂ (Set.range a) ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  intro x
  apply closure_mono (show ↑(Submodule.span ℂ (Set.range a)) ⊆ Set.range f from hs)
  change x ∈ (Submodule.span ℂ (Set.range a)).topologicalClosure
  rw [show (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤ from ha]
  exact Submodule.mem_top

private def graph (a b : ι → H) := Submodule.span ℂ (Set.range (fun i => (a i,b i)))

private theorem graph_inner (he : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ)
    {x y : H × H} (hx : x ∈ graph a b) (hy : y ∈ graph a b) :
    ⟪x.1,y.1⟫_ℂ = ⟪x.2,y.2⟫_ℂ := by
  unfold graph at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j,rfl⟩ := hy; exact he i j
    | zero => simp
    | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,hx,hy]
    | smul c x _ hx => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_right,hx]
  | zero => simp
  | add x y _ _ hx hy => simp only [Prod.fst_add,Prod.snd_add,inner_add_left,hx,hy]
  | smul c x _ hx => simp only [Prod.smul_fst,Prod.smul_snd,inner_smul_left,hx]

theorem gram_unitary (ha : Total a) (hb : Total b)
    (he : ∀ i j, ⟪a i,a j⟫_ℂ = ⟪b i,b j⟫_ℂ) :
    ∃ A : Unitary, ∀ i, A (a i) = b i := by
  let G := graph a b
  let A : G →ₗ[ℂ] H := (LinearMap.fst ℂ H H).comp G.subtype
  let B : G →ₗ[ℂ] H := (LinearMap.snd ℂ H H).comp G.subtype
  let g (i : ι) : G := ⟨(a i,b i),Submodule.subset_span ⟨i,rfl⟩⟩
  have da : DenseRange A := range_dense A ha (fun i => ⟨g i,rfl⟩)
  have db : DenseRange B := range_dense B hb (fun i => ⟨g i,rfl⟩)
  have hn (x : G) : ‖B x‖ = ‖A x‖ := by
    have e : ⟪B x,B x⟫_ℂ = ⟪A x,A x⟫_ℂ := (graph_inner he x.property x.property).symm
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at e
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact_mod_cast e
  obtain ⟨T,ht⟩ := extend_of_bound A B 1 da (by intro x; rw [hn,one_mul])
  have hn' (x : H) : ‖T x‖ = ‖x‖ := by
    refine da.induction_on x (isClosed_eq T.continuous.norm continuous_norm) ?_
    intro y
    rw [ht,hn]
  let V : H →ₗᵢ[ℂ] H := ⟨T.toLinearMap,hn'⟩
  have hv : Function.Surjective V := by
    intro y
    refine db.induction_on (p := fun z => z ∈ Set.range V) y
      V.isometry.isClosedEmbedding.isClosed_range ?_
    exact fun x => ⟨A x,ht x⟩
  exact ⟨LinearIsometryEquiv.ofSurjective V hv,fun i => ht (g i)⟩

#print axioms gram_unitary
#print axioms Total.induction
end ADM.Gowdy.Weyl
