import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
namespace ModularTime.Three
open Set Submodule
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}

variable {s : Set (H × K)}

theorem extend_right {x : H × K} (h : ∀ y ∈ s, ⟪x.1,y.1⟫_ℝ = ⟪x.2,y.2⟫_ℝ)
    {y : H × K} (hy : y ∈ span ℝ s) : ⟪x.1,y.1⟫_ℝ = ⟪x.2,y.2⟫_ℝ := by
  induction hy using Submodule.span_induction with
  | mem => exact h _ ‹_›
  | zero => simp
  | add a b _ _ u v => simp only [Prod.fst_add,Prod.snd_add,inner_add_right,u,v]
  | smul c x _ e => simp only [Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,e]

theorem equal_on_span (h : ∀ x ∈ s, ∀ y ∈ s, ⟪x.1,y.1⟫_ℝ = ⟪x.2,y.2⟫_ℝ)
    {x y : H × K} (hx : x ∈ span ℝ s) (hy : y ∈ span ℝ s) :
    ⟪x.1,y.1⟫_ℝ = ⟪x.2,y.2⟫_ℝ := by
  apply extend_right _ hy
  intro z hz
  rw [real_inner_comm,real_inner_comm z.2 x.2]
  exact extend_right (h z hz) hx

theorem graph_norm (h : ∀ x ∈ s, ∀ y ∈ s, ⟪x.1,y.1⟫_ℝ = ⟪x.2,y.2⟫_ℝ)
    {x : H × K} (hx : x ∈ (span ℝ s).topologicalClosure) : ‖x.1‖ = ‖x.2‖ := by
  have z : IsClosed {p : H × K | ‖p.1‖ = ‖p.2‖} :=
    isClosed_eq continuous_fst.norm continuous_snd.norm
  refine closure_minimal (s := (span ℝ s : Set (H × K))) ?_ z hx
  intro y hy
  have e := equal_on_span h hy hy
  simp only [real_inner_self_eq_norm_sq] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

/-- Two families, possibly not countable, in different real Hilbert spaces.
Identical Gram data and totality in the reference give a real isometry. -/
theorem gram_map [CompleteSpace H] [CompleteSpace K] (x : J → H) (y : J → K)
    (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ)
    (total : Dense (span ℝ (range x) : Set H)) :
    ∃ W : H →ₗᵢ[ℝ] K, ∀ i, W (x i) = y i := by
  let s := range (fun i => (x i,y i))
  let M := (span ℝ s).topologicalClosure
  have n (w : M) : ‖w.val.1‖ = ‖w.val.2‖ := by
    refine graph_norm ?_ w.property
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact h i j
  let A : M →ₗᵢ[ℝ] H := ⟨(LinearMap.fst ℝ H K).comp M.subtype,fun w => by
    change ‖w.val.1‖ = ‖w.val‖
    rw [Prod.norm_def,n,max_self]⟩
  let B : M →ₗᵢ[ℝ] K := ⟨(LinearMap.snd ℝ H K).comp M.subtype,fun w => by
    change ‖w.val.2‖ = ‖w.val‖
    rw [Prod.norm_def,n,max_self]⟩
  let u (i : J) : M := ⟨(x i,y i),(span ℝ s).le_topologicalClosure
    (subset_span (mem_range_self (f := fun i => (x i,y i)) i))⟩
  haveI : CompleteSpace M := (span ℝ s).isClosed_topologicalClosure.completeSpace_coe
  have sur : Function.Surjective A := by
    intro a
    have sub : span ℝ (range x) ≤ LinearMap.range A.toLinearMap := by
      refine span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact ⟨u i,rfl⟩
    exact closure_minimal (show (span ℝ (range x) : Set H) ⊆ range A from sub)
      A.isometry.isClosedEmbedding.isClosed_range (total a)
  let L := LinearIsometryEquiv.ofSurjective A sur
  refine ⟨B.comp L.symm.toLinearIsometry,fun i => ?_⟩
  change B (L.symm (L (u i))) = y i
  rw [L.symm_apply_apply]
  rfl
end ModularTime.Three
