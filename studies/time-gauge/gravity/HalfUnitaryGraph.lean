import HalfUnitaryRange
import Mathlib.Analysis.Normed.Operator.Completeness

/-! # The closed field graph is exactly the adjoint graph of the core
The inverse of the imaginary shift extends by a contraction estimate.
The opposite deficiency space is trivial, so the closed graph has no
proper symmetric extension. All pairs below belong to the Hilbert space.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000

def coreGraph (f : R) : Submodule ℂ (Space × Space) :=
  LinearMap.range (embed.prod (embed.comp (LinearMap.mul ℂ P (field f))))

def fieldGraph (f : R) : Submodule ℂ (Space × Space) := (coreGraph f).topologicalClosure

theorem graph_core (f : R) (p : P) :
    (embed p,embed (field f*p)) ∈ fieldGraph f :=
  (coreGraph f).le_topologicalClosure ⟨p,rfl⟩

theorem graph_induction (f : R) (x y : Space) (h : (x,y) ∈ fieldGraph f)
    {C : Space × Space → Prop} (hc : IsClosed {v | C v})
    (hp : ∀ p, C (embed p,embed (field f*p))) : C (x,y) := by
  refine closure_minimal (s:=(coreGraph f : Set (Space × Space))) ?_ hc h
  rintro _ ⟨p,rfl⟩
  exact hp p

theorem graph_test (f : R) {x y : Space} (h : (x,y) ∈ fieldGraph f) (p : P) :
    ⟪y,embed p⟫_ℂ = ⟪x,embed (field f*p)⟫_ℂ :=
  graph_induction f x y h (C:=fun v => ⟪v.2,embed p⟫_ℂ = ⟪v.1,embed (field f*p)⟫_ℂ)
    (isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const))
    (fun q => symmetric_field f q p)

theorem shifted_bound (f : R) (p : P) : ‖embed p‖ ≤ ‖shifted f Complex.I p‖ := by
  have he : (⟪embed (field f*p),embed p⟫_ℂ).im = 0 := by
    rw [← Complex.conj_eq_iff_im,inner_conj_symm,symmetric_field]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [shifted_apply,norm_sub_sq (𝕜:=ℂ),inner_smul_right,norm_smul,Complex.norm_I,one_mul]
  have h : RCLike.re (Complex.I * ⟪embed (field f*p),embed p⟫_ℂ) = 0 := by
    change (Complex.I * ⟪embed (field f*p),embed p⟫_ℂ).re = 0
    simp [Complex.mul_re,he]
  rw [h]
  nlinarith [sq_nonneg ‖embed (field f*p)‖]

private theorem inverse_exists (f : R) :
    ∃ T : Space →L[ℂ] Space, ∀ p, T (shifted f Complex.I p) = embed p := by
  let A := shifted f Complex.I
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have h := shifted_bound f p
    change A p = 0 at hp
    change ‖embed p‖ ≤ ‖A p‖ at h
    rw [hp,norm_zero,norm_le_zero_iff] at h
    exact embed_injective (h.trans (map_zero embed).symm)
  let K := LinearMap.range A
  let e := LinearEquiv.ofInjective A hi
  let S : K →L[ℂ] Space := (embed.comp e.symm.toLinearMap).mkContinuous 1 (by
    intro x
    obtain ⟨p,rfl⟩ := e.surjective x
    change ‖embed (e.symm (e p))‖ ≤ 1*‖A p‖
    rw [LinearEquiv.symm_apply_apply,one_mul]
    exact shifted_bound f p)
  have hd : DenseRange K.subtypeL := by
    intro w
    apply closure_mono _ (shifted_dense f (z:=Complex.I) (by simp) w)
    rintro _ ⟨p,rfl⟩
    exact ⟨e p,rfl⟩
  refine ⟨S.extend K.subtypeL hd K.subtypeₗᵢ.isometry.isUniformInducing, fun p => ?_⟩
  change S.extend _ _ _ (K.subtypeL (e p)) = _
  rw [ContinuousLinearMap.extend_eq]
  change embed (e.symm (e p)) = _
  rw [LinearEquiv.symm_apply_apply]

theorem graph_resolvent (f : R) :
    ∃ T : Space →L[ℂ] Space, ∀ v, (T v,v+Complex.I • T v) ∈ fieldGraph f := by
  obtain ⟨T,hT⟩ := inverse_exists f
  refine ⟨T,fun v => ?_⟩
  refine (shifted_dense f (z:=Complex.I) (by simp)).induction_on v
    (p:=fun w => (T w,w+Complex.I • T w) ∈ fieldGraph f)
    ((coreGraph f).isClosed_topologicalClosure.preimage
      (T.continuous.prodMk (continuous_id.add (continuous_const.smul T.continuous)))) ?_
  intro p
  rw [hT,shifted_apply,sub_add_cancel]
  exact graph_core _ _

theorem graph_iff (f : R) (x y : Space) :
    (x,y) ∈ fieldGraph f ↔ ∀ p, ⟪y,embed p⟫_ℂ = ⟪x,embed (field f*p)⟫_ℂ := by
  refine ⟨graph_test f,fun h => ?_⟩
  obtain ⟨T,hT⟩ := graph_resolvent f
  let v := y - Complex.I • x
  have ht := hT v
  have hy : y - (v + Complex.I • T v) = Complex.I • (x - T v) := by
    rw [smul_sub]
    unfold v
    abel
  have hx : x - T v = 0 := by
    refine no_defect (f:=f) (z:=-Complex.I) (by simp) ?_
    intro p
    rw [inner_sub_left,← h p,← graph_test f ht p,← inner_sub_left,hy,inner_smul_left,Complex.conj_I]
  rw [hx,smul_zero] at hy
  exact (sub_eq_zero.mp hx).symm ▸ (sub_eq_zero.mp hy).symm ▸ ht

theorem graph_unique (f : R) {x y w : Space} (hy : (x,y) ∈ fieldGraph f)
    (hw : (x,w) ∈ fieldGraph f) : y = w := by
  apply test_ext
  intro p
  rw [← inner_conj_symm,← inner_conj_symm (embed p) w,graph_test f hy,graph_test f hw]

theorem graph_selfadjoint (f : R) (x y : Space) :
    (x,y) ∈ fieldGraph f ↔
      ∀ a b, (a,b) ∈ fieldGraph f → ⟪y,a⟫_ℂ = ⟪x,b⟫_ℂ := by
  refine ⟨fun h a b hab => ?_,fun h => (graph_iff f x y).mpr (fun p => h _ _ (graph_core f p))⟩
  exact graph_induction f a b hab (C:=fun v => ⟪y,v.1⟫_ℂ = ⟪x,v.2⟫_ℂ)
    (isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd))
    (graph_test f h)

#print axioms graph_resolvent
#print axioms graph_iff
#print axioms graph_unique
#print axioms graph_selfadjoint
end ADM.Quantum.HalfFock
