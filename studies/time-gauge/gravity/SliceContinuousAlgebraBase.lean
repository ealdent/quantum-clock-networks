import SliceContinuousMeter
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # The closed real algebra of sharp continuous readings -/
noncomputable section
namespace ADM.Slice.ContinuousMeter.Readout
open Pair Filter
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {Ω E : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (D : Readout Ω E)

/-- Sharp readings preserve products with every continuous real test, including
tests for which the readout itself need not preserve squares. -/
def sharp : Subalgebra ℝ C(Ω,ℝ) where
  carrier := {f | ∀ g : C(Ω,ℝ), D.avg (f*g) = D.avg f * D.avg g}
  add_mem' := by
    intro f g hf hg p
    rw [add_mul,map_add,hf p,hg p,map_add,add_mul]
  mul_mem' := by
    intro f g hf hg p
    rw [mul_assoc,hf,hg,hf,mul_assoc]
  algebraMap_mem' := by
    intro r p
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
      map_smul,D.one,smul_mul_assoc,one_mul]

theorem mem_sharp {f : C(Ω,ℝ)} :
    f ∈ D.sharp ↔ ∀ g : C(Ω,ℝ), D.avg (f*g) = D.avg f * D.avg g := Iff.rfl

/-- Equality for the single square already suffices. -/
theorem mem_sharp_iff {f : C(Ω,ℝ)} :
    f ∈ D.sharp ↔ D.avg (f*f) = D.avg f * D.avg f :=
  ⟨fun hf => D.mem_sharp.mp hf f,fun hf => D.mem_sharp.mpr (D.multiplicative hf)⟩

theorem sharp_const (r : ℝ) : ContinuousMap.const Ω r ∈ D.sharp := by
  have he : ContinuousMap.const Ω r = algebraMap ℝ C(Ω,ℝ) r := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
  rw [he]
  exact D.sharp.algebraMap_mem r

theorem sharp_closed : IsClosed (D.sharp : Set C(Ω,ℝ)) := by
  have he : (D.sharp : Set C(Ω,ℝ)) = {f | D.avg (f*f) = D.avg f * D.avg f} :=
    Set.ext fun _ => D.mem_sharp_iff
  rw [he]
  exact isClosed_eq (D.avg.continuous.comp (continuous_id.mul continuous_id))
    (D.avg.continuous.mul D.avg.continuous)

theorem sharp_limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : C(Ω,ℝ)} {u : ι → C(Ω,ℝ)}
    (hu : ∀ᶠ i in l, u i ∈ D.sharp) (hc : TendstoUniformly (fun i => ⇑(u i)) f l) :
    f ∈ D.sharp :=
  D.sharp_closed.mem_of_tendsto (ContinuousMap.tendsto_iff_tendstoUniformly.mpr hc) hu

/-- Stone–Weierstrass promotes separation by sharp readings to multiplicativity
on all real continuous functions of the compact parameter. -/
theorem sharp_eq_top (hs : D.sharp.SeparatesPoints) : D.sharp = ⊤ := by
  have he : D.sharp.topologicalClosure = D.sharp := SetLike.ext' D.sharp_closed.closure_eq
  exact he.symm.trans
    (ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints D.sharp hs)

theorem sharp_of_separates (hs : ∀ x y : Ω, x ≠ y →
    ∃ f : C(Ω,ℝ), f ∈ D.sharp ∧ f x ≠ f y) : D.sharp = ⊤ := by
  apply D.sharp_eq_top
  intro x y hxy
  obtain ⟨f,hf,hne⟩ := hs x y hxy
  exact ⟨_,⟨f,hf,rfl⟩,hne⟩

theorem avg_mul (hs : D.sharp = ⊤) (f g : C(Ω,ℝ)) :
    D.avg (f*g) = D.avg f * D.avg g :=
  D.mem_sharp.mp (show f ∈ D.sharp by rw [hs]; exact Algebra.mem_top) g

theorem avg_commute (hs : D.sharp = ⊤) (f g : C(Ω,ℝ)) :
    Commute (D.avg f) (D.avg g) :=
  D.commute (D.avg_mul hs f f) g

/-- The readout becomes a real unital representation. Its values are
self-adjoint by the original readout assumption. -/
def representation (hs : D.sharp = ⊤) : C(Ω,ℝ) →ₐ[ℝ] Op E :=
  AlgHom.ofLinearMap D.avg.toLinearMap D.one (D.avg_mul hs)

@[simp] theorem representation_apply (hs : D.sharp = ⊤) (f : C(Ω,ℝ)) :
    D.representation hs f = D.avg f := rfl

#print axioms mem_sharp_iff
#print axioms sharp_const
#print axioms sharp_closed
#print axioms sharp_limit
#print axioms sharp_eq_top
#print axioms sharp_of_separates
#print axioms avg_commute
#print axioms representation

end ADM.Slice.ContinuousMeter.Readout
