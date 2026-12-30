import ModularTime.BackGram

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

theorem extend_relation {X V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (x : X → V) (y : X → W)
    (h : ∀ (s : Finset X) (a : s → ℝ),
      ∑ i : s, a i • x i = 0 → ∑ i : s, a i • y i = 0) :
    ∃ L : V →ₗ[ℝ] W, ∀ i, L (x i) = y i := by
  let u : X → V × W := fun i => (x i,y i)
  let M := span ℝ (range u)
  let f := (LinearMap.fst ℝ V W).comp M.subtype
  let g := (LinearMap.snd ℝ V W).comp M.subtype
  have inj : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (show z.val ∈ span ℝ (range u) from z.property)
    have he : (∑ i : c.support, c i • u i) = z.val := by
      exact (Finset.sum_attach c.support (fun i => c i • u i)).trans hc
    have ha := congrArg (LinearMap.fst ℝ V W) he
    have hb := congrArg (LinearMap.snd ℝ V W) he
    simp only [map_sum,map_smul,LinearMap.fst_apply,LinearMap.snd_apply,u] at ha hb
    change z.val.1 = 0 at hz
    apply Subtype.ext
    exact Prod.ext hz (hb.symm.trans (h _ (fun i => c i) (ha.trans hz)))
  obtain ⟨r,hr⟩ := f.exists_leftInverse_of_injective inj
  refine ⟨g.comp r,fun i => ?_⟩
  let z : M := ⟨u i,subset_span (mem_range_self _)⟩
  have h' : r (f z) = z := LinearMap.congr_fun hr z
  exact congrArg g h'

end ModularTime.ReturnTest

