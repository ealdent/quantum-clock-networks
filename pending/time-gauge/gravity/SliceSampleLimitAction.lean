import SliceSampleGen
import SliceSampling

/-! # Direct mesh limits of genuine off-shell constraint actions -/
noncomputable section
namespace ADM.Slice.Sample
open MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1500000

variable {b : Direct.Bundle} {S : Finset X} {T : ℝ → Surface → ℂ}
  {N M : X → ℝ} {B C : X → X}
  (ht : Direct.Symbolic b S T) (ψ : Shift.H)

/-- On an elementary section the continuum action also changes only the
symbolic factor. This is an equality in the descended representation. -/
theorem gen_tensor (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B) :
    Direct.gen b h hn hb ((Direct.bundleCore b S).rep ⟨ht.tensor ψ,ht.in_core ψ⟩) =
      (Direct.bundleCore b S).rep
        ⟨((ht.delta hn hb).scale (-Complex.I * (h:ℂ))).tensor ψ,
          ((ht.delta hn hb).scale (-Complex.I * (h:ℂ))).in_core ψ⟩ := by
  rw [Direct.gen,Direct.Core.act_rep]
  apply congrArg (Direct.bundleCore b S).rep
  refine Subtype.ext (funext fun t => ?_)
  change Direct.field b h hn hb t (ht.tensor ψ t) =
    ((ht.delta hn hb).scale (-Complex.I * (h:ℂ))).tensor ψ t
  rw [Direct.Symbolic.tensor,map_smul]
  rfl

variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, MeasurableSpace (ι n)]
  [∀ n, MeasurableSingletonClass (ι n)] (tag : ∀ n, ℝ → ι n) (hm : ∀ n, Measurable (tag n))
  (r : ∀ n, ι n → ℝ)
  (hc : ∀ η, Tendsto (fun n => b.p (r n (tag n η))) atTop (𝓝 (b.p η)))
  (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
  (hn' : Regular S ℝ M) (hb' : Regular S X C) (A : Surface)

include hc

theorem gen_limit :
    Tendsto (fun n => (gen b (Cell.proj (tag n) (hm n)) (r n) h hn hb
      (atom ht ψ (tag n) (hm n) (r n))).val A) atTop
      (𝓝 ((Direct.gen b h hn hb ((Direct.bundleCore b S).rep ⟨ht.tensor ψ,ht.in_core ψ⟩)).val A)) := by
  simp only [gen_atom,gen_tensor]
  exact atom_limit _ ψ tag hm r hc A

/-- An ordered product is evaluated on the same sample in both steps. No
boundedness assumption on the generators is used to pass to the limit. -/
theorem gen_mul_limit :
    Tendsto (fun n => ((gen b (Cell.proj (tag n) (hm n)) (r n) h hn hb *
      gen b (Cell.proj (tag n) (hm n)) (r n) h hn' hb')
      (atom ht ψ (tag n) (hm n) (r n))).val A) atTop
      (𝓝 (((Direct.gen b h hn hb * Direct.gen b h hn' hb')
        ((Direct.bundleCore b S).rep ⟨ht.tensor ψ,ht.in_core ψ⟩)).val A)) := by
  simp only [Module.End.mul_apply,gen_atom,gen_tensor]
  exact atom_limit _ ψ tag hm r hc A

/-- Convergence of the independently sampled, metric-dependent raised
deformation follows from exact closure at both ends. -/
theorem raised_limit :
    Tendsto (fun n => (raised b (Cell.proj (tag n) (hm n)) (r n) h hn hb hn' hb'
      (atom ht ψ (tag n) (hm n) (r n))).val A) atTop
      (𝓝 ((Direct.raised b h hn hb hn' hb'
        ((Direct.bundleCore b S).rep ⟨ht.tensor ψ,ht.in_core ψ⟩)).val A)) := by
  simp only [← proj_hypersurface,← Direct.hypersurface,LinearMap.sub_apply,
    Submodule.coe_sub,Pi.sub_apply]
  exact (gen_mul_limit ht ψ tag hm r hc h hn hb hn' hb' A).sub
    (gen_mul_limit ht ψ tag hm r hc h hn' hb' hn hb A)

#print axioms gen_tensor
#print axioms gen_limit
#print axioms gen_mul_limit
#print axioms raised_limit
end ADM.Slice.Sample
