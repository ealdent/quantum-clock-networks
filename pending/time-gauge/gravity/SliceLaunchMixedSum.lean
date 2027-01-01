import SliceLaunchMixedOrder

/-! # Ordered double sum for arbitrary bounded fiber coefficients -/
noncomputable section
namespace ADM.Slice.Multi
open Filter Pair Sample Deformation
open Sample.Binary (probe cross mixed_normal)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Finset X} {x : X} {A : Surface} {N M : X → ℝ}
  {f g : Frame} {U W : Surface → Surface}

variable {ι : Type*} [Fintype ι] (F : ι → Frame) (i₀ : ι) (P : ι → Op E) (h : ℝ)

/-- No symmetry, normalization, positivity or commutativity is assumed
for these fiber operators. In particular their order may not be swapped. -/
theorem gen_mixed_pair (hg : Good (chart F i₀) S A) (hx : x ∈ S)
    (hn : Regular S ℝ N) (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (((gen F i₀ P h hn (regular_zero S) * gen F i₀ P h hm (regular_zero S) -
       gen F i₀ P h hm (regular_zero S) * gen F i₀ P h hn (regular_zero S))
       (probe (chart F i₀) A hx m ψ)).val A) =
      (h:ℂ)^2 • ∑ i, ∑ j, (m ((jet A x).2 (cross (F j) (F i) (jet A x)
        (N x • fderiv ℝ M x - M x • fderiv ℝ N x))):ℂ) • ((P i * P j) ψ) := by
  rw [LinearMap.sub_apply,gen_mul_apply,gen_mul_apply]
  simp only [Submodule.coe_sub,Submodule.coe_sum,Pi.sub_apply,Finset.sum_apply,
    post_apply,← Finset.sum_sub_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he := mixed_pair F i₀ i j h hg hx hn hm m ψ
  simp only [LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,Module.End.mul_apply] at he
  rw [← map_sub,he,← Complex.coe_smul,map_smul,map_smul]

/-- On the proposed geometric right hand side the single frame supplies
both the metric and the raising operation. -/
theorem raised_pair (hg : Good (chart F i₀) S A) (hx : x ∈ S)
    (hn : Regular S ℝ N) (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (raised F i₀ P h hn (regular_zero S) hm (regular_zero S)
       (probe (chart F i₀) A hx m ψ)).val A =
      (h:ℂ)^2 • ∑ i, (m ((jet A x).2 ((F i).up (jet A x)
        (N x • fderiv ℝ M x - M x • fderiv ℝ N x))):ℂ) • P i ψ := by
  rw [← diagonal_bracket,diagonal,diagonal,LinearMap.sub_apply,
    LinearMap.sum_apply,LinearMap.sum_apply]
  simp only [Submodule.coe_sub,Submodule.coe_sum,Pi.sub_apply,Finset.sum_apply,
    Module.End.mul_apply,post_apply,← Finset.sum_sub_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := mixed_pair F i₀ i i h hg hx hn hm m ψ
  simp only [LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,Module.End.mul_apply] at he
  rw [← map_sub,he,cross,(F i).unit _ (hg.mem hx i),neg_neg,one_smul,
    ← Complex.coe_smul,map_smul,map_smul]

theorem gen_mixed_probe (hg : Good (chart F i₀) S A) (hx : x ∈ S)
    (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (((gen F i₀ P h (regular_one S) (regular_zero S) * gen F i₀ P h hm (regular_zero S) -
       gen F i₀ P h hm (regular_zero S) * gen F i₀ P h (regular_one S) (regular_zero S))
       (probe (chart F i₀) A hx m ψ)).val A) =
      (h:ℂ)^2 • ∑ i, ∑ j, (m ((jet A x).2
        (cross (F j) (F i) (jet A x) (fderiv ℝ M x))):ℂ) • ((P i * P j) ψ) := by
  rw [gen_mixed_pair F i₀ P h hg hx (regular_one S) hm m ψ]
  have he : fderiv ℝ (1 : X → ℝ) x = 0 := fderiv_const_apply (1:ℝ)
  simp only [he,Pi.one_apply,one_smul,smul_zero,sub_zero]

theorem raised_probe (hg : Good (chart F i₀) S A) (hx : x ∈ S)
    (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (raised F i₀ P h (regular_one S) (regular_zero S) hm (regular_zero S)
       (probe (chart F i₀) A hx m ψ)).val A =
      (h:ℂ)^2 • ∑ i, (m ((jet A x).2
        ((F i).up (jet A x) (fderiv ℝ M x))):ℂ) • P i ψ := by
  rw [raised_pair F i₀ P h hg hx (regular_one S) hm m ψ]
  have he : fderiv ℝ (1 : X → ℝ) x = 0 := fderiv_const_apply (1:ℝ)
  simp only [he,Pi.one_apply,one_smul,smul_zero,sub_zero]

#print axioms gen_mixed_probe
#print axioms raised_probe
end ADM.Slice.Multi
