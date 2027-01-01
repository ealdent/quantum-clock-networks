import SliceLaunchMixedBase

/-! # Antisymmetrizing lapses while retaining the order of the two frames -/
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

theorem same_order_change (he : ContDiffAt ℝ ∞ A x)
    (hf : jet A x ∈ f.dom) (hg : jet A x ∈ g.dom)
    (hn : DifferentiableAt ℝ N x) (hm : DifferentiableAt ℝ M x) :
    changeAlong (deform f N 0) (deform g M 0) A x -
      changeAlong (deform f M 0) (deform g N 0) A x =
      (jet A x).2 (cross f g (jet A x) (N x • fderiv ℝ M x - M x • fderiv ℝ N x)) := by
  rw [mixed_normal_change he hf hg N hm,mixed_normal_change he hf hg M hn,
    smul_add,smul_add,smul_comm (N x) (M x),add_sub_add_left_eq_sub]
  simp only [cross,map_sub,map_smul,smul_sub]
  rw [smul_comm (N x),smul_comm (M x)]

variable {ι : Type*} [Fintype ι] (F : ι → Frame) (i₀ i j : ι) (h : ℝ)

/-- The outer index i and inner index j are unchanged. The first argument
of cross is the frame whose normal is being differentiated, namely j. -/
theorem mixed_pair (hg : Good (chart F i₀) S A) (hx : x ∈ S)
    (hn : Regular S ℝ N) (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (((branch F i₀ E i h hn (regular_zero S) * branch F i₀ E j h hm (regular_zero S) -
       branch F i₀ E i h hm (regular_zero S) * branch F i₀ E j h hn (regular_zero S))
       (probe (chart F i₀) A hx m ψ)).val A) =
      (h:ℂ)^2 • (m ((jet A x).2 (cross (F j) (F i) (jet A x)
        (N x • fderiv ℝ M x - M x • fderiv ℝ N x))) • ψ) := by
  rw [LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,branch,branch,branch,branch,
    ordered_probe _ _ _ hg,ordered_probe _ _ _ hg,neg_sub_neg,← smul_sub,← sub_smul,← map_sub,
    same_order_change (hg.regular.smoothAt hx) (hg.mem hx j) (hg.mem hx i)
      ((hn.smoothAt hx).differentiableAt (by simp))
      ((hm.smoothAt hx).differentiableAt (by simp))]

theorem mixed_probe (hg : Good (chart F i₀) S A) (hx : x ∈ S)
    (hm : Regular S ℝ M) (m : V →L[ℝ] ℝ) (ψ : E) :
    (((branch F i₀ E i h (regular_one S) (regular_zero S) *
       branch F i₀ E j h hm (regular_zero S) -
       branch F i₀ E i h hm (regular_zero S) *
       branch F i₀ E j h (regular_one S) (regular_zero S))
       (probe (chart F i₀) A hx m ψ)).val A) =
      (h:ℂ)^2 • (m ((jet A x).2 (cross (F j) (F i) (jet A x) (fderiv ℝ M x))) • ψ) := by
  rw [mixed_pair F i₀ i j h hg hx (regular_one S) hm m ψ]
  have he : fderiv ℝ (1 : X → ℝ) x = 0 := fderiv_const_apply (1:ℝ)
  rw [he,Pi.one_apply,one_smul,smul_zero,sub_zero]

#print axioms mixed_pair
#print axioms mixed_probe
end ADM.Slice.Multi
