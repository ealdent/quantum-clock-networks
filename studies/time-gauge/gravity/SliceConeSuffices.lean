import SliceLaunchPulse
import SliceMulti

/-! # Exact closure with repeated normal fields

Only a nonzero ordered product of weights requires its two normal fields
to agree on the shared patch. No comparison of the ambient metrics or
commutation of the weights is assumed.
-/
noncomputable section
namespace ADM.Slice.Cone
open Filter Pair Multi
open Sample (post post_apply)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

section Algebra

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : ι → Frame} {i j : ι} {P : ι → Op E}
  {S : Finset X} {N M : X → ℝ} {B C : X → X}

/-- Equality of normal fields on the common patch gives equality of the
generators, including at all surfaces outside the test patch. -/
theorem branch_of_normals (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (he : ∀ z ∈ common F, (F i).n z = (F j).n z) (i₀ : ι) (h : ℝ)
    (hn : Regular S ℝ N) (hb : Regular S X B) :
    branch F i₀ E i h hn hb = branch F i₀ E j h hn hb := by
  apply LinearMap.ext
  intro Ψ
  apply Subtype.ext
  funext A
  change (-Complex.I * (h:ℂ)) • delta (chart F i₀) S (deform (F i) N B) Ψ.val A =
    (-Complex.I * (h:ℂ)) • delta (chart F i₀) S (deform (F j) N B) Ψ.val A
  by_cases hg : Good (chart F i₀) S A
  · rw [delta_at hg, delta_at hg]
    apply congrArg (fun v : E => (-Complex.I * (h:ℂ)) • v)
    have hΨ : Test (chart F i₀) S Ψ.val := Ψ.property
    apply hΨ.germs hg ((point F i₀ i hn hb).regular hg) ((point F i₀ j hn hb).regular hg)
    intro x hx
    filter_upwards [hg x hx] with y hy
    simp only [deform, he (jet A y) hy.2]
  rw [delta_off hg, delta_off hg]

/-- Reduction works already on ordered products. The inner generator
can be replaced on each surviving term, leaving a right sum of weights. -/
theorem gen_mul_overlap (ht : ∑ i, P i = 1)
    (ho : ∀ i j, P i * P j ≠ 0 → ∀ z ∈ common F, (F i).n z = (F j).n z)
    (i₀ : ι) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    gen F i₀ P h hn hb * gen F i₀ P h hm hc =
      diagonal F i₀ P h hn hb hm hc := by
  apply LinearMap.ext
  intro Ψ
  rw [gen_mul_apply, diagonal, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let D := branch F i₀ E i h hn hb (branch F i₀ E i h hm hc Ψ)
  calc
    _ = ∑ j, post (chart F i₀) S (P i * P j) D := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hz : P i * P j = 0
      · rw [hz]
        apply Subtype.ext
        funext A
        rfl
      rw [← branch_of_normals E (ho i j hz) i₀ h hm hc]
    _ = _ := by
      apply Subtype.ext
      funext A
      simp only [Submodule.coe_sum, Finset.sum_apply, post_apply, Module.End.mul_apply,
        ← ContinuousLinearMap.sum_apply, ← Finset.mul_sum, ht, mul_one]
      rfl

end Algebra

/-- A partition of unity supported on matching normal fields is sufficient
for the full hypersurface-deformation algebra on the common domain. -/
theorem suffices_of_overlap {ι E : Type} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {F : ι → Frame} {P : ι → Op E} (ht : ∑ i, P i = 1)
    (ho : ∀ i j, P i * P j ≠ 0 → ∀ z ∈ Multi.common F, (F i).n z = (F j).n z)
    (i₀ : ι) (h : ℝ) : Ensemble.Exact F i₀ P h := by
  intro S N M B C hn hb hm hc
  dsimp only
  rw [gen_mul_overlap ht ho i₀ h hn hb hm hc,
    gen_mul_overlap ht ho i₀ h hm hc hn hb, diagonal_bracket]

#print axioms branch_of_normals
#print axioms gen_mul_overlap
#print axioms suffices_of_overlap
end ADM.Slice.Cone
