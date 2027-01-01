import GowdySpectrumDiscrete
import Mathlib.Analysis.Normed.Operator.Compact

/-!
# Compact resolvent

For an eigenfamily with finite spectral windows the inverse is uniformly
approximated by finite-rank maps. No assumption on the growth rate of
the degeneracies is needed.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*}


namespace Coordinates
variable (b : HilbertBasis ι ℂ E) (R : E →L[ℂ] E)

def cut (s : Finset ι) : E →L[ℂ] E :=
  ∑ i ∈ s, ((innerSL ℂ (b i)).comp R).smulRight (b i)

theorem compact_cut (s : Finset ι) : IsCompactOperator (cut b R s) := by
  classical
  have hc : IsCompactOperator (id : ℂ → ℂ) :=
    ⟨Metric.closedBall 0 1,isCompact_closedBall _ _,Metric.closedBall_mem_nhds _ one_pos⟩
  induction s using Finset.induction_on with
  | empty => rw [cut,Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [cut,Finset.sum_insert hi]
    have e := (hc.comp_clm ((innerSL ℂ (b i)).comp R)).continuous_comp
      (g := fun z : ℂ => z • b i) (by fun_prop)
    exact e.add ih

theorem cut_apply [DecidableEq ι] (s : Finset ι) (i : ι) (x : E) :
    ⟪b i,cut b R s x⟫_ℂ = if i ∈ s then ⟪b i,R x⟫_ℂ else 0 := by
  simp only [cut,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply,inner_sum,inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq]
  rfl

theorem cutoff_bound (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i ∉ s, ∀ x, ‖⟪b i,R x⟫_ℂ‖ ≤ ε * ‖⟪b i,x⟫_ℂ‖) :
    ‖R-cut b R s‖ ≤ ε := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro x
  apply bound b hε
  intro i
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,cut_apply]
  split
  · rw [sub_self,norm_zero]
    exact mul_nonneg hε (norm_nonneg _)
  · next hn => rw [sub_zero]; exact he _ hn _

end Coordinates
namespace Diagonal

variable {T : LinearPMap ℂ E E} {b : HilbertBasis ι ℂ E} {eig : ι → ℝ}
  (h : Diagonal T b eig)
include h

theorem resolvent_cut (z : ℂ) {R : E →L[ℂ] E}
    (hr : ∀ x y : E, (x,y) ∈ T.graph ↔ R (y-z • x) = x)
    (s : Finset ι) {ε : ℝ} (hε : 0 < ε) (hs : ∀ i ∉ s, ‖z‖+ε⁻¹ ≤ |eig i|) :
    ‖R-Coordinates.cut b R s‖ ≤ ε := by
  apply Coordinates.cutoff_bound b R s hε.le
  intro i hi x
  have hg : (R x,x+z • R x) ∈ T.graph := (hr _ _).mpr (by rw [add_sub_cancel_right])
  have he := (h.graph _ _).mp hg i
  rw [inner_add_right,inner_smul_right] at he
  have ec : ((eig i:ℂ)-z) * ⟪b i,R x⟫_ℂ = ⟪b i,x⟫_ℂ := by linear_combination -he
  have hm : ε⁻¹ ≤ ‖(eig i:ℂ)-z‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [hs i hi]
  rw [←ec,norm_mul,←mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _)
    (by simpa only [mul_inv_cancel₀ hε.ne'] using mul_le_mul_of_nonneg_left hm hε.le)

theorem compact_resolvent [CompleteSpace E] (hf : ∀ B : ℝ, {i | |eig i| ≤ B}.Finite)
    (z : ℂ) {R : E →L[ℂ] E}
    (hr : ∀ x y : E, (x,y) ∈ T.graph ↔ R (y-z • x) = x) : IsCompactOperator R := by
  classical
  change R ∈ {f : E →L[ℂ] E | IsCompactOperator f}
  apply isClosed_setOf_isCompactOperator.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  let s := (hf (‖z‖+(ε/2)⁻¹)).toFinset
  refine ⟨_,Coordinates.compact_cut b R s,?_⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply h.resolvent_cut z hr s (half_pos hε)
  intro i hi
  exact le_of_not_ge (fun e => hi ((Set.Finite.mem_toFinset _).mpr e))

theorem compact_alternative [CompleteSpace E] (hf : ∀ B : ℝ, {i | |eig i| ≤ B}.Finite)
    (z : ℂ) : (∃ R : E →L[ℂ] E, IsCompactOperator R ∧
      ∀ x y : E, (x,y) ∈ T.graph ↔ R (y-z • x) = x) ↔ ¬ IsEigenvalue T z := by
  constructor
  · rintro ⟨R,_,he⟩
    exact InResolvent.not_eigen ⟨R,he⟩
  · intro e
    have hr : InResolvent T z := Classical.byContradiction fun hn => e ((h.spectrum hf z).mp hn)
    obtain ⟨R,hR⟩ := hr
    exact ⟨R,h.compact_resolvent hf z hR,hR⟩

#print axioms resolvent_cut
#print axioms compact_resolvent
#print axioms compact_alternative
end Diagonal
end ADM.Gowdy.Operator.Spectrum
