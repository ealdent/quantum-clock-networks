import LieCompressGroups
import LieCompressSections

/-! # Comparing finite matrices with a strongly continuous orbit -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

open scoped InnerProductSpace Matrix.Norms.L2Operator Topology
open Filter
open ContinuousLinearMap (adjoint adjoint_inner_right adjoint_inner_left)
open NormedSpace (exp)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {I : Type} [Fintype I] [DecidableEq I] {ι : Type}


variable {U : ℝ → Op X} {A : Op X}

theorem evolve_inverse (A : Op X) (t : ℝ) :
    evolve A (-t) * evolve A t = 1 := by
  rw [real_evolve,real_evolve,neg_smul,← NormedSpace.exp_add_of_commute
    (Commute.refl _).neg_left,neg_add_cancel,NormedSpace.exp_zero]

private theorem product_deriv {y z : X} {t : ℝ}
    (hd : HasDerivAt (fun s => U s y) (U t z) t) (A : Op X) :
    HasDerivAt (fun s => evolve A (-s) (U s y))
      (evolve A (-t) (U t z - Complex.I • A (U t y))) t := by
  have he : HasDerivAt (fun s => evolve A (-s))
      (-(evolve A (-t) * (Complex.I • A))) t := by
    simp_rw [real_evolve]
    simpa only [Function.comp_def,Pi.neg_apply,neg_smul,one_smul] using
      (hasDerivAt_exp_smul_const (Complex.I • A) (-t)).scomp t (hasDerivAt_id' t).neg
  let L := ContinuousLinearMap.restrictScalarsL ℂ X X ℝ ℝ
  have hh := (L.hasFDerivAt.comp_hasDerivAt t he).clm_apply hd
  change HasDerivAt _ ((-(evolve A (-t) * (Complex.I • A))) (U t y) +
    evolve A (-t) (U t z)) t at hh
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,add_comm,← sub_eq_add_neg,← map_sub] at hh
  exact hh

theorem UnitaryGroup.comparison (h : UnitaryGroup U) (hA : IsSelfAdjoint A)
    {y z : X} (hd : ∀ t, HasDerivAt (fun s => U s y) (U t z) t)
    {T δ : ℝ} (hδ : ∀ t ∈ Set.Icc (-T) T, ‖U t z - Complex.I • A (U t y)‖ ≤ δ)
    (t : ℝ) (ht : |t| ≤ T) : ‖evolve A t y - U t y‖ ≤ δ*|t| := by
  have hT := (abs_nonneg t).trans ht
  let f := fun s => evolve A (-s) (U s y)
  let g := fun s => evolve A (-s) (U s z - Complex.I • A (U s y))
  have hf (s) : HasDerivAt f (g s) s := product_deriv (hd s) A
  have hg (s) (hs : s ∈ Set.Icc (-T) T) : ‖g s‖ ≤ δ := by
    rw [show g s = _ from rfl,unitary_norm (evolve_unitary hA _)]
    exact hδ s hs
  have hzero : (0:ℝ) ∈ Set.Icc (-T) T := ⟨by linarith,hT⟩
  have hm := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hf r).hasDerivWithinAt) hg hzero (show t ∈ Set.Icc (-T) T from abs_le.mp ht)
  have hz : f 0 = y := by simp [f,h.zero,evolve,NormedSpace.exp_zero]
  rw [hz,sub_zero,Real.norm_eq_abs,norm_sub_rev] at hm
  rw [← unitary_norm (evolve_unitary hA (-t)),map_sub,← ContinuousLinearMap.mul_apply,
    evolve_inverse,ContinuousLinearMap.one_apply]
  exact hm

/-- Pointwise convergence of uniformly bounded finite sections is uniform on
a compact subset. Here this will be a single compact segment of an orbit. -/
theorem finitePart_compact (b : HilbertBasis ℕ ℂ X) (A : Op X) {K : Set X}
    (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖place b (first n) (finitePart b n A) x - A x‖ < δ := by
  let r := δ / (4*(‖A‖+1))
  have hr : 0 < r := by unfold r; positivity
  have hd : 4*(‖A‖+1)*r = δ := mul_div_cancel₀ _ (by positivity)
  obtain ⟨s,_,hs,hc⟩ := hK.finite_cover_balls hr
  have he : ∀ᶠ n in atTop, ∀ y ∈ s,
      ‖place b (first n) (finitePart b n A) y - A y‖ < δ/2 := by
    refine (eventually_all_finite hs).mpr fun y _ => ?_
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (finitePart_limit b A y)
      (δ/2) (by positivity)
  filter_upwards [he] with n hn x hx
  obtain ⟨y,hy,hs⟩ := Set.mem_iUnion₂.mp (hc hx)
  rw [Metric.mem_ball,dist_eq_norm] at hs
  let B := place b (first n) (finitePart b n A)
  have ha : ‖B x-B y‖ ≤ ‖A‖*r := by
    rw [← map_sub]
    exact (finitePart_bound b n A _).trans
      (mul_le_mul_of_nonneg_left hs.le (norm_nonneg _))
  have hb : ‖A y-A x‖ ≤ ‖A‖*r := by
    rw [norm_sub_rev,← map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs.le (norm_nonneg _))
  change ‖B x - A x‖ < δ
  have hmid : ‖B y-A y‖ < δ/2 := hn y hy
  linarith only [ha,hb,hmid,hr,hd,norm_sub_le_norm_sub_add_norm_sub (B x) (B y) (A x),
    norm_sub_le_norm_sub_add_norm_sub (B y) (A y) (A x)]

#print axioms evolve_inverse
#print axioms UnitaryGroup.comparison
#print axioms finitePart_compact
end ADM.Quantum.LieCompress
