import LieCompressCanonical
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Topology

/-! # Uniformly trivial pulse orbits force nearby common null vectors -/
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


/-- The closed convex hull of all finite pulse outputs contains a vector
annihilated by every generator. The Hilbert-space minimum norm argument
does not require finite rank or a finite alphabet. -/
theorem fixed_vector {A : ι → Op X} (h : ∀ i, IsSelfAdjoint (A i)) (x : X) :
    ∃ y : X, (∀ i, A i y = 0) ∧
      ∀ δ : ℝ, (∀ a, ‖pulses A a x - x‖ ≤ δ) → ‖y-x‖ ≤ δ := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.rclikeToReal ℂ X
  let O := Set.range (fun a => pulses A a x)
  let K := closedConvexHull ℝ O
  have ho : O ⊆ K := subset_closedConvexHull
  have hc : Convex ℝ K := convex_closedConvexHull
  have hk : IsClosed K := isClosed_closedConvexHull
  have hn : K.Nonempty := ⟨x,ho ⟨[],rfl⟩⟩
  obtain ⟨y,hy,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn hk.isComplete hc (0:X)
  have hu (i : ι) (t : ℝ) : evolve (A i) t y = y := by
    let V := evolve (A i) t
    have hv : V y ∈ K := by
      have hsub : O ⊆ V ⁻¹' K := by
        rintro _ ⟨a,rfl⟩
        exact ho ⟨(i,t)::a,rfl⟩
      exact closedConvexHull_min hsub (hc.linear_preimage V.toLinearMap)
        (hk.preimage V.continuous) hy
    have he := (norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hmin (V y) hv
    rw [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at he
    have hn : ‖V y‖ = ‖y‖ := unitary_norm (evolve_unitary (h i) _) _
    have hs := norm_sub_sq_real y (V y)
    rw [hn] at hs
    have hz : ‖y - V y‖ = 0 := by nlinarith only [he,hs]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  refine ⟨y,?_,?_⟩
  · intro i
    have hd := evolve_deriv (A i) y 0
    simp_rw [hu i] at hd
    have hz := hd.unique (hasDerivAt_const (0:ℝ) y)
    exact (smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero
  intro δ hδ
  have hsub : O ⊆ Metric.closedBall x δ := by
    rintro _ ⟨a,rfl⟩
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact hδ a
  rw [← dist_eq_norm,← Metric.mem_closedBall]
  exact closedConvexHull_min hsub (convex_closedBall _ _) Metric.isClosed_closedBall hy

variable {b : HilbertBasis ℕ ℂ X} {T : Bracket ι → Mat ℕ} {R : ℕ → ι → Op X}

/-- There is a strongly convergent sequence with *every* joint generator
energy zero, even when fixed test vectors have large energies. -/
theorem Matches.recovery (h : Matches b T (fun _ _ => 0) R) (x : X) :
    ∃ y : ℕ → X, Tendsto y atTop (𝓝 x) ∧ ∀ n i, R n i (y n) = 0 := by
  choose y hy he using fun n => fixed_vector (h.hermitian n) x
  refine ⟨y,Metric.tendsto_nhds.mpr fun δ hδ => ?_,hy⟩
  filter_upwards [h.uniform x (δ/2) (by positivity)] with n hn
  rw [dist_eq_norm]
  refine (he n (δ/2) ?_).trans_lt (half_lt_self hδ)
  intro a
  simpa only [zero_pulses,ContinuousLinearMap.one_apply] using (hn a).le

/-- All nonconstant bracket vectors are orthogonal to joint null vectors. -/
theorem orthogonal_bracket {A : ι → Op X} (h : ∀ i, IsSelfAdjoint (A i))
    {y : X} (hy : ∀ i, A i y = 0) (q : Bracket ι) (x : X) :
    ⟪y,q.operator A x⟫_ℂ = 0 := by
  induction q generalizing x with
  | gen i =>
    rw [Bracket.operator,← adjoint_inner_left,(h i).adjoint_eq,hy,inner_zero_left]
  | comm p q hp hq =>
    rw [Bracket.operator,ContinuousLinearMap.sub_apply,inner_sub_right,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hp,hq,sub_zero]

/-- Every nonzero formal matrix coefficient then forces the corresponding
bracket vector norm to diverge. This includes generators in degree one. -/
theorem Matches.divergent (h : Matches b T (fun _ _ => 0) R)
    {q : Bracket ι} {i j : ℕ} (ht : T q i j ≠ 0) :
    Tendsto (fun n => ‖q.operator (R n) (b j)‖) atTop atTop := by
  obtain ⟨y,hy,hz⟩ := h.recovery (b i)
  refine tendsto_atTop.2 fun M => ?_
  have he : Tendsto (fun n => ‖b i - y n‖ * M) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=b i)).sub hy).norm.mul_const M
  filter_upwards [he.eventually (gt_mem_nhds (norm_pos_iff.mpr ht)),h.entries q i j]
    with n hn hq
  have hk := norm_inner_le_norm (𝕜:=ℂ) (b i-y n) (q.operator (R n) (b j))
  rw [inner_sub_left,hq,orthogonal_bracket (h.hermitian n) (hz n),sub_zero] at hk
  by_contra! hh
  exact (not_le_of_gt hn) (hk.trans (mul_le_mul_of_nonneg_left hh.le (norm_nonneg _)))

#print axioms fixed_vector
#print axioms Matches.recovery
#print axioms orthogonal_bracket
#print axioms Matches.divergent
end ADM.Quantum.LieCompress
