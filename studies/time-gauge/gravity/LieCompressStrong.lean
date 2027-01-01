import LieCompressDiagonal

/-! # Strong convergence of bounded sections and their exponentials -/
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

omit [CompleteSpace X] [InnerProductSpace ℂ X] in
/-- A summable majorant and entrywise decay imply decay of the sum.
Working with the difference series only requires one tail bound. -/
private theorem sum_decay {C : ℕ → ℝ} (hC : Summable C)
    {g : ℕ → X} {f : ℕ → ℕ → X} (hs : ∀ n, HasSum (f n) (g n))
    (hm : ∀ n k, ‖f n k‖ ≤ C k) (h : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let L := ∑' k, C k
  obtain ⟨S,hS⟩ := (Metric.tendsto_nhds.mp hC.hasSum (δ/2) (half_pos hδ)).exists
  have hl : L - ∑ k ∈ S, C k < δ/2 := by
    rw [dist_comm,Real.dist_eq] at hS
    exact (le_abs_self _).trans_lt hS
  have ht (n : ℕ) : ‖g n - ∑ k ∈ S, f n k‖ ≤ L - ∑ k ∈ S, C k := by
    refine le_of_tendsto_of_tendsto (((hs n).sub_const (∑ k ∈ S, f n k)).norm)
      (hC.hasSum.sub_const (∑ k ∈ S, C k)) ?_
    filter_upwards [eventually_ge_atTop S] with T hT
    rw [← Finset.sum_sdiff_eq_sub hT,← Finset.sum_sdiff_eq_sub hT]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hm n k)
  have hp : Tendsto (fun n => ∑ k ∈ S, f n k) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finset_sum S (fun k _ => h k))
  filter_upwards [Metric.tendsto_nhds.mp hp (δ/2) (half_pos hδ)] with n hn
  rw [dist_zero_right] at hn ⊢
  linarith only [hn,ht n,hl,norm_le_norm_sub_add (g n) (∑ k ∈ S, f n k)]

omit [CompleteSpace X] in
theorem varying {U : ℕ → Op X} {A : Op X} {C : ℝ}
    (hu : ∀ n (x : X), ‖U n x‖ ≤ C*‖x‖)
    (h : ∀ x : X, Tendsto (fun n => U n x) atTop (𝓝 (A x))) {x : ℕ → X} {y : X}
    (hx : Tendsto x atTop (𝓝 y)) : Tendsto (fun n => U n (x n)) atTop (𝓝 (A y)) := by
  apply (h y).congr_dist
  have ht := ((tendsto_const_nhds (x:=y)).sub hx).norm.const_mul C
  rw [sub_self,norm_zero,mul_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
  rw [dist_eq_norm,← map_sub]
  exact hu n _

theorem strong_exp {U : ℕ → Op X} {A : Op X} {C : ℝ} (hc : 0 ≤ C)
    (hu : ∀ n (x : X), ‖U n x‖ ≤ C*‖x‖)
    (h : ∀ x : X, Tendsto (fun n => U n x) atTop (𝓝 (A x))) (x : X) :
    Tendsto (fun n => exp ℂ (U n) x) atTop (𝓝 (exp ℂ A x)) := by
  have hp (k : ℕ) : Tendsto (fun n => ((U n)^k) x) atTop (𝓝 ((A^k) x)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ',ContinuousLinearMap.mul_apply]
      exact varying hu h ih
  have hb (n k : ℕ) : ‖((U n)^k) x‖ ≤ C^k*‖x‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,mul_assoc]
      exact (hu n _).trans (mul_le_mul_of_nonneg_left ih hc)
  let a := fun k : ℕ => (k.factorial:ℂ)⁻¹
  let D := fun k => ‖a k • (C:ℂ)^k‖ * ‖x‖
  have hd : Summable D := (NormedSpace.norm_expSeries_summable' (𝕂:=ℂ) (C:ℂ)).mul_right _
  have hm (n k : ℕ) : ‖a k • ((U n)^k) x‖ ≤ D k := by
    unfold D
    rw [norm_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb n k) (norm_nonneg _)
  have ht (k : ℕ) := (hp k).const_smul (a k)
  have hl (k : ℕ) : ‖a k • (A^k) x‖ ≤ D k :=
    le_of_tendsto (ht k).norm (Eventually.of_forall fun n => hm n k)
  have hh := sum_decay (hd.add hd)
    (fun n => (exp_vector (U n) x).sub (exp_vector A x))
    (fun n k => (norm_sub_le _ _).trans (add_le_add (hm n k) (hl k)))
    (fun k => by simpa only [sub_self] using (ht k).sub_const (a k • (A^k) x))
  simpa only [sub_add_cancel,zero_add] using hh.add_const (exp ℂ A x)

#print axioms varying
#print axioms strong_exp
end ADM.Quantum.LieCompress
