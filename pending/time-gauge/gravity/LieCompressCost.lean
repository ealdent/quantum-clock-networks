import LieCompressCanonical

/-! # Divergent ordered products hidden by the commutator limit -/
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

variable {A B : Op X} {x : X} {δ : ℝ}

theorem square_cost (hA : IsSelfAdjoint A) (hδ : 0 ≤ δ)
    (hu : ∀ t, ‖evolve A t x - x‖ ≤ δ) :
    ‖A x‖^2 ≤ δ*‖A (A x)‖ := by
  have h := range_pairing hA hδ hu (A x)
  have he : ⟪x,A (A x)⟫_ℂ = ⟪A x,A x⟫_ℂ := by
    rw [← adjoint_inner_left A,hA.adjoint_eq]
  rw [he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),mul_comm] at h
  exact h

/-- No feature of the interpolation construction is used here. An exact
unit commutator signal and small pulses force large ordered products. -/
theorem ordered_cost (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hδ : 0 ≤ δ)
    (ha : ∀ t, ‖evolve A t x - x‖ ≤ δ) (hb : ∀ t, ‖evolve B t x - x‖ ≤ δ)
    (hc : ‖⟪x,(A*B - B*A) x⟫_ℂ‖ = 1) :
    1 ≤ 2*δ*‖A (B x)‖ ∧ 1 ≤ 2*δ*‖B (A x)‖ ∧
      1 ≤ δ*(‖A (A x)‖ + ‖B (B x)‖) := by
  have h₁ := range_pairing hA hδ ha (B x)
  have h₂ := range_pairing hB hδ hb (A x)
  have hm : ⟪x,A (B x)⟫_ℂ = ⟪A x,B x⟫_ℂ := by rw [← adjoint_inner_left A,hA.adjoint_eq]
  have hn : ⟪x,B (A x)⟫_ℂ = ⟪B x,A x⟫_ℂ := by rw [← adjoint_inner_left B,hB.adjoint_eq]
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    inner_sub_right,hm,hn] at hc
  have h₃ := norm_sub_le (⟪A x,B x⟫_ℂ) (⟪B x,A x⟫_ℂ)
  rw [hc,norm_inner_symm (B x)] at h₃
  rw [hm] at h₁
  rw [hn,norm_inner_symm (B x)] at h₂
  refine ⟨by linarith only [h₁,h₃],by linarith only [h₂,h₃],?_⟩
  linarith only [h₃,norm_inner_le_norm (A x) (B x) (𝕜:=ℂ),sq_nonneg (‖A x‖-‖B x‖),
    square_cost hA hδ ha,square_cost hB hδ hb]

variable {b : HilbertBasis ℕ ℂ X} {R : ℕ → Bool → Op X}

theorem Matches.escape (h : Matches b canonical (fun _ _ => 0) R) (i : ℕ) :
    ∀ M : ℝ, ∀ᶠ n in atTop,
      M ≤ ‖R n false (R n true (b i))‖ ∧ M ≤ ‖R n true (R n false (b i))‖ ∧
      M ≤ ‖R n false (R n false (b i))‖ + ‖R n true (R n true (b i))‖ := by
  intro M
  let δ := (2*(|M|+1))⁻¹
  have hd : 0 < δ := by unfold δ;positivity
  have hm : 2*δ*M < 1 := by
    unfold δ
    field_simp
    linarith only [le_abs_self M]
  filter_upwards [h.trivial (b i) hd,h.central_entries i i] with n hn he
  have hu (j : Bool) (t : ℝ) : ‖evolve (R n j) t (b i) - b i‖ ≤ δ := by
    simpa only [pulses,mul_one] using (hn [(j,t)]).le
  rw [if_pos rfl] at he
  have hc := ordered_cost (h.hermitian n false) (h.hermitian n true) hd.le
    (hu false) (hu true) ((congrArg norm he).trans Complex.norm_I)
  refine ⟨le_of_mul_le_mul_left (hm.le.trans hc.1) (by positivity),
    le_of_mul_le_mul_left (hm.le.trans hc.2.1) (by positivity),?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 2*δ by positivity)
  linarith only [hm,hc.2.2]

theorem Matches.norm_product (h : Matches b canonical (fun _ _ => 0) R) :
    Tendsto (fun n => ‖R n false‖*‖R n true‖) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [h.escape 0 M] with n hn
  have hi : ‖b 0‖ = 1 := b.orthonormal.1 0
  have hu := (R n true).le_opNorm (b 0)
  rw [hi,mul_one] at hu
  exact hn.1.trans (((R n false).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))

#print axioms square_cost
#print axioms ordered_cost
#print axioms Matches.escape
#print axioms Matches.norm_product
end ADM.Quantum.LieCompress
