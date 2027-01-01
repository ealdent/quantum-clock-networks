import SliceSelectorPacking

/-! # Physical calibration forces the same leading cost in any disjoint-output model -/
noncomputable section
namespace ADM.Slice.Selector
open Pair MeasureTheory Set
open LocalAction.Torus (chord chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology ENNReal
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1300000
attribute [local instance] probability
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ContinuousLinearMap Reduction
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {I : E →ₗᵢ[ℂ] F} {U : X → F →ₗᵢ[ℂ] F} {R : X → Op F} {G : Op E} {δ : ℝ}

/-- Positivity converts a lower bound on one orbit of outputs to an
operator norm cost. Only the origin must be positive. -/
theorem positive_price (q : Fixed I U) (hw : Moves I U R)
    (ho : ∀ x y, δ < chord x y → ∀ v, ⟪R x (I v),R y (I v)⟫_ℂ = 0)
    (hs : IsSelfAdjoint (R 0)) (hp : ∀ y, 0 ≤ (⟪y,R 0 y⟫_ℂ).re)
    (hc : compress I (R 0) = G) (hd : 0 < δ) (hu : δ ≤ π/6) :
    (π/δ-2)^3 * ‖G‖ ≤ ‖R 0‖ := by
  have hn : 0 < (π/δ-2)^3 := by
    have h6 : 6 ≤ π/δ := (le_div_iff₀ hd).mpr (by linarith)
    exact pow_pos (by linarith) _
  rw [mul_comm,← le_div_iff₀ hn]
  apply G.opNorm_le_bound (div_nonneg (norm_nonneg _) hn.le)
  intro v
  by_cases hz : G v = 0
  · rw [hz,norm_zero]
    positivity
  have h : (π/δ-2)^3 * ‖G v‖^2 ≤ ‖R 0 (I v)‖^2 := by
    rw [← hc]
    exact packing (w:=fun x => R x (I v)) q (fun d x => hw d x v)
      (fun x y h => ho x y h v) hd hu
  have h' := h.trans ((positive_output I hs hp hc v).trans (mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (norm_inner_le_norm v (G v))) (norm_nonneg _)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hn]
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz)).mp
  convert h' using 1 <;> ring

private theorem sum_bound {ι : Type} [Fintype ι] {M : ℝ} (hM : 0 ≤ M)
    (B : ι → Op F) (hs : ∀ i, IsSelfAdjoint (B i))
    (ho : ∀ i j, i ≠ j → B i * B j = 0) (hb : ∀ i, ‖B i‖ ≤ M) :
    ‖∑ i, B i‖ ≤ M := by
  classical
  have horth (i j : ι) (hh : i ≠ j) (x y : F) : ⟪B i x,B j y⟫_ℂ = 0 := by
    rw [← adjoint_inner_right (B i),(hs i).adjoint_eq,← mul_apply,ho i j hh,zero_apply,
      inner_zero_right]
  apply opNorm_le_bound _ hM
  intro v
  rw [sum_apply]
  let w := ∑ i, B i v
  have hw (i : ι) : B i w = B i (B i v) := by
    unfold w
    rw [map_sum,Finset.sum_eq_single i]
    · intro j _ hj
      rw [← mul_apply,ho i j hj.symm,zero_apply]
    · simp
  have h₂ : ‖∑ i, B i w‖ ≤ M * ‖w‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    have hw' : ‖w‖^2 = ∑ i, ‖B i v‖^2 := sum_sq _ fun i j hh => horth _ _ hh v v
    rw [sum_sq _ (fun i j hh => horth _ _ hh w w),mul_pow,hw',Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hw,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (((B i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _))) _
  have hi : ⟪w,w⟫_ℂ = ⟪v,∑ i,B i w⟫_ℂ := by
    change ⟪∑ i,B i v,w⟫_ℂ = _
    rw [sum_inner,inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← adjoint_inner_right (B i),(hs i).adjoint_eq]
  have h : ‖w‖^2 ≤ ‖v‖ * (M * ‖w‖) := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),hi]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)))
  change ‖w‖ ≤ _
  by_cases hz : w = 0
  · rw [hz,norm_zero]; positivity
  rw [sq,← mul_assoc,mul_comm ‖v‖ M] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz)).mp h

/-- No translation covariance or positivity is required for this estimate.
The product-zero assumption is stronger than spacelike commutation. -/
theorem disjoint_price {M : ℝ} (hM : 0 ≤ M) (I : E →ₗᵢ[ℂ] F)
    (hs : ∀ x, IsSelfAdjoint (R x)) (hb : ∀ x, ‖R x‖ ≤ M)
    (hc : ∀ x, compress I (R x) = G)
    (ho : ∀ x y, δ < chord x y → R x * R y = 0) (hd : 0 < δ) (hu : δ ≤ π/6) :
    (π/δ - 2)^3 * ‖G‖ ≤ M := by
  obtain ⟨n,hlo,hn,hg⟩ := lattice_size hd hu
  have h := (Leak.norm_compress I _).trans (sum_bound hM (fun i => R (lattice n i))
    (fun _ => hs _) (fun _ _ h => ho _ _ (hg.trans_le (lattice_separation h))) (fun _ => hb _))
  simp only [map_sum,hc,Finset.sum_const,Finset.card_univ,LocalAction.Torus.grid_card] at h
  rw [← Nat.cast_smul_eq_nsmul ℝ (n^3),norm_smul,Nat.cast_pow,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (n:ℝ)^3)] at h
  have h6 : 6 ≤ π/δ := (le_div_iff₀ hd).mpr (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hlo 3)
    (norm_nonneg _)) h

#print axioms positive_price
#print axioms disjoint_price
end ADM.Slice.Selector
