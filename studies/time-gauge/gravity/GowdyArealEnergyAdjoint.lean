import GowdyArealEnergy

/-! # Adjoint of the energy change of variables

An inverse channel is the adjoint of its encoder on the entire real
energy axis. In particular, negative frequencies contribute zero to the
compression, with no support hypothesis on test sections.
-/
noncomputable section
namespace ADM.Gowdy.ArealEnergy
open History MeasureTheory Real Filter Set
open scoped InnerProductSpace Topology ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 2700

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {m : ℝ}

theorem Branch.pull_inner (b : Branch) (x y : Kin E) :
    ⟪b.pull x, b.pull y⟫_ℂ = ∫ p in b.dst, ⟪x p, y p⟫_ℂ := by
  rw [L2.inner_def, ← b.image_eq, integral_image_eq_integral_abs_deriv_smul b.ms
    (fun t ht => (b.dif t ht).hasDerivWithinAt) b.left.injOn, ← integral_indicator b.ms]
  apply integral_congr_ae
  filter_upwards [b.pull_ae x, b.pull_ae y] with t hx hy
  rw [hx, hy]
  by_cases ht : t ∈ b.src
  · rw [Branch.raw, Branch.raw, indicator_of_mem ht, indicator_of_mem ht,
      indicator_of_mem ht, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, ← sq, sq_sqrt (abs_nonneg _), Complex.real_smul]
  simp [Branch.raw, ht]

theorem encode_inner (σ : Bool) (hm : 0 < m) (x y : Kin E) :
    ⟪encode σ m x, encode σ m y⟫_ℂ = ∫ p in side σ, ⟪x p, y p⟫_ℂ := by
  rw [encode, dif_pos hm]
  exact (toMomentum σ hm).pull_inner x y

theorem encode_decode_inner (σ : Bool) (hm : 0 < m) (x y : Kin E) :
    ⟪encode σ m x, y⟫_ℂ = ⟪x, decode σ m y⟫_ℂ := by
  calc
    _ = ⟪encode σ m x, encode σ m (decode σ m y)⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [encode_decode_ae σ hm y, encode_positive σ hm x] with k hk h
      rw [hk]
      by_cases hp : 0 < k
      · rw [indicator_of_mem (mem_Ioi.mpr hp)]
      rw [h (le_of_not_gt hp), inner_zero_left, inner_zero_left]
    _ = _ := by
      rw [encode_inner σ hm, ← integral_indicator (side_measurable σ), L2.inner_def]
      apply integral_congr_ae
      filter_upwards [decode_ae σ hm y] with p hp
      by_cases h : p ∈ side σ
      · rw [indicator_of_mem h]
      rw [indicator_of_notMem h, hp, indicator_of_notMem h, inner_zero_right]

theorem inner_sum (hm : 0 < m) (x y : Kin E) :
    ⟪encode true m x, encode true m y⟫_ℂ +
    ⟪encode false m x, encode false m y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [encode_decode_inner true hm, encode_decode_inner false hm,
    ← inner_add_right, decode_encode_pair hm]

theorem adjoint_encode [CompleteSpace E] (σ : Bool) (hm : 0 < m) :
    ContinuousLinearMap.adjoint (encode (E := E) σ m) = decode σ m := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, encode_decode_inner σ hm]

theorem adjoint_decode [CompleteSpace E] (σ : Bool) (hm : 0 < m) :
    ContinuousLinearMap.adjoint (decode (E := E) σ m) = encode σ m := by
  rw [← adjoint_encode σ hm, ContinuousLinearMap.adjoint_adjoint]

#print axioms Branch.pull_inner
#print axioms encode_inner
#print axioms encode_decode_inner
#print axioms inner_sum
#print axioms adjoint_encode
#print axioms adjoint_decode

end ADM.Gowdy.ArealEnergy
