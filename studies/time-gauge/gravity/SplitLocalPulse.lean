import SplitLocalPulseLoss
import SplitLocalPulsePhase

/-! # A common time and positive loss for centered self-adjoint generators -/
noncomputable section
namespace ADM.Split.LocalPulse
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 900000
set_option maxRecDepth 2600
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Slice.Pair.Op H} {u : H} {b C D t : ℝ}

def time (b C : ℝ) := b / C

def gap (b C : ℝ) := b^2 / 4 * (time b C)^2

theorem time_pos (hb : 0 < b) (hC : 0 < C) : 0 < time b C := div_pos hb hC

theorem gap_pos (hb : 0 < b) (hC : 0 < C) : 0 < gap b C := by
  have ht := time_pos hb hC
  unfold gap
  positivity

theorem short_loss (hA : IsSelfAdjoint A) (hu : ‖u‖ = 1) (hz : ⟪u,A u⟫_ℂ = 0)
    (hb : 0 < b) (hC : 0 < C) (h₁ : b ≤ ‖A u‖) (h₂ : ‖A (A u)‖ ≤ C)
    (ht : |t| ≤ time b C) :
    b^2 / 4 * t^2 ≤ 1 - ‖⟪u,evolve A t u⟫_ℂ‖^2 := by
  have hs : |t| * C ≤ b := (le_div_iff₀ hC).mp ht
  have hi : t^2 * ‖A (A u)‖ ≤ |t| * b := calc
    _ ≤ t^2 * C := mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)
    _ = |t| * (|t| * C) := by rw [←mul_assoc,←sq,sq_abs]
    _ ≤ |t| * b := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have he : b^2 / 4 * t^2 = (|t| * b / 2)^2 := by rw [div_pow,mul_pow,sq_abs]; ring
  rw [he]
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) (loss_lower hA hu hz t)
  apply le_max_of_le_right
  linarith only [hi,mul_le_mul_of_nonneg_left h₁ (abs_nonneg t)]

theorem return_upper (hA : IsSelfAdjoint A) (hu : ‖u‖ = 1) (hz : ⟪u,A u⟫_ℂ = 0)
    (hb : 0 < b) (hC : 0 < C) (h₁ : b ≤ ‖A u‖) (h₂ : ‖A (A u)‖ ≤ C)
    (ht : |t| ≤ time b C) :
    ‖⟪u,evolve A t u⟫_ℂ‖^2 ≤ 1 - b^2 / 4 * t^2 :=
  le_sub_comm.mp (short_loss hA hu hz hb hC h₁ h₂ ht)

/-- This lower estimate holds for all real times, without centering. -/
theorem return_lower (hA : IsSelfAdjoint A) (hu : ‖u‖ = 1) (hD : ‖A u‖ ≤ D) (t : ℝ) :
    1 - D^2 * t^2 ≤ ‖⟪u,evolve A t u⟫_ℂ‖^2 := by
  apply sub_le_comm.mp
  rw [mul_comm (D^2)]
  exact (loss_upper hA hu t).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2) (sq_nonneg _))

theorem moment_bound (hA : IsSelfAdjoint A) (hu : ‖u‖ = 1) :
    ‖A u‖^2 ≤ ‖A (A u)‖ := by
  have he : ⟪A u,A u⟫_ℂ = ⟪u,A (A u)⟫_ℂ := by
    rw [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,hA.star_eq]
  have h := norm_inner_le_norm (𝕜 := ℂ) u (A (A u))
  rw [←he,hu,one_mul,inner_self_eq_norm_sq_to_K,norm_pow,
    RCLike.norm_of_nonneg (norm_nonneg _)] at h
  exact h

theorem return_lower_second (hA : IsSelfAdjoint A) (hu : ‖u‖ = 1)
    (h₂ : ‖A (A u)‖ ≤ C) (t : ℝ) :
    1 - C * t^2 ≤ ‖⟪u,evolve A t u⟫_ℂ‖^2 := by
  apply sub_le_comm.mp
  rw [mul_comm C]
  exact (loss_upper hA hu t).trans
    (mul_le_mul_of_nonneg_left ((moment_bound hA hu).trans h₂) (sq_nonneg _))

/-- Varying operators, initial states and scalar offsets, on a common Hilbert space. -/
theorem short_limit {ι : Type*} {l : Filter ι} {B : ι → Slice.Pair.Op H}
    {v : ι → H} {s : ι → ℝ} (e : ι → ℝ)
    (hB : ∀ᶠ i in l, IsSelfAdjoint (B i)) (hv : ∀ᶠ i in l, ‖v i‖ = 1)
    (h₂ : ∀ᶠ i in l, ‖B i (B i (v i))‖ ≤ C) (hs : Tendsto s l (𝓝 0)) :
    Tendsto (fun i => ‖⟪v i,Slice.kick (s i)
      ((e i : ℂ) • (1 : Slice.Pair.Op H) - B i) (v i)⟫_ℂ‖^2) l (𝓝 1) := by
  have hl := ((hs.pow 2).const_mul C).const_sub 1
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hB,hv,h₂] with i hi hu hc
    rw [return_shift]
    exact return_lower_second hi hu hc _
  filter_upwards [hB,hv] with i hi hu
  rw [return_shift]
  exact sub_nonneg.mp ((loss_eq hi hu _).symm ▸ sq_nonneg _)

/-- The same time and gap work for all operators satisfying the two vector bounds. -/
theorem pulse (hA : IsSelfAdjoint A) (hu : ‖u‖ = 1) (hz : ⟪u,A u⟫_ℂ = 0)
    (hb : 0 < b) (hC : 0 < C) (h₁ : b ≤ ‖A u‖) (h₂ : ‖A (A u)‖ ≤ C) :
    ‖⟪u,evolve A (time b C) u⟫_ℂ‖^2 ≤ 1 - gap b C :=
  return_upper hA hu hz hb hC h₁ h₂ (abs_of_pos (time_pos hb hC)).le

theorem pulse_shift (hA : IsSelfAdjoint A) (hu : ‖u‖ = 1) (hz : ⟪u,A u⟫_ℂ = 0)
    (hb : 0 < b) (hC : 0 < C) (h₁ : b ≤ ‖A u‖) (h₂ : ‖A (A u)‖ ≤ C) (e : ℝ) :
    ‖⟪u,Slice.kick (time b C) ((e:ℂ) • (1 : Slice.Pair.Op H) - A) u⟫_ℂ‖^2 ≤ 1 - gap b C := by
  rw [return_shift]
  exact pulse hA hu hz hb hC h₁ h₂

#print axioms time
#print axioms gap
#print axioms time_pos
#print axioms gap_pos
#print axioms short_loss
#print axioms return_upper
#print axioms return_lower
#print axioms moment_bound
#print axioms return_lower_second
#print axioms short_limit
#print axioms pulse
#print axioms pulse_shift
end ADM.Split.LocalPulse
