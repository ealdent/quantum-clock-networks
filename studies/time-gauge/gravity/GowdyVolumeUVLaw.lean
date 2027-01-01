import GowdyVolumeUVLawStrong
import GowdyVolumeSubtractRelative

/-! # The reciprocal characteristic function as a matrix element

A phase comparison against a sequence of unit fibre vectors yields a
strong packet approximation and hence convergence of overlaps. For a
unitary evolution the norm of the input suffices for domination in the
integrated estimate, without fibrewise norm preservation. -/
noncomputable section
namespace ADM.Gowdy.VolumeUVLaw
open MeasureTheory Filter History ArealEnergy ArealWindow ArealFourier
open scoped Topology InnerProductSpace
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 230000

open VolumeSubtract (run run_ae)

theorem run_inner (f : Weyl.H) (p : ℝ) :
    ⟪f, run (-p) f⟫_ℂ = ∫ k : ℝ, Weyl.phase (p / k) * (‖f k‖ : ℂ)^2 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [run_ae (-p) f] with k hk
  rw [hk, neg_neg, inner_smul_right, inner_self_eq_norm_sq_to_K]
  rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Y : ℕ → Kin E} {V : ℕ → E} {f : Weyl.H} {p : ℝ}

theorem phase_packet (hV : ∀ n, ‖V n‖ = 1)
    (h : ∀ᵐ k : ℝ, Tendsto (fun n => ‖Y n k - (Weyl.phase (p/k) * f k) • V n‖)
      atTop (𝓝 0))
    (hb : ∀ n, ‖Y n‖^2 ≤ ‖f‖^2) :
    Tendsto (fun n => ‖Y n - tensor (run (-p) f) (V n)‖) atTop (𝓝 0) := by
  have he (n : ℕ) : ∀ᵐ k : ℝ, tensor (run (-p) f) (V n) k =
      (Weyl.phase (p/k) * f k) • V n := by
    filter_upwards [tensor_ae (run (-p) f) (V n), run_ae (-p) f] with k hk hr
    rw [hk, hr, neg_neg, smul_eq_mul]
  refine strong_of_fibre ?_ hb ?_
  · intro n
    filter_upwards [he n] with k hk
    rw [hk, norm_smul, norm_mul, Weyl.phase_norm, hV, one_mul, mul_one]
  · filter_upwards [ae_all_iff.mpr he, h] with k he' hk
    simpa only [he'] using hk

theorem phase_matrix (hV : ∀ n, ‖V n‖ = 1)
    (h : ∀ᵐ k : ℝ, Tendsto (fun n => ‖Y n k - (Weyl.phase (p/k) * f k) • V n‖)
      atTop (𝓝 0))
    (hb : ∀ n, ‖Y n‖^2 ≤ ‖f‖^2) :
    Tendsto (fun n => ⟪tensor f (V n), Y n⟫_ℂ) atTop
      (𝓝 (∫ k : ℝ, Weyl.phase (p/k) * (‖f k‖ : ℂ)^2)) := by
  have hh := (phase_packet hV h hb).const_mul ‖f‖
  rw [mul_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh
  have hi := norm_inner_le_norm (𝕜 := ℂ) (tensor f (V n))
    (Y n - tensor (run (-p) f) (V n))
  rw [inner_sub_right, tensor_inner, run_inner, inner_self_eq_norm_sq_to_K, tensor_norm, hV] at hi
  simpa only [RCLike.ofReal_one, one_pow, mul_one] using hi

variable {A : ℕ → Product.Op (Kin E)} {Ω : E}

/-- No pointwise norm condition on the outgoing section is needed. -/
theorem matrix_limit_of_unit (hΩ : ‖Ω‖ = 1) (hV : ∀ n, ‖V n‖ = 1)
    (h : ∀ᵐ k : ℝ, Tendsto (fun n =>
      ‖A n (tensor f Ω) k - (Weyl.phase (p/k) * f k) • V n‖) atTop (𝓝 0)) :
    Tendsto (fun n => ⟪tensor f (V n), A n (tensor f Ω)⟫_ℂ) atTop
      (𝓝 (∫ k : ℝ, Weyl.phase (p/k) * (‖f k‖ : ℂ)^2)) := by
  apply phase_matrix (Y := fun n => A n (tensor f Ω)) hV h
  intro n
  rw [LinearIsometryEquiv.norm_map, tensor_norm, hΩ, mul_one]

theorem matrix_limit (hV : ∀ n, ‖V n‖ = 1)
    (h : ∀ᵐ k : ℝ, Tendsto (fun n =>
      ‖A n (tensor f Ω) k - (Weyl.phase (p/k) * f k) • V n‖) atTop (𝓝 0))
    (hb : ∀ n, ∀ᵐ k : ℝ, ‖A n (tensor f Ω) k‖ = ‖f k‖) :
    Tendsto (fun n => ⟪tensor f (V n), A n (tensor f Ω)⟫_ℂ) atTop
      (𝓝 (∫ k : ℝ, Weyl.phase (p/k) * (‖f k‖ : ℂ)^2)) :=
  phase_matrix (Y := fun n => A n (tensor f Ω)) hV h
    (fun n => (norm_sq_of_fibre (hb n)).le)

#print axioms run_inner
#print axioms phase_packet
#print axioms phase_matrix
#print axioms matrix_limit_of_unit
#print axioms matrix_limit

end ADM.Gowdy.VolumeUVLaw
