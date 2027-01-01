import DustCurvature

/-! # Compensation by the clock's own spatial motion

The profile derivative and the radial degree derivative combine into
a cubic power of the inverse speed. The square comes from the
commutator, the remaining factor from evolution in the new direction.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler DustSeries Finset
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

private theorem rearrange {A : Type} [CommRing A] [Algebra ℝ A]
    (f T w v h b : A) (r s : ℝ) (hw : r • w = -(s • (b * v))) :
    (f * w + T * (-(s • (h * v)))) - (f * w + r • (f * w)) =
      (f * b - T * h) * (s • v) := by
  rw [add_sub_add_left_eq_sub, show r • (f * w) = f * r • w from (mul_smul_comm _ _ _).symm, hw]
  simp only [Algebra.smul_def]
  ring

variable (u : Interaction) (Λ : ℝ) (T f : R)
theorem drift_succ_succ (n : ℕ) :
    drift (push u Λ T) (slope u Λ T) f (n + 2) =
      gen u Λ (source T f * (((n : ℝ) + 1) • weight (B T) n)) := by
  simp only [drift, Pi.sub_apply, Pi.add_apply, degree, push, slope, source, dw,
    Nat.cast_add, Nat.cast_ofNat]
  rw [← map_smul, ← map_add, ← map_sub (gen u Λ), rearrange _ _ _ _ _ _ _ _ (weight_step (B T) n)]

theorem drift_mix (n : ℕ) (z : Q) (ψ : Wave) :
    sample z (drift (push u Λ T) (slope u Λ T) f (n + 2) ψ) =
      sample z (mix (push u Λ T) (direction T z f) n ψ) := by
  rw [drift_succ_succ, ← weight_cube, Finset.mul_sum, map_sum]
  simp only [mix, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => gen_at u Λ z _ _ ψ ?_
  simp only [map_mul, Region.read_const, direction_field, squareWeight]
  ring

theorem drift_sample (n : ℕ) (z : Q) (ψ : Wave) :
    sample z (drift (push u Λ T) (slope u Λ T) f n ψ) =
      sample z (delay (delay (mix (push u Λ T) (direction T z f))) n ψ) := by
  match n with
  | 0 => simp [drift, degree, push, slope, dw, delay]
  | 1 => simp [drift, degree, push, slope, dw, delay]
  | n + 2 => exact drift_mix u Λ T f n z ψ

#print axioms drift_succ_succ
#print axioms drift_mix
#print axioms drift_sample
end ADM.Quantum.Dust
