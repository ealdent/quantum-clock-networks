import DustEquations

/-! # Homogeneous Taylor coefficients and uniqueness

Every coefficient has its prescribed degree in the whole profile.
Conversely, the directional equations determine any homogeneous
family with the given initial value, by evaluating a radial derivative.
-/
noncomputable section
namespace ADM.Quantum.Dust
open TorusSpace Wheeler DustSeries Finset
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

theorem weight_scale {A : Type} [CommRing A] [Algebra ℝ A] (b : A) (r : ℝ) (n : ℕ) :
    weight ((r^2) • b) n = (r^n) • weight b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    rw [weight_succ_succ, weight_succ_succ b, ih, smul_mul_assoc, mul_smul_comm,
      pow_add, smul_smul, smul_smul, smul_smul]
    congr 1
    ring

private theorem scale_mul {A : Type} [CommRing A] [Algebra ℝ A] (a b : A) (r : ℝ) (n : ℕ) :
    (r • a) * (r^n • b) = (r^(n+1)) • (a * b) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']

variable (u : Interaction) (Λ : ℝ) (T : R) (p₀ : Wave)

theorem push_scale (r : ℝ) (n : ℕ) :
    push u Λ (r • T) (r • T) n = (r^(n+1)) • push u Λ T T n := by
  have h : B (r • T) = (r^2) • B T := by
    rw [B, dot_smul, dot_symm, dot_smul, smul_smul, pow_two, B]
  rw [push, push, h, weight_scale, map_smul, ← map_smul (gen u Λ)]
  exact congrArg (gen u Λ) (scale_mul (A := L) (region.constant T) (weight (B T) n) r n)

theorem history_scale (r : ℝ) (n : ℕ) :
    history u Λ (r • T) p₀ n = (r^n) • history u Λ T p₀ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      have ha : DustSeries.act (push u Λ (r • T) (r • T)) (history u Λ (r • T) p₀) n =
          (r^(n+1)) • DustSeries.act (push u Λ T T) (history u Λ T p₀) n := by
        rw [DustSeries.act, DustSeries.act, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have he := mem_antidiagonal.mp hi
        rw [push_scale, LinearMap.smul_apply, ih i.2 (by omega), map_smul, smul_smul,
          ← pow_add, show i.1 + 1 + i.2 = n + 1 by omega]
      unfold history at ha ⊢
      rw [radial_succ, radial_succ, ha, smul_comm]

theorem history_origin (n : ℕ) : history u Λ 0 p₀ (n+1) = 0 := by
  simpa only [zero_smul, zero_pow (Nat.succ_ne_zero n)] using
    history_scale u Λ 0 p₀ 0 (n+1)

#print axioms weight_scale
#print axioms push_scale
#print axioms history_scale
#print axioms history_origin
end ADM.Quantum.Dust
