import Bracket
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Ring.Units

/- The root of 1 + K as K changes. It changes as smoothly as K does, and what commutes with
   K commutes with the root and with its rate of change. -/
namespace Rooted
open Filter Topology Bracket

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

theorem half₂ {B C : R} (nb : ‖B - 1‖ ≤ 1 / 2) (nc : ‖C - 1‖ ≤ 1 / 2) (Z : R) : ‖Z‖ ≤ ‖B * Z + Z * C‖ := by
  have e : (2 : ℂ) • Z = (B * Z + Z * C) - ((B - 1) * Z + Z * (C - 1)) := by rw [two_smul]; noncomm_ring
  have n : ‖(2 : ℂ) • Z‖ = 2 * ‖Z‖ := by rw [norm_smul]; norm_num
  have h1 := norm_sub_le (B * Z + Z * C) ((B - 1) * Z + Z * (C - 1))
  have h2 := norm_add_le ((B - 1) * Z) (Z * (C - 1))
  have h3 := (norm_mul_le (B - 1) Z).trans (mul_le_mul_of_nonneg_right nb (norm_nonneg Z))
  have h4 := (norm_mul_le Z (C - 1)).trans (mul_le_mul_of_nonneg_left nc (norm_nonneg Z))
  rw [← e, n] at h1
  linarith

/-- Two roots are as close as what they are the roots of. -/
theorem close {B C P Q : R} (nb : ‖B - 1‖ ≤ 1 / 2) (nc : ‖C - 1‖ ≤ 1 / 2) (sb : B * B = 1 + P) (sc : C * C = 1 + Q) : ‖B - C‖ ≤ ‖P - Q‖ := by
  have h := half₂ nb nc (B - C)
  have e : B * (B - C) + (B - C) * C = P - Q := by
    have h1 : P = B * B - 1 := by rw [sb]; abel
    have h2 : Q = C * C - 1 := by rw [sc]; abel
    rw [h1, h2]; noncomm_ring
  rwa [e] at h

/-- The equation B Z + Z B = Y has a solution. -/
theorem solve [CompleteSpace R] {B : R} (near : ‖B - 1‖ ≤ 1 / 2) (Y : R) : ∃ Z, B * Z + Z * B = Y := by
  let T : R →L[ℂ] R := (-(1 / 2) : ℂ) • (ContinuousLinearMap.mul ℂ R (B - 1) + (ContinuousLinearMap.mul ℂ R).flip (B - 1))
  have hT : ‖T‖ < 1 := by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by norm_num : (0 : ℝ) ≤ 1 / 2) fun Z => ?_) (by norm_num : (1 / 2 : ℝ) < 1)
    change ‖(-(1 / 2) : ℂ) • ((B - 1) * Z + Z * (B - 1))‖ ≤ _
    have h2 := norm_add_le ((B - 1) * Z) (Z * (B - 1))
    have h3 := (norm_mul_le (B - 1) Z).trans (mul_le_mul_of_nonneg_right near (norm_nonneg Z))
    have h4 := (norm_mul_le Z (B - 1)).trans (mul_le_mul_of_nonneg_left near (norm_nonneg Z))
    rw [norm_smul]; norm_num; linarith
  let U := Units.oneSub T hT
  refine ⟨(↑U⁻¹ : R →L[ℂ] R) ((1 / 2 : ℂ) • Y), ?_⟩
  set Z := (↑U⁻¹ : R →L[ℂ] R) ((1 / 2 : ℂ) • Y) with hZ
  have h : (↑U : R →L[ℂ] R) Z = (1 / 2 : ℂ) • Y := by
    rw [hZ, ← ContinuousLinearMap.mul_apply, Units.mul_inv]; rfl
  have h' : Z - (-(1 / 2) : ℂ) • ((B - 1) * Z + Z * (B - 1)) = (1 / 2 : ℂ) • Y := h
  have e : Y = (2 : ℂ) • ((1 / 2 : ℂ) • Y) := by rw [smul_smul]; norm_num
  rw [e, ← h', smul_sub, smul_smul, two_smul]
  norm_num
  noncomm_ring

/-- **The root changes as smoothly as K.** -/
theorem root_rate [CompleteSpace R] {B K : ℝ → R} {K' : R} {D : Set ℝ} {s : ℝ} (hs : s ∈ D) (near : ∀ t ∈ D, ‖B t - 1‖ ≤ 1 / 2) (sq : ∀ t ∈ D, B t * B t = 1 + K t)
    (dK : HasDerivWithinAt K K' D s) : ∃ B', B s * B' + B' * B s = K' ∧ HasDerivWithinAt B B' D s := by
  obtain ⟨B', hB⟩ := solve (near s hs) K'
  refine ⟨B', hB, ?_⟩
  rw [hasDerivWithinAt_iff_isLittleO] at dK ⊢
  have big : (fun t => B t - B s) =O[𝓝[D] s] fun t => t - s := by
    have h1 : (fun t => K t - K s) =O[𝓝[D] s] fun t => t - s := by
      have h2 : (fun t => (t - s) • K') =O[𝓝[D] s] fun t => t - s := Asymptotics.IsBigO.of_bound ‖K'‖ (Eventually.of_forall fun t => by rw [norm_smul, mul_comm])
      simpa using dK.isBigO.add h2
    refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound 1 ?_) h1
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [one_mul]; exact close (near t ht) (near s hs) (sq t ht) (sq s hs)
  have small : (fun t => (B t - B s) * (B t - B s)) =o[𝓝[D] s] fun t => t - s := by
    have to0 : Tendsto (fun t => B t - B s) (𝓝[D] s) (𝓝 0) := by
      refine big.trans_tendsto ?_
      have : Tendsto (fun t : ℝ => t - s) (𝓝 s) (𝓝 (s - s)) := (continuous_id.sub continuous_const).tendsto s
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    have h1 : (fun t => B t - B s) =o[𝓝[D] s] fun _ => (1 : ℝ) := (Asymptotics.isLittleO_one_iff ℝ).mpr to0
    simpa using h1.mul_isBigO big
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_) (dK.sub small)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [one_mul]
  refine (half (near s hs) _).trans (le_of_eq (congrArg norm ?_))
  have h1 : K t = B t * B t - 1 := by rw [sq t ht]; abel
  have h2 : K s = B s * B s - 1 := by rw [sq s hs]; abel
  rw [h1, h2, ← hB, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_add]
  noncomm_ring

omit [NormedAlgebra ℂ R] in
theorem br_zero {T K : R} : br T K = 0 ↔ Commute T K := sub_eq_zero

theorem with_root {T B K : R} (near : ‖B - 1‖ ≤ 1 / 2) (sq : B * B = 1 + K) (c : Commute T K) : Commute T B := by
  have h := first (A := T) near sq
  rw [br_zero.mpr c, norm_zero] at h
  exact br_zero.mp (norm_le_zero_iff.mp h)

theorem with_rate {T B B' K' : R} (near : ‖B - 1‖ ≤ 1 / 2) (hB : B * B' + B' * B = K') (c : Commute T B) (c' : Commute T K') : Commute T B' := by
  have h := half near (br T B')
  have e : B * br T B' + br T B' * B = 0 := by
    have h1 : br T K' = 0 := br_zero.mpr c'
    rw [← hB] at h1
    rw [← h1]; unfold br
    have c1 : T * B = B * T := c
    calc _ = (B * T) * B' - B * B' * T + (T * B' * B - B' * (T * B)) := by noncomm_ring
      _ = (T * B) * B' - B * B' * T + (T * B' * B - B' * (B * T)) := by rw [c1]
      _ = _ := by noncomm_ring
  rw [e, norm_zero] at h
  exact br_zero.mp (norm_le_zero_iff.mp h)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **What the change of the root adds.** Z is the rate of change of the root, L that of K. -/
theorem adds {B K Z L : F →L[ℂ] F} (near : ‖B - 1‖ ≤ 1 / 2) (sq : B * B = 1 + K) (hZ : B * Z + Z * B = L) (x : F) :
    ‖Z x‖ ≤ 2 / 3 * ‖L (B x)‖ + 8 / 3 * ‖L‖ * ‖K (B x)‖ := by
  have hL : ‖Z‖ ≤ ‖L‖ := by rw [← hZ]; exact half near Z
  have L0 := norm_nonneg L
  have k : K = B * B - 1 := by rw [sq]; abel
  -- K on x against K on B x
  have h1 : ‖K x‖ ≤ 2 * ‖K (B x)‖ := by
    have e : K x = K (B x) - (B - 1) (K x) := by
      have c : K (B x) = B (K x) := by
        change (K * B) x = (B * K) x; congr 1; rw [k]; noncomm_ring
      rw [c]; simp
    have h2 := norm_sub_le (K (B x)) ((B - 1) (K x))
    have h3 := ((B - 1).le_opNorm (K x)).trans (mul_le_mul_of_nonneg_right near (norm_nonneg _))
    rw [← e] at h2; linarith
  have h2 : ‖(B - 1) x‖ ≤ ‖K x‖ := on_state near sq x
  have h3 : ‖L x‖ ≤ ‖L (B x)‖ + ‖L‖ * ‖K x‖ := by
    have e : L x = L (B x) - L ((B - 1) x) := by simp
    have h4 := norm_sub_le (L (B x)) (L ((B - 1) x))
    have h5 := (L.le_opNorm ((B - 1) x)).trans (mul_le_mul_of_nonneg_left h2 L0)
    rw [← e] at h4; linarith
  have h4 : 2 * ‖Z x‖ ≤ ‖L x‖ + 1 / 2 * ‖Z x‖ + ‖L‖ * ‖K x‖ := by
    have e : (2 : ℂ) • Z x = L x - (B - 1) (Z x) - Z ((B - 1) x) := by
      have := congrArg (fun T : F →L[ℂ] F => T x) hZ
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply] at this
      rw [← this, two_smul]; simp
    have n : ‖(2 : ℂ) • Z x‖ = 2 * ‖Z x‖ := by rw [norm_smul]; norm_num
    have h5 := norm_sub_le (L x - (B - 1) (Z x)) (Z ((B - 1) x))
    have h6 := norm_sub_le (L x) ((B - 1) (Z x))
    have h7 := ((B - 1).le_opNorm (Z x)).trans (mul_le_mul_of_nonneg_right near (norm_nonneg _))
    have h8 := (Z.le_opNorm ((B - 1) x)).trans (mul_le_mul hL h2 (norm_nonneg _) L0)
    rw [← e, n] at h5; linarith
  have h5 := mul_le_mul_of_nonneg_left h1 L0
  nlinarith

#print axioms solve
#print axioms root_rate
#print axioms with_rate
#print axioms adds
end Rooted
