import Fulllists
import Asklight

/- **The true interaction with light, cut off at `M` quanta.** `Asklight.acts` is the interaction with the true roots of light. It has no bound. In `cut A M` each root `√n` is replaced by `√(min n M)`. So this is a bounded interaction. For one pattern of quanta, both do the same as soon as `M` is large enough (`cut_true`). The cut interaction has no part that leaves the quanta as they are (`cut_none`). Its mean is small beside the energy of the waves, up to a number that does not depend on `M` (`cut_low`). -/
namespace Cutlight
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap MeasureTheory
open Stored (Store only only_inner only_at same at_add at_smul)
open Waveclocks (Field energy beside beside_at)
open Truecounts (root dim dim_at strong hand_small size_at at_sum at_zero)
open Truelight (glow)
open Asklight (acts)

variable {κ : Type*} [Fintype κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

omit [Fintype κ] in
/-- The square of the length of a state is the sum over all patterns. -/
theorem size_sum [Countable κ] (v : Field κ W) : HasSum (fun n => ‖v n‖ ^ 2) (‖v‖ ^ 2) := by
  rw [(Inquanta.sq_sum v).2]
  exact (Inquanta.sq_sum v).1.hasSum

theorem energy_sum (f : κ → ℝ) (n : κ →₀ ℕ) : energy f n = ∑ k, n k * f k := Finsupp.sum_fintype _ _ (by simp)

theorem halves {c η : ℝ} (c0 : 0 < c) (η0 : 0 < η) (a y : ℝ) : 2 * (a * y) ≤ η * (c * y ^ 2) + a ^ 2 / c / η := by
  have q : 0 ≤ (η * c * y - a) ^ 2 / (η * c) := by positivity
  have e : (η * c * y - a) ^ 2 / (η * c) = η * (c * y ^ 2) + a ^ 2 / c / η - 2 * (a * y) := by
    field_simp
    ring
  linarith

theorem root_cut {M : ℕ} (M0 : M ≠ 0) (m : ℕ) : (√(M : ℝ) : ℂ) * (root M m : ℂ) = (√((min m M : ℕ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, root, ← Real.sqrt_mul (Nat.cast_nonneg M), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr M0)]

variable [CompleteSpace W]

/-- **The interaction, cut off at `M` quanta.** -/
noncomputable def cut (A : κ → W →L[ℂ] W) (M : ℕ) : Field κ W →L[ℂ] Field κ W := glow (fun k => (√(M : ℝ) : ℂ) • adjoint (A k)) (fun _ => M) Finset.univ

/-- What it does to each pattern of quanta. -/
theorem cut_at (A : κ → W →L[ℂ] W) {M : ℕ} (M0 : M ≠ 0) (v : Field κ W) (n : κ →₀ ℕ) : cut A M v n = ∑ k, ((√((min (n k) M : ℕ) : ℝ) : ℂ) • A k (v (n - Finsupp.single k 1)) + (√((min (n k + 1) M : ℕ) : ℝ) : ℂ) • adjoint (A k) (v (n + Finsupp.single k 1))) := by
  rw [cut, glow, ContinuousLinearMap.sum_apply, at_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := Inquanta.glow_at ((√(M : ℝ) : ℂ) • adjoint (A k)) (fun _ => M) k v n
  rw [glow, Finset.sum_singleton] at h
  rw [h, LinearIsometryEquiv.map_smulₛₗ, adjoint_adjoint, Complex.conj_ofReal, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_smul, smul_smul, mul_comm, root_cut M0, mul_comm, root_cut M0, add_comm]

/-- For a pattern with fewer than `M` quanta in each wave it is the true interaction. -/
theorem cut_true [DecidableEq κ] (A : κ → W →L[ℂ] W) {M : ℕ} (v : Field κ W) {n : κ →₀ ℕ} (few : ∀ k, n k < M) (M0 : M ≠ 0) : cut A M v n = acts A v n := by
  rw [cut_at A M0, acts]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [min_eq_left (few k).le, min_eq_left (Nat.succ_le_of_lt (few k))]

/-- It always puts a quantum in or takes one out. -/
theorem cut_none (A : κ → W →L[ℂ] W) {M : ℕ} (M0 : M ≠ 0) (n : κ →₀ ℕ) (w : W) : ⟪only n w, cut A M (only n w)⟫_ℂ = 0 := by
  classical
  rw [only_inner, cut_at A M0, Finset.sum_eq_zero fun k _ => ?_, inner_zero_right]
  have up : n + Finsupp.single k 1 ≠ n := fun h => by simpa using DFunLike.congr_fun h k
  rw [only_at, only_at, if_neg up, map_zero, smul_zero, add_zero]
  by_cases h : n k = 0
  · rw [h]
    simp
  · rw [if_neg fun e => ?_, map_zero, smul_zero]
    have := DFunLike.congr_fun e k
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at this
    omega

theorem adjoint_same {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (B : V →L[ℂ] V) (x : V) : (⟪x, (B + adjoint B) x⟫_ℂ).re = 2 * (⟪x, B x⟫_ℂ).re := by
  rw [ContinuousLinearMap.add_apply, inner_add_right, adjoint_inner_right, Complex.add_re, ← inner_conj_symm (B x) x, Complex.conj_re]
  ring

omit [CompleteSpace W] in
/-- The mean number of quanta in a wave, counted up to `M`. -/
theorem dim_sum (k : κ) {M : ℕ} (M0 : M ≠ 0) (v : Field κ W) : HasSum (fun n => ((min (n k) M : ℕ) : ℝ) * ‖v n‖ ^ 2) (M * ‖dim k M v‖ ^ 2) := by
  refine ((size_sum (dim k M v)).mul_left (M : ℝ)).congr_fun fun n => ?_
  have p : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero M0
  rw [dim_at, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Truecounts.root_nonneg _ _), mul_pow, root, Real.sq_sqrt (by positivity), ← mul_assoc, mul_div_cancel₀ _ p.ne']

omit [Fintype κ] in
/-- One wave: the mean of the interaction beside the energy of the wave. -/
theorem cut_each [Countable κ] {c : ℝ} (c0 : 0 < c) (B : W →L[ℂ] W) (k : κ) (M : ℕ) (Φ : Field κ W) (one : ‖Φ‖ = 1) {η : ℝ} (η0 : 0 < η) :
    |(⟪Φ, (beside ((√(M : ℝ) : ℂ) • adjoint B) * strong k M + adjoint (beside ((√(M : ℝ) : ℂ) • adjoint B) * strong k M) : Field κ W →L[ℂ] Field κ W) Φ⟫_ℂ).re| ≤ η * (c * (M * ‖dim k M Φ‖ ^ 2)) + ‖B‖ ^ 2 / c / η := by
  rw [adjoint_same, abs_mul, abs_two]
  have l : ‖(√(M : ℝ) : ℂ) • adjoint B‖ = √(M : ℝ) * ‖B‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), LinearIsometryEquiv.norm_map]
  have b1 : ‖(beside ((√(M : ℝ) : ℂ) • adjoint B) * strong k M : Field κ W →L[ℂ] Field κ W) Φ‖ ≤ ‖B‖ * (√(M : ℝ) * ‖dim k M Φ‖) := by
    rw [ContinuousLinearMap.mul_apply]
    refine (Truecounts.norm_le_at (C := ‖(√(M : ℝ) : ℂ) • adjoint B‖) (v := strong k M Φ) fun n => ?_).trans ?_
    · rw [beside_at]
      exact ContinuousLinearMap.le_opNorm _ _
    · rw [l, strong, ContinuousLinearMap.mul_apply, show ‖B‖ * (√(M : ℝ) * ‖dim k M Φ‖) = √(M : ℝ) * ‖B‖ * ‖dim k M Φ‖ by ring]
      exact mul_le_mul_of_nonneg_left (hand_small k _) (by positivity)
  have sq : M * ‖dim k M Φ‖ ^ 2 = (√(M : ℝ) * ‖dim k M Φ‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  rw [sq]
  refine le_trans (mul_le_mul_of_nonneg_left (c := ‖B‖ * (√(M : ℝ) * ‖dim k M Φ‖)) ?_ zero_le_two) (halves c0 η0 _ _)
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm Φ _).trans ?_)
  rw [one, one_mul]
  exact b1

/-- **The mean of the interaction is small beside the energy of the waves.** The state has the length one, and `T` is the mean energy of the waves in it. For every `η > 0` the mean of the cut interaction is at most `η T` and a number that does not depend on `M` or on the state. -/
theorem cut_low {f : κ → ℝ} (pos : ∀ k, 0 < f k) (A : κ → W →L[ℂ] W) {M : ℕ} (M0 : M ≠ 0) {Φ : Field κ W} (one : ‖Φ‖ = 1) {T η : ℝ} (hT : HasSum (fun n => energy f n * ‖Φ n‖ ^ 2) T) (η0 : 0 < η) : |(⟪Φ, cut A M Φ⟫_ℂ).re| ≤ η * T + (∑ k, ‖A k‖ ^ 2 / f k) / η := by
  have each := fun k => cut_each (pos k) (A k) k M Φ one η0
  have sum : ∑ k, f k * (M * ‖dim k M Φ‖ ^ 2) ≤ T := by
    refine hasSum_le (fun n => ?_) (hasSum_sum (s := Finset.univ) fun k _ => (dim_sum k M0 Φ).mul_left (f k)) hT
    rw [energy_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have := (pos k).le
    have m : ((min (n k) M : ℕ) : ℝ) ≤ n k := by exact_mod_cast min_le_left _ _
    calc _ = ((min (n k) M : ℕ) : ℝ) * (f k * ‖Φ n‖ ^ 2) := by ring
      _ ≤ n k * (f k * ‖Φ n‖ ^ 2) := mul_le_mul_of_nonneg_right m (by positivity)
      _ = _ := by ring
  rw [cut, glow, ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => each k).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  have := mul_le_mul_of_nonneg_left sum η0.le
  linarith

#print axioms size_sum
#print axioms energy_sum
#print axioms halves
#print axioms root_cut
#print axioms cut_at
#print axioms cut_true
#print axioms cut_none
#print axioms adjoint_same
#print axioms dim_sum
#print axioms cut_each
#print axioms cut_low
end Cutlight
