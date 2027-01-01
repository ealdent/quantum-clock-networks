import Levelrates

/- **From a state of the body to a state within finitely many levels.** These are the steps without time that the theorem on a body with infinitely many levels needs. If the body is nearly in the state `p` in a part `x` of the whole, the mean of a quantity in `x` is nearly its mean in `p`, for quantities of any size (`seen_near`). If the body is also nearly within the levels `F`, then `p` itself is nearly within `F` (`out_small`), and there is a state `p'` within `F` close to `p` (`back_within`). The means of `p` and `p'` are close (`moved`). What an operator and the energy do to a state within the levels `F'`, as far as it stays within `F'`, is bounded by the means of the steps between these levels (`strike_le`). -/
namespace Nearlevels
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open Friedmann (step step_at)
open Standstill Onlyeven Pushed Notalone Manylevels Leastlevels

section inside
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {F : (Q →L[ℂ] Q) → (V →L[ℂ] V)}

/-- `Notalone.near_state` for a quantity of any size: if the body is nearly in the state `p` in `x`, the mean of `X` in `p` is at most its mean in `x`, up to the part of `x` in which the body is not in `p`. -/
theorem seen_near (hF : Inside F) {p : Q} (one : ‖p‖ = 1) {X : Q →L[ℂ] Q} {b : ℝ} (hb : ‖X‖ ≤ b) (x : V) : ‖x‖ ^ 2 * ‖⟪p, X p⟫_ℂ‖ ≤ ‖⟪x, F X x⟫_ℂ‖ + 3 * b * (‖other F p x‖ * ‖x‖) := by
  obtain ⟨X', s1, e⟩ := sized X
  have k := near_state hF one s1 x
  have e1 : ⟪x, F X x⟫_ℂ = (‖X‖ : ℂ) * ⟪x, F X' x⟫_ℂ := by
    conv_lhs => rw [e]
    rw [hF.smul, ContinuousLinearMap.smul_apply, inner_smul_right]
  have e2 : ⟪p, X p⟫_ℂ = (‖X‖ : ℂ) * ⟪p, X' p⟫_ℂ := by
    conv_lhs => rw [e]
    rw [ContinuousLinearMap.smul_apply, inner_smul_right]
  rw [e1, e2, norm_mul, norm_mul, Complex.norm_real, norm_norm]
  have k2 : ‖x‖ ^ 2 * ‖⟪p, X' p⟫_ℂ‖ ≤ ‖⟪x, F X' x⟫_ℂ‖ + 3 * (‖other F p x‖ * ‖x‖) := by
    have t := norm_sub_norm_le (((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪p, X' p⟫_ℂ) (⟪x, F X' x⟫_ℂ)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_sub_rev] at t
    linarith
  have X0 := norm_nonneg X
  have r0 : 0 ≤ ‖other F p x‖ * ‖x‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left k2 X0, mul_le_mul_of_nonneg_right hb r0]

omit [CompleteSpace Q] in
/-- Two states that are close have close means. -/
theorem moved {p p' : Q} (one : ‖p‖ = 1) (one' : ‖p'‖ = 1) (X : Q →L[ℂ] Q) : ‖⟪p', X p'⟫_ℂ‖ ≤ ‖⟪p, X p⟫_ℂ‖ + 2 * ‖X‖ * ‖p - p'‖ := by
  have e : ⟪p', X p'⟫_ℂ = ⟪p, X p⟫_ℂ - (⟪p - p', X p⟫_ℂ + ⟪p', X (p - p')⟫_ℂ) := by
    rw [inner_sub_left, map_sub, inner_sub_right]; ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans ?_))
  have h1 : ‖⟪p - p', X p⟫_ℂ‖ ≤ ‖X‖ * ‖p - p'‖ := by
    have a := X.le_opNorm p
    rw [one, mul_one] at a
    exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (by nlinarith [norm_nonneg (p - p')])
  have h2 : ‖⟪p', X (p - p')⟫_ℂ‖ ≤ ‖X‖ * ‖p - p'‖ := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (by rw [one', one_mul]; exact X.le_opNorm _)
  linarith

/-- **If the body is nearly in the state `p` and `O` is nearly zero in the whole, then `O` is nearly zero in `p`.** Here `x` is the state of the whole, `F (step p p) x` is its part with the body in `p`, and `O` is a quantity of the body with a size of at most one. -/
theorem out_small (hF : Inside F) {p : Q} (one : ‖p‖ = 1) {O : Q →L[ℂ] Q} (hO : ‖O‖ ≤ 1) (x : V) : ‖O p‖ * ‖F (step p p) x‖ ≤ ‖F O x‖ + ‖other F p x‖ := by
  obtain ⟨y, hy⟩ : ∃ y, y = F (step p p) x := ⟨_, rfl⟩
  have tw : F (step p p) y = y := by rw [hy, ← ContinuousLinearMap.mul_apply, ← hF.mul, step_twice one]
  have oz : other F p y = 0 := by rw [other, tw, sub_self]
  have B1 : ‖adjoint O * O‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    nlinarith [norm_nonneg O]
  have k := near_state hF one B1 y
  rw [oz, norm_zero, zero_mul, mul_zero, norm_le_zero_iff, sub_eq_zero] at k
  have l : ⟪y, F (adjoint O * O) y⟫_ℂ = ((‖F O y‖ ^ 2 : ℝ) : ℂ) := by
    rw [hF.mul, hF.star, ContinuousLinearMap.mul_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have r : ⟪p, (adjoint O * O) p⟫_ℂ = ((‖O p‖ ^ 2 : ℝ) : ℂ) := by
    rw [ContinuousLinearMap.mul_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [l, r, ← Complex.ofReal_mul] at k
  have sq : ‖F O y‖ ^ 2 = (‖O p‖ * ‖y‖) ^ 2 := by rw [Complex.ofReal_injective k]; ring
  have eq : ‖F O y‖ = ‖O p‖ * ‖y‖ := (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp sq
  have xe : y = x - other F p x := by rw [other, sub_sub_cancel, hy]
  rw [← hy, ← eq, xe, map_sub]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  exact ((F O).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ((hF.small O).trans hO))

end inside

section levels
variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] {ι : Type*} {u : ι → Q}

/-- The reverse of a step between two levels is the step back. -/
theorem hop_star (n m : ι) : adjoint (hop u n m) = hop u m n := ContinuousLinearMap.ext fun x => ext_inner_left ℂ fun y => by
  rw [adjoint_inner_right, hop_at, hop_at, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

/-- What the reverse of `A` does to a step is what `A` does to the step back. -/
theorem back_hop (A : Q →L[ℂ] Q) (n m : ι) (q : Q) : ‖⟪q, acts (adjoint A) (hop u n m) q⟫_ℂ‖ = ‖⟪q, acts A (hop u m n) q⟫_ℂ‖ := by
  rw [acts_star, hop_star, ContinuousLinearMap.neg_apply, inner_neg_right, norm_neg, adjoint_inner_right, ← inner_conj_symm (acts A (hop u m n) q) q, RCLike.norm_conj]

variable (hu : Orthonormal ℂ u)
include hu

/-- The parts of a state within the levels `F` and outside them are at right angles. -/
theorem within_parts (F : Finset ι) (x : Q) : ‖within u F x‖ ^ 2 + ‖x - within u F x‖ ^ 2 = ‖x‖ ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w, w = within u F x := ⟨_, rfl⟩
  rw [← hw]
  have ww : within u F w = w := by rw [hw]; exact within_within hu Finset.Subset.rfl x
  have a : ⟪w, x⟫_ℂ = ⟪x, w⟫_ℂ := by rw [hw, ← adjoint_inner_right, within_star]
  have b : ⟪w, w⟫_ℂ = ⟪x, w⟫_ℂ := by
    have t : ⟪within u F x, w⟫_ℂ = ⟪x, within u F w⟫_ℂ := by rw [← adjoint_inner_right, within_star]
    rw [← hw, ww] at t
    exact t
  have orth : ⟪w, x - w⟫_ℂ = 0 := by rw [inner_sub_right, a, b, sub_self]
  have h := norm_add_sq (𝕜 := ℂ) w (x - w)
  rw [orth, map_zero, mul_zero, add_zero, add_sub_cancel] at h
  exact h.symm

/-- Leaving the levels `F` out makes no state longer. -/
theorem without_small (F : Finset ι) : ‖(1 : Q →L[ℂ] Q) - within u F‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x => by
  rw [one_mul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  have h := within_parts hu F x
  nlinarith [sq_nonneg ‖within u F x‖, norm_nonneg x, norm_nonneg (x - within u F x)]

/-- **A state that is nearly within the levels `F` is close to a state within them.** -/
theorem back_within (F : Finset ι) {p : Q} (one : ‖p‖ = 1) (half : ‖p - within u F p‖ ≤ 1 / 2) : ∃ p' : Q, ‖p'‖ = 1 ∧ within u F p' = p' ∧ ‖p - p'‖ ≤ 2 * ‖p - within u F p‖ := by
  have sq := within_parts hu F p
  have ww : within u F (within u F p) = within u F p := within_within hu Finset.Subset.rfl p
  obtain ⟨w, hw⟩ : ∃ w, w = within u F p := ⟨_, rfl⟩
  rw [← hw] at half sq ww ⊢
  rw [one] at sq
  have r0 := norm_nonneg (p - w)
  have w2 : 3 / 4 ≤ ‖w‖ ^ 2 := by nlinarith
  have w0 : 0 < ‖w‖ := by
    by_contra h
    have z : ‖w‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg w)
    rw [z] at w2
    norm_num at w2
  have w1 : ‖w‖ ≤ 1 := by nlinarith
  refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, ?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr w0.le), inv_mul_cancel₀ w0.ne']
  · rw [map_smul, ww]
  · have e : p - ((‖w‖⁻¹ : ℝ) : ℂ) • w = (p - w) + ((1 - ‖w‖⁻¹ : ℝ) : ℂ) • w := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have t : |1 - ‖w‖⁻¹| * ‖w‖ = 1 - ‖w‖ := by
      rw [abs_of_nonpos (by rw [sub_nonpos]; exact (one_le_inv₀ w0).mpr w1), neg_sub, sub_mul, inv_mul_cancel₀ w0.ne', one_mul]
    rw [t]
    nlinarith [mul_nonneg w0.le (sub_nonneg.mpr w1), mul_nonneg r0 (sub_nonneg.mpr (show ‖p - w‖ ≤ 1 by linarith))]

omit [CompleteSpace Q] in
/-- A state within the levels `F` is within every larger set of levels. -/
theorem within_more {F F' : Finset ι} (sub : F ⊆ F') {q : Q} (hq : within u F q = q) : within u F' q = q := by
  have h := within_within hu sub q
  rwa [hq] at h

/-- For a state within the levels `F`, the energy of more levels does the same as the energy of `F`. -/
theorem strike_same {F F' : Finset ι} (sub : F ⊆ F') {q : Q} (hq : within u F q = q) (e : ι → ℝ) (A : Q →L[ℂ] Q) : strike u F' (energy u e F) A q = strike u F' (energy u e F') A q := by
  have h : pushed (energy u e F) q = pushed (energy u e F') q := by rw [pushed, pushed, energy_more hu sub hq]
  rw [strike, strike, h]

/-- **What the energy and an operator do to a state within the levels `F'`**, as far as the result stays within `F'`, is bounded by the means of what they do to the steps between these levels. -/
theorem strike_le {F' : Finset ι} {q : Q} (hq : within u F' q = q) (one : ‖q‖ = 1) (e : ι → ℝ) (A : Q →L[ℂ] Q) :
    strike u F' (energy u e F') A q ≤ ∑ n ∈ F', ∑ m ∈ F', (‖⟪q, acts (energy u e F') (hop u n m) q⟫_ℂ‖ + 2 * ‖⟪q, acts A (hop u n m) q⟫_ℂ‖) := by
  have own : within u F' (pushed (energy u e F') q) = pushed (energy u e F') q := by
    rw [pushed, map_sub, map_smul, hq, within_energy hu Finset.Subset.rfl]
  have h1 := hops_see hu hq one (energy u e F')
  have h2 := hops_see hu hq one A
  have h3 := hops_see hu hq one (adjoint A)
  rw [own] at h1
  have sw : ∑ n ∈ F', ∑ m ∈ F', ‖⟪q, acts (adjoint A) (hop u n m) q⟫_ℂ‖ = ∑ n ∈ F', ∑ m ∈ F', ‖⟪q, acts A (hop u n m) q⟫_ℂ‖ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => back_hop A m n q
  rw [sw] at h3
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [strike]
  linarith

end levels

#print axioms seen_near
#print axioms moved
#print axioms out_small
#print axioms hop_star
#print axioms back_hop
#print axioms within_parts
#print axioms without_small
#print axioms back_within
#print axioms within_more
#print axioms strike_same
#print axioms strike_le
end Nearlevels
