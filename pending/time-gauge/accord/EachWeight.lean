import OneTime
import Recorded

/- **When the weight of a clock is uncertain.** The energy of the whole is fixed. One clock is in several weights at once, or anything else that sets the pace of the clocks is uncertain. Every case `w` has its own spacetime, in which clock `i` runs at the rate `r i w`. Do the clocks still share one time, or is there one time for each weight? -/
namespace EachWeight
open scoped InnerProductSpace ComplexConjugate
open Accord Instants OneTime Recorded ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A state without change in which the case `w` is uncertain. The projection `Q w` belongs to the case `w`. The rate of each clock depends on the case. -/
structure Uncertain (go : ℝ → V →ₗᵢ[ℂ] V) (a : ι → V →L[ℂ] V) (Q : κ → V →L[ℂ] V) (r : ι → κ → ℝ) (Ψ : V) : Prop where
  one : ‖Ψ‖ = 1
  rest : ∀ t, ∃ p : ℂ, go t Ψ = p • Ψ
  small : ∀ i, ‖a i‖ ≤ 1
  cases : Answers Q
  stay : ∀ w t v, Q w (go t v) = go t (Q w v)
  keep : ∀ w i v, Q w (a i v) = a i (Q w v)
  ticks : ∀ w t i v, a i (go t (Q w v)) = turn (r i w * t) • go t (a i (Q w v))

variable {go : ℝ → V →ₗᵢ[ℂ] V} {a : ι → V →L[ℂ] V} {Q : κ → V →L[ℂ] V} {r : ι → κ → ℝ} {Ψ : V}

/-- What two things show together is the sum over the cases. -/
theorem split (hQ : Answers Q) {A B : V →L[ℂ] V} (hA : ∀ w v, Q w (A v) = A (Q w v)) (hB : ∀ w v, Q w (B v) = B (Q w v)) (Ψ : V) : ⟪A Ψ, B Ψ⟫_ℂ = ∑ w, ⟪A (Q w Ψ), B (Q w Ψ)⟫_ℂ := by
  have l : ∀ w, ⟪A (Q w Ψ), B (Q w Ψ)⟫_ℂ = ⟪A Ψ, Q w (B Ψ)⟫_ℂ := fun w => by
    rw [← hA, ← hB, hQ.self, hQ.sharp, if_pos rfl]
  rw [Finset.sum_congr rfl fun w _ => l w, ← inner_sum, hQ.full]

omit [Fintype ι] in
/-- In a case in which two clocks run at different rates, they do not agree. -/
theorem Uncertain.differ (h : Uncertain go a Q r Ψ) {i j : ι} {w : κ} (hw : r i w ≠ r j w) : ⟪a i (Q w Ψ), a j (Q w Ψ)⟫_ℂ = 0 := by
  have d : r j w - r i w ≠ 0 := sub_ne_zero.mpr hw.symm
  set t : ℝ := Real.pi / (r j w - r i w) with ht
  obtain ⟨p, hp⟩ := h.rest t
  have pn : ‖p‖ = 1 := by
    have := (go t).norm_map Ψ
    rwa [hp, norm_smul, h.one, mul_one] at this
  have pp : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, pn]; simp
  have hq : go t (Q w Ψ) = p • Q w Ψ := by rw [← h.stay, hp, map_smul]
  have e : ∀ k, p • a k (Q w Ψ) = turn (r k w * t) • go t (a k (Q w Ψ)) := fun k => by rw [← h.ticks, hq, map_smul]
  have i1 : ⟪p • a i (Q w Ψ), p • a j (Q w Ψ)⟫_ℂ = ⟪a i (Q w Ψ), a j (Q w Ψ)⟫_ℂ := by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, pp, one_mul]
  have i2 : ⟪p • a i (Q w Ψ), p • a j (Q w Ψ)⟫_ℂ = -⟪a i (Q w Ψ), a j (Q w Ψ)⟫_ℂ := by
    have c : conj (turn (r i w * t)) * turn (r j w * t) = -1 := by
      have : conj (turn (r i w * t)) = turn (-(r i w * t)) := by
        rw [turn, turn, ← Complex.exp_conj]
        simp
      rw [this, ← turn_add, show r j w * t + -(r i w * t) = Real.pi by rw [ht]; field_simp; ring, turn, Complex.exp_pi_mul_I]
    rw [e, e, inner_smul_left, inner_smul_right, (go t).inner_map_map, ← mul_assoc, c, neg_one_mul]
  have : (2 : ℂ) * ⟪a i (Q w Ψ), a j (Q w Ψ)⟫_ℂ = 0 := by linear_combination i2 - i1
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

omit [Fintype ι] in
/-- **Two clocks agree at most with the probability that their rates are equal.** So one fixed way to compare two clocks holds for all weights only if the weight does not change the ratio of their rates. -/
theorem Uncertain.only_where (h : Uncertain go a Q r Ψ) (i j : ι) [DecidablePred fun w => r i w = r j w] : ‖⟪a i Ψ, a j Ψ⟫_ℂ‖ ≤ ∑ w ∈ Finset.univ.filter (fun w => r i w = r j w), ‖Q w Ψ‖ ^ 2 := by
  rw [split h.cases (fun w v => h.keep w i v) (fun w v => h.keep w j v)]
  have e : ∑ w, ⟪a i (Q w Ψ), a j (Q w Ψ)⟫_ℂ = ∑ w ∈ Finset.univ.filter (fun w => r i w = r j w), ⟪a i (Q w Ψ), a j (Q w Ψ)⟫_ℂ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with c
    · rfl
    · exact h.differ c
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_inner_le_norm _ _).trans ?_)
  have b : ∀ k, ‖a k (Q w Ψ)‖ ≤ ‖Q w Ψ‖ := fun k => ((a k).le_of_opNorm_le (h.small k) _).trans_eq (one_mul _)
  calc _ ≤ ‖Q w Ψ‖ * ‖Q w Ψ‖ := by gcongr <;> exact b _
    _ = _ := (pow_two _).symm

section same_pace
variable {ρ : κ → ℝ}

theorem Uncertain.mean_ticks (h : Uncertain go a Q r Ψ) (hr : ∀ i w, r i w = ρ w) (w : κ) (t : ℝ) (v : V) : mean a (go t (Q w v)) = turn (ρ w * t) • go t (mean a (Q w v)) := by
  simp only [mean_apply, h.ticks, hr, map_smul, map_sum, ← Finset.smul_sum]
  rw [smul_comm]

theorem Uncertain.mean_keep (h : Uncertain go a Q r Ψ) (w : κ) (v : V) : Q w (mean a v) = mean a (Q w v) := by
  simp only [mean_apply, map_smul, map_sum, h.keep]

theorem Uncertain.pow_keep (h : Uncertain go a Q r Ψ) (w : κ) (l : ℕ) (v : V) : Q w ((mean a ^ l) v) = (mean a ^ l) (Q w v) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [pow_succ', ContinuousLinearMap.mul_apply, h.mean_keep, ih]; rfl

theorem Uncertain.go_pow (h : Uncertain go a Q r Ψ) (hr : ∀ i w, r i w = ρ w) (w : κ) {t : ℝ} {p : ℂ} (hp : go t Ψ = p • Ψ) (l : ℕ) :
    go t ((mean a ^ l) (Q w Ψ)) = (p * conj (turn (ρ w * t)) ^ l) • (mean a ^ l) (Q w Ψ) := by
  have uu : conj (turn (ρ w * t)) * turn (ρ w * t) = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]; simp
  induction l with
  | zero => simp [← h.stay, hp]
  | succ l ih =>
    have s : (mean a ^ (l + 1)) (Q w Ψ) = mean a (Q w ((mean a ^ l) Ψ)) := by rw [h.pow_keep, pow_succ']; rfl
    have k : go t (mean a (Q w ((mean a ^ l) Ψ))) = conj (turn (ρ w * t)) • mean a (go t (Q w ((mean a ^ l) Ψ))) := by
      rw [h.mean_ticks hr, smul_smul, uu, one_smul]
    rw [s, k, h.pow_keep, ih, map_smul, smul_smul]
    congr 1
    ring

/-- If all clocks change their pace together, the steps of the average hand are orthogonal. -/
theorem Uncertain.turns (h : Uncertain go a Q r Ψ) (hr : ∀ i w, r i w = ρ w) (hρ : ∀ w, ρ w ≠ 0) : Turns (mean a) Ψ := fun l k hlk => by
  rw [split h.cases (fun w v => h.pow_keep w l v) (fun w v => h.pow_keep w k v)]
  refine Finset.sum_eq_zero fun w _ => ?_
  have d : (l : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlk)
  have hw := hρ w
  set t : ℝ := Real.pi / (ρ w * (l - k)) with ht
  obtain ⟨p, hp⟩ := h.rest t
  have pn : ‖p‖ = 1 := by
    have := (go t).norm_map Ψ
    rwa [hp, norm_smul, h.one, mul_one] at this
  have pp : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, pn]; simp
  have i := (go t).inner_map_map ((mean a ^ l) (Q w Ψ)) ((mean a ^ k) (Q w Ψ))
  have c : ∀ n : ℕ, turn (ρ w * t) ^ n = turn (n * (ρ w * t)) := fun n => by
    rw [turn, turn, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have m : turn (l * (ρ w * t)) * conj (turn (k * (ρ w * t))) = -1 := by
    have : conj (turn (k * (ρ w * t))) = turn (-(k * (ρ w * t))) := by
      rw [turn, turn, ← Complex.exp_conj]
      simp
    rw [this, mul_comm, ← turn_add, show l * (ρ w * t) + -(k * (ρ w * t)) = Real.pi by rw [ht]; field_simp; ring, turn, Complex.exp_pi_mul_I]
  rw [h.go_pow hr w hp, h.go_pow hr w hp, inner_smul_left, inner_smul_right, map_mul, map_pow, Complex.conj_conj, ← map_pow, c, c] at i
  have j : (turn (l * (ρ w * t)) * conj (turn (k * (ρ w * t)))) * ⟪(mean a ^ l) (Q w Ψ), (mean a ^ k) (Q w Ψ)⟫_ℂ = ⟪(mean a ^ l) (Q w Ψ), (mean a ^ k) (Q w Ψ)⟫_ℂ := by
    calc _ = (conj p * p) * (turn (l * (ρ w * t)) * conj (turn (k * (ρ w * t)))) * ⟪(mean a ^ l) (Q w Ψ), (mean a ^ k) (Q w Ψ)⟫_ℂ := by rw [pp, one_mul]
      _ = conj p * turn (l * (ρ w * t)) * (p * conj (turn (k * (ρ w * t))) * ⟪(mean a ^ l) (Q w Ψ), (mean a ^ k) (Q w Ψ)⟫_ℂ) := by ring
      _ = _ := i
  rw [m] at j
  have : (2 : ℂ) * ⟪(mean a ^ l) (Q w Ψ), (mean a ^ k) (Q w Ψ)⟫_ℂ = 0 := by linear_combination -j
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- **If the weight changes the pace of all clocks by the same factor, there is one time for all weights.** The state is an equal sum of `K` moments, and each moment contains all weights. The pace is different for each weight, but nothing in the universe can show this. -/
theorem Uncertain.one_for_all [CompleteSpace V] (h : Uncertain go a Q r Ψ) (hs : Separate a) (hr : ∀ i w, r i w = ρ w) (hρ : ∀ w, ρ w ≠ 0) {K : ℕ} (hK : K ≠ 0)
    (hc : (K - 1 : ℝ) / Fintype.card ι < accord a Ψ) :
    Orthonormal ℂ (fun k : Fin K => moment a Ψ K (2 * Real.pi * (k : ℕ) / K)) ∧
      Ψ = (((√K)⁻¹ : ℝ) : ℂ) • ∑ k : Fin K, moment a Ψ K (2 * Real.pi * (k : ℕ) / K) ∧
      (∃ s : ℝ, (1 - 1 / K) * √(accord a Ψ - (K - 1) / Fintype.card ι) ≤ s ∧ ∀ θ, ⟪moment a Ψ K θ, mean a (moment a Ψ K θ)⟫_ℂ = s * turn θ) ∧
      ∀ t, ∃ p : ℂ, ‖p‖ = 1 ∧ ∀ w θ, go t (Q w (moment a Ψ K θ)) = p • Q w (moment a Ψ K (θ + ρ w * t)) := by
  have m := moments h.one (h.turns hr hρ) (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card ι))) (mean_calm a h.small hs) hK (by rwa [mean_sq, ← div_eq_mul_inv])
  rw [mean_sq, ← div_eq_mul_inv] at m
  simp only [mark_turn] at m
  refine ⟨m.1, m.2.1, ⟨_, m.2.2.2, fun θ => m.2.2.1 _ (turn_norm θ)⟩, fun t => ?_⟩
  obtain ⟨p, hp⟩ := h.rest t
  have pn : ‖p‖ = 1 := by
    have := (go t).norm_map Ψ
    rwa [hp, norm_smul, h.one, mul_one] at this
  refine ⟨p, pn, fun w θ => ?_⟩
  simp only [moment, instant, rung, map_smul, map_sum, h.pow_keep, h.go_pow hr w hp]
  rw [smul_comm p, Finset.smul_sum (r := p)]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_smul, smul_smul, smul_smul, smul_smul, turn_add, map_mul, mul_pow]
  congr 1
  ring
end same_pace

omit [Fintype ι] in
/-- **Otherwise there is one time for each weight.** If the clocks run at one rate in the case `w`, then this case alone is a universe without change in which `OneTime` applies, with its own rate. -/
theorem Uncertain.within [CompleteSpace V] (h : Uncertain go a Q r Ψ) (hs : Separate a) {w : κ} {s : ℝ} (hr : ∀ i, r i w = s) (h0 : s ≠ 0) (hw : Q w Ψ ≠ 0) :
    Timeless go (fun i => a i * Q w) s (((‖Q w Ψ‖⁻¹ : ℝ) : ℂ) • Q w Ψ) := by
  have Qs : adjoint (Q w) = Q w := ((eq_adjoint_iff (Q w) (Q w)).mpr fun v u => h.cases.self w v u).symm
  have QQ : Q w * Q w = Q w := ContinuousLinearMap.ext fun v => by rw [ContinuousLinearMap.mul_apply, h.cases.sharp, if_pos rfl]
  have Qa : ∀ i, Q w * a i = a i * Q w := fun i => ContinuousLinearMap.ext fun v => h.keep w i v
  have Qb : ∀ i, adjoint (a i) * Q w = Q w * adjoint (a i) := fun i => by
    have := congrArg adjoint (Qa i)
    simp only [ContinuousLinearMap.mul_def, adjoint_comp, Qs] at this
    exact this
  have Q1 : ‖Q w‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have e : ‖Q w v‖ ^ 2 ≤ ‖Q w v‖ * ‖v‖ := by
      have k : ⟪Q w v, Q w v⟫_ℂ = ⟪Q w v, v⟫_ℂ := by rw [h.cases.self, h.cases.sharp, if_pos rfl, ← h.cases.self]
      have n := norm_inner_le_norm (𝕜 := ℂ) (Q w v) v
      rw [← k, inner_self_eq_norm_sq_to_K] at n
      simpa using n
    rcases eq_or_lt_of_le (norm_nonneg (Q w v)) with z | z
    · rw [← z]; positivity
    · rw [one_mul]
      exact le_of_mul_le_mul_left (by rw [← pow_two]; exact e) z
  refine ⟨?_, fun t => ?_, fun i => ?_, fun i j hij => ?_, fun t i v => ?_, h0⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · obtain ⟨p, hp⟩ := h.rest t
    exact ⟨p, by rw [map_smul, ← h.stay, hp, map_smul, smul_comm]⟩
  · exact (norm_mul_le _ _).trans (mul_le_one₀ (h.small i) (norm_nonneg _) Q1)
  · have e : adjoint (a j * Q w) = Q w * adjoint (a j) := by rw [ContinuousLinearMap.mul_def, adjoint_comp, Qs]; rfl
    show a i * Q w * adjoint (a j * Q w) = adjoint (a j * Q w) * (a i * Q w)
    rw [e]
    calc a i * Q w * (Q w * adjoint (a j)) = a i * ((Q w * Q w) * adjoint (a j)) := by simp only [mul_assoc]
      _ = a i * (adjoint (a j) * Q w) := by rw [QQ, Qb]
      _ = adjoint (a j) * (a i * Q w) := by rw [← mul_assoc, hs i j hij, mul_assoc]
      _ = adjoint (a j) * (a i * (Q w * Q w)) := by rw [QQ]
      _ = (adjoint (a j) * (a i * Q w)) * Q w := by simp only [mul_assoc]
      _ = (adjoint (a j) * (Q w * a i)) * Q w := by rw [Qa]
      _ = ((adjoint (a j) * Q w) * a i) * Q w := by simp only [mul_assoc]
      _ = Q w * adjoint (a j) * (a i * Q w) := by rw [Qb, mul_assoc]
  · show a i (Q w (go t v)) = turn (s * t) • go t (a i (Q w v))
    rw [h.stay, h.ticks, hr]

#print axioms split
#print axioms Uncertain.differ
#print axioms Uncertain.only_where
#print axioms Uncertain.mean_ticks
#print axioms Uncertain.mean_keep
#print axioms Uncertain.pow_keep
#print axioms Uncertain.go_pow
#print axioms Uncertain.turns
#print axioms Uncertain.one_for_all
#print axioms Uncertain.within
end EachWeight

#print axioms EachWeight.split
#print axioms EachWeight.Uncertain.differ
#print axioms EachWeight.Uncertain.only_where
#print axioms EachWeight.Uncertain.turns
#print axioms EachWeight.Uncertain.one_for_all
#print axioms EachWeight.Uncertain.within
