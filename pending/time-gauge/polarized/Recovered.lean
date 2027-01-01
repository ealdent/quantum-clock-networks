import Rising
import Clockrate
import Determinants

/- **The rate of clocks comes out of the quantum theory.** `Determinants` shows that the determinants of the averages of the metric on the axis are sharp on the state with many waves. `Rising` gives the limit of such determinants for many rows. This file puts both together. The determinants rise to `e^{2γ}`, where `γ` is the function of `Clockrate` that obeys Einstein's equations. So the state fixes also the rate of clocks and the lengths outwards. -/
namespace Recovered
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Gathered Weber Crossed Coherent Words Reversed Large Firm Weighed Fleet Least Pulses Offaxis Determinants Clockrate Minors Szego
open Rising (Near Moves near_geometric strong)
open MeasureTheory Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

theorem near_neg {β : ℕ → ℂ} (h : Near β) : Near (-β) := by
  obtain ⟨f, ε, q, q0, q1, m, t, b⟩ := h
  refine ⟨fun j => -f j, ε, q, q0, q1, fun j => (m j).neg, t, fun j k => ?_⟩
  show ‖-β k - -f j k‖ ≤ _
  rw [neg_sub_neg, norm_sub_rev]
  exact b j k

theorem energy_neg (β : ℕ → ℂ) : Rising.energy (-β) = Rising.energy β := tsum_congr fun k => by rw [Pi.neg_apply, norm_neg]

/-- The coefficients of the pulse around an event, as complex numbers. -/
noncomputable def turns (L : List (ℂ × ℝ)) (ρ τ : ℝ) (k : ℕ) : ℂ := (coef L ρ τ k : ℂ)

section pulse
variable {L : List (ℂ × ℝ)} (hL : ∀ p ∈ L, 0 < p.1.re) (ρ τ : ℝ)
include hL

theorem turns_near : Near (turns L ρ τ) := by
  induction L with
  | nil =>
    have e : turns [] ρ τ = 0 := funext fun k => by simp [turns, coef]
    rw [e]
    exact Rising.Near.zero
  | cons p L ih =>
    have a := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have s := spot_small (hL p List.mem_cons_self) ρ τ
    have b := near_geometric (p.2 * (root p.1 ρ τ)⁻¹) s
    have c := near_geometric (p.2 * conj (root p.1 ρ τ)⁻¹) (a := conj (spot p.1 ρ τ)) (by rwa [RCLike.norm_conj])
    have e : turns (p :: L) ρ τ = ((fun k => p.2 * (root p.1 ρ τ)⁻¹ * spot p.1 ρ τ ^ (k + 1)) + fun k => p.2 * conj (root p.1 ρ τ)⁻¹ * conj (spot p.1 ρ τ) ^ (k + 1)) + turns L ρ τ := funext fun k => by
      have h := Complex.add_conj ((root p.1 ρ τ)⁻¹ * spot p.1 ρ τ ^ (k + 1))
      rw [map_mul, map_pow] at h
      simp only [turns, coef, List.map_cons, List.sum_cons, Pi.add_apply]
      push_cast at h ⊢
      linear_combination -(p.2 : ℂ) * h
    rw [e]
    exact (b.add c).add a

/-- The series is half of the analytic function that belongs to the waves. -/
theorem turns_swell {z : ℂ} (hz : ‖z‖ ≤ 1) : ser (turns L ρ τ) z = swell L ρ τ z / 2 := by
  refine HasSum.tsum_eq ?_
  induction L with
  | nil => simpa [turns, coef, swell] using hasSum_zero
  | cons p L ih =>
    have a := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have s := spot_small (hL p List.mem_cons_self) ρ τ
    have geo : ∀ x : ℂ, ‖x‖ < 1 → HasSum (fun k : ℕ => (x * z) ^ (k + 1)) ((1 - x * z)⁻¹ - 1) := fun x hx => by
      have n : ‖x * z‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hx
      simpa using (hasSum_nat_add_iff' 1).mpr (hasSum_geometric_of_norm_lt_one n)
    have g := (((geo _ s).mul_left (root p.1 ρ τ)⁻¹).add ((geo (conj (spot p.1 ρ τ)) (by rwa [RCLike.norm_conj])).mul_left (conj (root p.1 ρ τ)⁻¹))).mul_left (p.2 : ℂ)
    have e : swell (p :: L) ρ τ z / 2 = p.2 * ripple p.1 ρ τ z + swell L ρ τ z / 2 := by
      rw [swell, List.map_cons, List.sum_cons, swell]
      ring
    rw [e]
    refine (g.add a).congr_fun fun k => ?_
    have h := Complex.add_conj ((root p.1 ρ τ)⁻¹ * spot p.1 ρ τ ^ (k + 1))
    rw [map_mul, map_pow] at h
    simp only [turns, coef, List.map_cons, List.sum_cons]
    push_cast at h ⊢
    rw [mul_pow, mul_pow]
    linear_combination -(p.2 : ℂ) * z ^ (k + 1) * h

/-- The weights are the two lengths on the axis, relative to the lengths at the event. -/
theorem turns_load (θ : ℝ) : load (turns L ρ τ) θ = Real.exp (rise L (τ + ρ * Real.cos θ) - height L ρ τ) ∧ load (-turns L ρ τ) θ = Real.exp (-(rise L (τ + ρ * Real.cos θ) - height L ρ τ)) := by
  have z1 : ‖rim θ‖ ≤ 1 := by simpa using rim_mem θ
  have e := turns_swell hL ρ τ z1
  have n : ser (-turns L ρ τ) (rim θ) = -(swell L ρ τ (rim θ) / 2) := by
    rw [← e, ser, ser, ← tsum_neg]
    exact tsum_congr fun k => neg_mul _ _
  rw [rise_around ρ τ hL θ, add_sub_cancel_left]
  have half : (swell L ρ τ (rim θ) / 2).re = (swell L ρ τ (rim θ)).re / 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
  constructor
  · rw [load, lift, e, Complex.norm_exp, ← Real.exp_nat_mul, half]
    congr 1
    push_cast
    ring
  · rw [load, lift, n, Complex.norm_exp, ← Real.exp_nat_mul, Complex.neg_re, half]
    congr 1
    push_cast
    ring

/-- **The sum in the strong limit theorem is `γ`.** -/
theorem turns_energy : Rising.energy (turns L ρ τ) = gamma L ρ τ := by
  refine HasSum.tsum_eq ((gamma_series hL ρ τ).congr_fun fun k => ?_)
  rw [turns, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The determinant of the averages of the metric splits into two.** -/
theorem classical_mode (N : ℕ) : classical (shaped (tones L)) (mode N) (ρ, τ) = ((size (turns L ρ τ) N * size (-turns L ρ τ) N : ℝ) : ℂ) := by
  have h1 := (turns_near hL ρ τ).fast
  have h2 := (near_neg (turns_near hL ρ τ)).fast
  let H := height L ρ τ
  let B : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ := Matrix.fromBlocks ((Real.exp H : ℂ) • table (load (turns L ρ τ)) N) 0 0 ((Real.exp (-H) : ℂ) • table (load (-turns L ρ τ)) N)
  have e : (Matrix.of fun i j => against (shaped (tones L)) (mode N i j) ρ τ) = B.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    ext i j
    simp only [Matrix.of_apply, Matrix.submatrix_apply, against, mode]
    generalize finSumFinEquiv.symm i = i
    generalize finSumFinEquiv.symm j = j
    have w1 : ∀ θ, Real.exp (rise L (τ + ρ * Real.cos θ)) = Real.exp H * load (turns L ρ τ) θ := fun θ => by
      rw [(turns_load hL ρ τ θ).1, ← Real.exp_add]
      congr 1
      simp only [H]
      ring
    have w2 : ∀ θ, Real.exp (-rise L (τ + ρ * Real.cos θ)) = Real.exp (-H) * load (-turns L ρ τ) θ := fun θ => by
      rw [(turns_load hL ρ τ θ).2, ← Real.exp_add]
      congr 1
      simp only [H]
      ring
    simp only [shaped_tones, Fintype.sum_prod_type, Fintype.sum_bool, w1, w2]
    rcases i with i | i <;> rcases j with j | j
    · simp only [B, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, table, Matrix.of_apply, Minors.meet, smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      simp [Determinants.step]
      ring
    · simp [B, Determinants.step]
    · simp [B, Determinants.step]
    · simp only [B, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, table, Matrix.of_apply, Minors.meet, smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      simp [Determinants.step]
      ring
  rw [classical]
  show (Matrix.of fun i j => against (shaped (tones L)) (mode N i j) ρ τ).det = _
  rw [e, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_smul, (Rising.climb h1 N).2, (Rising.climb h2 N).2, Fintype.card_fin]
  have one : ((Real.exp H : ℝ) : ℂ) ^ N * ((Real.exp (-H) : ℝ) : ℂ) ^ N = 1 := by
    rw [← mul_pow, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_pow]
  push_cast at one ⊢
  linear_combination (size (turns L ρ τ) N : ℂ) * (size (-turns L ρ τ) N : ℂ) * one

/-- **The determinants rise to `e^{2γ}`.** -/
theorem rises_to : Monotone (fun N => size (turns L ρ τ) N * size (-turns L ρ τ) N) ∧ Tendsto (fun N => size (turns L ρ τ) N * size (-turns L ρ τ) N) atTop (𝓝 (Real.exp (2 * gamma L ρ τ))) := by
  have n1 := turns_near hL ρ τ
  have n2 := near_neg n1
  refine ⟨fun a b h => mul_le_mul (Rising.size_mono n1.fast h) (Rising.size_mono n2.fast h) (Rising.size_pos n2.fast a).le (Rising.size_pos n1.fast b).le, ?_⟩
  have t := (strong n1).2.mul (strong n2).2
  rw [energy_neg, turns_energy hL ρ τ, ← Real.exp_add, ← two_mul] at t
  exact t
end pulse

/-- **The rate of clocks away from the axis comes out of the quantum theory.** At each event there is a rising sequence of numbers with the limit `e^{2γ}`. The number `N` in it is the sharp value of a determinant with `2N` rows, for every order of the operators in its products. -/
theorem clock_rate {L : List (ℂ × ℝ)} {ξ : ℝ} (ξ0 : 0 < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2) {r : ℝ} (hr : 1 / 2 < r) (x : ℝ × ℝ) (hx : x.1 ≠ 0) :
    ∃ d : ℕ → ℝ, Monotone d ∧ Tendsto d atTop (𝓝 (Real.exp (2 * gamma L x.1 x.2))) ∧ ∀ N, ∀ ord : List (Fin (N + N)), ord.Nodup → (∀ i, i ∈ ord) →
      Tendsto (fun c => ‖crest (waves c L)‖⁻¹ * ‖determinant hr c (mode N) x ord (crest (waves c L)) - ((d N : ℂ) * (Real.exp (-(2 * r * (N + N : ℕ) * Fleet.energy L)) : ℂ)) • into (crest (waves c L))‖) atTop (𝓝 0) := by
  have hL' : ∀ p ∈ L, 0 < p.1.re := fun p hp => ξ0.trans_le (hL p hp).1
  have m := rises_to hL' x.1 x.2
  refine ⟨_, m.1, m.2, fun N ord nd full => ?_⟩
  have t := determinant_many ξ0 hL hr x hx (mode_continuous N) nd full
  rwa [show classical (shaped (tones L)) (mode N) x = _ from classical_mode hL' x.1 x.2 N] at t

#print axioms near_neg
#print axioms energy_neg
#print axioms turns_near
#print axioms turns_swell
#print axioms turns_load
#print axioms turns_energy
#print axioms classical_mode
#print axioms rises_to
#print axioms clock_rate
end Recovered
