import Frequent
import Meddled

/- **Clocks are common for any law.** In `Frequent` the law turns the hands exactly evenly, and the states never change at all. A field that acts on other things does not obey this exactly. Here the law may be any law that turns the hands nearly evenly, and the states only have to change little during the stretch. Then the share of the states without the clocks is given by one number: the chance that quanta are missing in the even mixture of all these states. -/
namespace Allstates
open scoped InnerProductSpace ComplexConjugate
open Overall Histories OneTime Accord Within Unfolds Matched Meddled Evenhanded Frequent ContinuousLinearMap MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {S : Submodule ℂ V} {ι : Type*} [Fintype ι]

/-- The chance that `c` finds nothing in the even mixture of the states of a basis. -/
noncomputable def missing (c : V →L[ℂ] V) (u : OrthonormalBasis ι ℂ S) : ℝ := (∑ i, (1 - ‖c (u i)‖ ^ 2)) / Fintype.card ι

variable [CompleteSpace V] [CompleteSpace S]

/-- The chances that `c` finds something add up to the same over every basis. -/
theorem same_sum (c : V →L[ℂ] V) (u v : OrthonormalBasis ι ℂ S) : ∑ i, ‖c (u i)‖ ^ 2 = ∑ i, ‖c (v i)‖ ^ 2 := by
  haveI : FiniteDimensional ℂ S := Module.Finite.of_basis u.toBasis
  let g : S →L[ℂ] V := c.comp S.subtypeL
  let F : Submodule ℂ V := LinearMap.range g.toLinearMap
  let w := stdOrthonormalBasis ℂ F
  have key : ∀ u : OrthonormalBasis ι ℂ S, ∑ i, ‖c (u i)‖ ^ 2 = ∑ j, ‖adjoint g (w j)‖ ^ 2 := fun u => by
    have a : ∀ i, ‖c (u i)‖ ^ 2 = ∑ j, ‖⟪u i, adjoint g (w j)⟫_ℂ‖ ^ 2 := fun i => by
      have := w.sum_sq_norm_inner_right ⟨g (u i), LinearMap.mem_range_self g.toLinearMap (u i)⟩
      rw [Submodule.coe_norm] at this
      have e : g (u i) = c (u i) := rfl
      rw [← e, ← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [adjoint_inner_right, ← norm_inner_symm]
      rfl
    rw [Finset.sum_congr rfl fun i _ => a i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => u.sum_sq_norm_inner_right _
  rw [key u, key v]

theorem missing_any (c : V →L[ℂ] V) (u v : OrthonormalBasis ι ℂ S) : missing c u = missing c v := by
  rw [missing, missing, Finset.sum_sub_distrib, Finset.sum_sub_distrib, same_sum c u v]

variable [FiniteDimensional ℂ S] [Nonempty ι]

/-- **The average over all states of a space is the even mixture.** -/
theorem mean_missing {c : V →L[ℂ] V} (small : ‖c‖ ≤ 1) (u : OrthonormalBasis ι ℂ S) {Ψ : S} (one : ‖Ψ‖ = 1) : ∫ g, (1 - ‖c (act (calm S) g Ψ : S)‖ ^ 2) ∂(even (calm S)) = missing c u := by
  refine average (q := fun v : S => 1 - ‖c v‖ ^ 2) (C := 1) (by fun_prop) (fun v hv => ?_) (fun v => ?_) u one
  · have hv' : ‖(v : V)‖ = 1 := hv
    have : ‖c v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) ((c.le_opNorm _).trans (by rw [hv', mul_one]; exact small))
    rw [abs_of_nonneg (sub_nonneg.mpr this)]
    linarith [sq_nonneg ‖c v‖]
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, same_sum c v u]

/-- **What follows if `c` finds something nearly always holds for nearly all states of the space.** -/
theorem rarely {c : V →L[ℂ] V} (small : ‖c‖ ≤ 1) (u : OrthonormalBasis ι ℂ S) {Ψ : S} (one : ‖Ψ‖ = 1) {y : ℝ} (y0 : 0 < y) {P : V → Prop} (good : ∀ v ∈ S, ‖v‖ = 1 → 1 - y ≤ ‖c v‖ ^ 2 → P v) :
    share Ψ (fun v => ¬ P v) ≤ missing c u / y := by
  have on : ∀ g, ‖((act (calm S) g Ψ : S) : V)‖ = 1 := fun g => by
    have : ‖act (calm S) g Ψ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, one]
    exact this
  have le1 : ∀ g, ‖c (act (calm S) g Ψ : S)‖ ^ 2 ≤ 1 := fun g => pow_le_one₀ (norm_nonneg _) ((c.le_opNorm _).trans (by rw [on, mul_one]; exact small))
  have co : Continuous fun g : changes (calm S) => 1 - ‖c (act (calm S) g Ψ : S)‖ ^ 2 := continuous_const.sub ((c.continuous.comp (continuous_subtype_val.comp (act_smooth Ψ))).norm.pow 2)
  have int : Integrable (fun g : changes (calm S) => 1 - ‖c (act (calm S) g Ψ : S)‖ ^ 2) (even (calm S)) :=
    Integrable.of_bound co.measurable.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (le1 g))]
      linarith [sq_nonneg ‖c (act (calm S) g Ψ : S)‖])
  have m := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun g => sub_nonneg.mpr (le1 g)) int y
  rw [mean_missing small u one] at m
  rw [le_div_iff₀ y0, mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun g hg => ?_) y0.le) m
  rw [Set.mem_setOf_eq] at hg ⊢
  by_contra hh
  push_neg at hh
  exact hg (good _ (act (calm S) g Ψ).2 (on g) (by linarith))

/-- **Clocks are common for any law.** The law is any law that turns two hands at one rate, up to `γ`, during the stretch `T`. The hands do not disturb each other. Take any space `S` of states that the law hardly changes: each of them only gets a phase, up to `ρ`. Look at all states of length one in `S`. The share of them that are not nearly mixtures of histories with `K` moments, up to `x`, is at most `m / x ^ 4`. Here `m` is the chance, in the even mixture of all states of `S`, that nothing is found if the difference of the clocks is asked `L + K` times. For waves of light this is the chance that there are too few quanta. -/
theorem any_law {U : ℝ → V ≃ₗᵢ[ℂ] V} {a b : V →L[ℂ] V} {T ω ρ γ : ℝ} [Fact (0 < T)] (h : Shaken U a b T ω γ) (rest : ∀ v ∈ S, ‖v‖ = 1 → ∀ s, 0 ≤ s → s < T → ∃ p : ℂ, ‖p‖ = 1 ∧ ‖U s v - p • v‖ ≤ ρ) (round : ∃ m : ℤ, ω * T = 2 * Real.pi * m) {K L : ℕ} (hK : K ≠ 0) {x : ℝ} (x0 : 0 < x) (x1 : x ≤ 1 / 8)
    (many : 5 * K ^ 2 / x ^ 3 ≤ L) (even : 5 * (√K * √L) * (ρ + L * γ) ≤ x ^ 2) (u : OrthonormalBasis ι ℂ S) {Ψ : S} (one : ‖Ψ‖ = 1) :
    share Ψ (fun v => ¬ Nearly U a b T ω v K L x) ≤ missing (ahead a b ^ (L + K)) u / x ^ 4 := by
  have small : ‖ahead a b ^ (L + K)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact Foretold.pow_small h.toPair.ahead_le _ v
  exact rarely (c := ahead a b ^ (L + K)) (P := fun v => Nearly U a b T ω v K L x) small u one (pow_pos x0 4) fun v hv v1 hh => Shaken.histories h v1 (rest v hv v1) round hK x0 x1 many even hh

#print axioms same_sum
#print axioms missing_any
#print axioms mean_missing
#print axioms rarely
#print axioms any_law
end Allstates
