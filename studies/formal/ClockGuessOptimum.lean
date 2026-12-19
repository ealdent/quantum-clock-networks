import Formal.ClockMatchedOrbit

/-!
Optimal single-trial synchronization at a uniformly sampled clock.
The active mode is tuned to the more likely winding. No knowledge
of the actual orientation on a trial is required.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
variable (p : ℝ) (b k : Bool) (e : (n:ZMod q) ≠ 0) (t j : ZMod n)

theorem tuned_predict :
    (tuned b e).outcome j (selected b k q t) =
      (1 + if b = k then ((phase false (t-j)).re:ℂ) else 0)/(n:ℂ) := by
  rw [selected,Meter.qubit,← Meter.adjoint _ _ (rest n q) (travel k n q),
    tuned_high,tuned_low,tuned_cross,map_div₀,map_natCast,gate,gate]
  split
  · have a := Complex.add_conj (phase false (t-j))
    rw [phase_sub,map_mul,starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] at a
    rw [phase_sub]
    linear_combination a/(2*(n:ℂ))
  rw [map_zero]
  ring

theorem selected_law :
    (tuned b e).outcome j (givenAt p (tuned b e) t) =
      (1 + (fraction p b:ℂ)*((phase false (t-j)).re:ℂ))/(n:ℂ) := by
  rw [selected_pair]
  unfold mix
  rw [Meter.outcome_linear,tuned_predict,tuned_predict]
  cases b <;> simp [fraction] <;> ring

theorem selected_injective (a : 0 < fraction p b) :
    Function.Injective (givenAt p (tuned b e)) := by
  intro i j eq
  have d := selected_law p b e i j
  rw [eq,selected_law,div_left_inj' (by exact_mod_cast NeZero.ne n),
    add_right_inj,mul_right_inj' (Complex.ofReal_ne_zero.mpr a.ne'),Complex.ofReal_inj] at d
  exact (peak i j).mp (by rw [commonLaw,commonLaw,d])

def synchronizations (p : ℝ) (n q : ℕ) [NeZero n] [Fact (2 < n)] [NeZero q] : Set ℝ :=
  {r | ∃ P Q : Dial n q, Follows (givenAt p P) ∧ Function.Injective (givenAt p P) ∧
    r = success p P Q}

include e
theorem best_guess (a : 0 ≤ p) (d : p ≤ 1) :
    IsGreatest (synchronizations p n q) ((1+max p (1-p))/n) := by
  have k : ∃ s, fraction p s = max p (1-p) := by
    rcases le_total p (1-p) with h|h
    · exact ⟨true,(max_eq_right h).symm⟩
    exact ⟨false,(max_eq_left h).symm⟩
  obtain ⟨s,w⟩ := k
  constructor
  · have z : 0 < fraction p s := by
      rw [w]
      linarith [le_max_left p (1-p),le_max_right p (1-p)]
    refine ⟨tuned s e,tuned s e,matched_orbit p s e,selected_injective p s e z,?_⟩
    rw [matched_score,w]
  rintro r ⟨P,Q,h,_,rfl⟩
  exact guess_bound p P Q e h a d

theorem limits (a : 0 ≤ p) (d : p ≤ 1) (P Q : Dial n q) (h : Follows (givenAt p P)) :
    (∀ t, (∑ j, Q.outcome j (unscaled p P t)) = 1/n) ∧
    success p P Q ≤ (1+max p (1-p))/n :=
  ⟨fair_first p P Q e h,guess_bound p P Q e h a d⟩

end ClockNetwork.Resonance
