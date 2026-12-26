import Formal.ClockResponseSum

/-!
No local readout commuting with its own Hamiltonian can guess
a fair label from samples of one orbit better than chance. This
statement allows arbitrary sampling times and degenerate levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

def correct (Q : Meter d X) (u : ZMod d → X → ℂ) :=
  (∑ t, (Q.effect t (u t) (u t)).re) / d

theorem chance {K : Type} [Fintype K] (G : Operator X) (v : K → X → ℂ) (r : K → ℝ)
    (c : K → ℂ) (e : ∀ i, Eigen G (r i) (v i)) (a : weight (expand v c) = 1)
    (τ : ZMod d → ℝ) (Q : Meter d X) (h : Invariant G Q) :
    correct Q (fun t => run v r c (τ t)) = 1 / d := by
  simp only [correct,fixed_expectation _ _ _ h r e,← Complex.re_sum,Q.total,dot_self,
    a,Complex.ofReal_re]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ) (h : 0 < δ)
variable (Q : Meter d (Bank d X))
include h
theorem blind (m : Invariant (copies G (Slots d)) Q) (t j : ZMod d) :
    Q.outcome j (conditionedMatrix (readA P d) (prepared P d) t) =
      Q.outcome j (densityB P d 0) := by
  rw [second_tick P t h,densityB,densityB,Meter.pure,Meter.pure]
  unfold waveB pathAt
  rw [
    fixed_expectation _ _ _ m _ (fun i => right_energy i P),at_zero]

theorem local_bound (m : Invariant (copies G (Slots d)) Q) :
    (∑ t, (Q.outcome t (conditionedMatrix (readA P d) (prepared P d) t)).re) / d =
      1/(d:ℝ) := by
  simp only [blind P h Q m,densityB,Meter.pure,← Complex.re_sum,Q.total,dot_self,waveB,
    path_unit,Complex.ofReal_re]

theorem needs_phase (p : 1 < d) :
    ¬ Invariant (copies G (Slots d)) (readB P d).detector := by
  intro s
  have a := local_bound P h _ s
  have diag (t : ZMod d) :
      (readB P d).detector.outcome t (conditionedMatrix (readA P d) (prepared P d) t) = 1 := by
    rw [readA,readB,prepared,perfect,if_pos rfl]
  simp only [diag,Complex.one_re,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one] at a
  rw [div_left_inj' (by exact_mod_cast NeZero.ne d)] at a
  exact (show 1 < (d:ℝ) by exact_mod_cast p).ne a.symm

end ClockNetwork.Register
