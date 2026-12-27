import Formal.ClockDualToneBranch

/-!
Induct over arbitrary finite binary query trees. The
test statistic at the end is the event of reporting true.
No independence of the chosen settings is assumed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DualTone
open Readout Resonance Register Offset Apparatus Grouped

open Real
variable {x r β t v s ε : ℝ} {k : ℤ} {p q : ℕ}
open ClockTrials
variable {u : ℝ} {j f : Bool}
variable {δ : ℝ}
variable {n : ℕ}
variable {a b A B c D : ℝ} {z : ℝ}
variable {J : Type} {w y : Table J} {F : Law J Bool}

theorem probability (h : Tree n F) (l : Valid w) :
    F w true ∈ Set.Icc (0:ℝ) 1 :=
  ⟨h.nonnegative l _,(le_add_of_nonneg_right (h.nonnegative l false)).trans
    (h.conflict l (Ne.symm Bool.false_ne_true))⟩

theorem accumulated (h : Tree n F) (l : Valid w) (k : Valid y)
    (a : z ∈ Set.Icc (0:ℝ) 1) (g : ∀ j s, z ≤ affinity (w j s) (y j s)) :
    z^n ≤ affinity (F w true) (F y true) := by
  induction h with
  | wait => simp [affinity]
  | done b => cases b <;> simp [report,affinity]
  | @ask j s m n A B p q r t =>
    rw [pow_succ',ClockTrials.step,ClockTrials.step]
    refine (mul_le_mul_of_nonneg_right (g j s) (pow_nonneg a.1 _)).trans ?_
    exact branch (l j s) (k j s) (probability p l) (probability p k)
      (probability q l) (probability q k)
      ((pow_le_pow_of_le_one a.1 a.2 (le_max_left m n)).trans r)
      ((pow_le_pow_of_le_one a.1 a.2 (le_max_right m n)).trans t)
  | @coin b hb m n A B p q r t =>
    rw [ClockTrials.step,ClockTrials.step]
    conv => lhs; rw [← one_mul (z ^ _),← self hb]
    exact branch hb hb (probability p l) (probability p k)
      (probability q l) (probability q k)
      ((pow_le_pow_of_le_one a.1 a.2 (le_max_left m n)).trans r)
      ((pow_le_pow_of_le_one a.1 a.2 (le_max_right m n)).trans t)

theorem limit (h : Tree n F) (l : Valid w) (k : Valid y)
    (a : z ∈ Set.Icc (0:ℝ) 1) (g : ∀ j s, z ≤ affinity (w j s) (y j s))
    (d : ε ≤ 1/2) (e : 1-ε ≤ F w true) (b : 1-ε ≤ F y false) :
    (z^n)^2 ≤ 4*ε*(1-ε) := by
  have u : F y true ≤ ε := by linarith [h.conflict k Bool.false_ne_true]
  exact (pow_le_pow_left₀ (pow_nonneg a.1 _) (accumulated h l k a g) 2).trans
    (overlaps (probability h l) (probability h k) d e u)

end ClockNetwork.DualTone
