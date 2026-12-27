import Formal.ClockDualToneSeparation

/-!
The sharp error condition is strict for closed error balls.
Their midpoint is itself an admissible probability table,
so the obstruction also works inside the range [0,1].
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

theorem admissible (r β t : ℝ) (f : Bool) : Valid (data r β t f) :=
  ClockTrials.valid (valid r β) (t,f)

theorem overlapping (a : Robust r β ε) (t u : ℝ) :
    ¬ ∀ j s, |data r β t true j s - data r β u false j s| ≤ 2*ε := by
  intro g
  obtain ⟨z,b,w,v⟩ := halfway _ _ (admissible r β t true) (admissible r β u false) g
  obtain ⟨D,d⟩ := a
  exact Bool.false_ne_true ((d u false z b v).symm.trans (d t true z b w))

theorem robust_iff (d : 0 < r) :
    Robust r β ε ↔ ∀ x, 2*ε < sin (miss r β x) := by
  constructor
  · intro a x
    by_contra! l
    apply overlapping a x x
    intro j s
    apply (cap ..).trans
    rwa [add_self_div_two]
  intro v
  refine ⟨fun z => decide (∃ t, fits z (data r β t true) ε),fun t f z _ l => ?_⟩
  cases f
  · refine decide_eq_false fun ⟨u,g⟩ => ?_
    obtain ⟨j,s,w⟩ := peak d β u t
    apply (v ((u+t)/2)).not_ge
    rw [← w,two_mul]
    apply (abs_sub_le _ (z j s) _).trans
    rw [abs_sub_comm (data ..)]
    exact add_le_add (g j s) (l j s)
  exact decide_eq_true ⟨t,l⟩

theorem Minimum.robust (a : Minimum r β δ) (d : 0 < r) :
    Robust r β ε ↔ 2*ε < sin δ := by
  rw [robust_iff d]
  refine ⟨fun x => ?_,fun y t => y.trans_le
    (increasing a.range (miss_range ..) (a.1 t))⟩
  obtain ⟨t,rfl⟩ := a.2
  exact x t

theorem optimum (b : 0 < p) (d : 0 < q) (h : p.Coprime q) (β ε : ℝ) :
    Robust ((p:ℝ)/q) β ε ↔
      ε < sin (angle (q*β)/((p:ℝ)+q))/2 := by
  rw [(rational h d β).robust (by positivity),lt_div_iff₀' (by norm_num)]
  rfl

end ClockNetwork.DualTone
