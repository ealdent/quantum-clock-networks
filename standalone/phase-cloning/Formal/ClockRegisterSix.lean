import Formal.ClockStanding
import Formal.ClockRegisterMinimum
import Formal.ClockRegisterNoise

/-!
Six distinguishable ticks use five two-level rings per bank.
Both the invariant test and the capacity bound are stated on
the same unrestricted wall network.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate

variable (e : (n:ZMod q) ≠ 0)
variable (d : ℕ) [NeZero d]

set_option synthInstance.maxSize 256

theorem minimum_physical :
    IsLeast (enough (standing e) d) (d-1) :=
  minimum _ ring_sym spacing_pos

theorem test_physical :
    Invariant (independentOp (copies (ringOp n q) (Slots d)))
      (comparison (standing e) d).detector :=
  comparison_invariant _ ring_sym

theorem reading_reversal (t : ZMod d) (x : Bank d (Basis n q)) :
    conj ((readA (standing e) d).vec t x) = (readA (standing e) d).vec (-t) x ∧
    conj ((readB (standing e) d).vec t x) = (readB (standing e) d).vec (-t) x := by
  constructor
  · simp only [readA,direct,left,expand,map_sum,map_mul,real_product,← four_neg]
  simp only [readB,inverse,right,expand,map_sum,map_mul,real_product,← four_neg]

section
local instance : Fact (2 < 6) := ⟨by decide⟩

def sixBanks := standing (n:=6) (q:=4) (by decide)
theorem five_needed :
    IsLeast (enough sixBanks 6) 5 :=
  minimum_physical (n:=6) (q:=4) (by decide) 6

theorem six_labels (i j : ZMod 6) :
    (readB sixBanks 6).detector.outcome j
      ((readA sixBanks 6).detector.post i (Function.curry (prepared sixBanks 6))) =
        if i = j then 1/6 else 0 := by
  rw [readings]
  norm_num

theorem six_offset :
    Invariant (independentOp (copies (ringOp 6 4) (Fin 5))) (comparison sixBanks 6).detector :=
  comparison_invariant _ ring_sym

theorem five_level_bound (Q : Meter 6 (Fin 4 → Basis 6 4)) (τ : ZMod 6 → ℝ)
    (u : ℝ → (Fin 4 → Basis 6 4) → ℂ) (p : Supported sixBanks (u 0)) (a : weight (u 0) = 1)
    (k : Schrodinger (copies (ringOp 6 4) (Fin 4)) u) :
    correct Q (fun t => u (τ t)) ≤ 5/6 := by
  have z := ring_bound sixBanks ring_sym u Q τ p a k
  norm_num at z
  exact z

end

end ClockNetwork.Register
