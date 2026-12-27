import Formal.ClockAbstainFeasible

/-!
The test depends on the source only through which
coherences saturate positivity. Diagonal phases leave
these data unchanged. Every conclusive answer is correct,
and the exact rate is the same for both signs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Abstain
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead BinaryStates BinarySign EnergyShell Selection Witness Real
open Frozen (pop)
open scoped ComplexConjugate
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {T : Operator Z} {U : Bool → Operator Z}
variable {M : Operator (Z × Z)} {V : Bool → Operator (Z × Z)} {x y : Z × Z}

variable {d : Z → ℂ}

omit [Fintype Z] in
theorem fixed (p : UnitPhases d) (ρ : Mat Z) (x : Z × Z) :
    population (rotate d ρ) x = population ρ x ∧ strength (rotate d ρ) x = strength ρ x := by
  have e : ∀ i, pop (rotate d ρ) i = pop ρ i := by
    intro i
    rw [Frozen.pop,Frozen.pop,rotate,mul_right_comm,unit_cancel p,one_mul]
  simp [population,strength,e,rotate,p _]

omit [Fintype Z] in
theorem coefficient (h : ExchangeRead.Stationary H ρ) (F : Z → ℝ) (s : ℝ) (f : Bool)
    (x : Z × Z) :
    reading (population ρ x) (strength ρ x) (amount H F ρ s x) (entry H F ρ s f x)
      (step F s f x) = reward F ρ s x ∧
    reading (population ρ x) (strength ρ x) (amount H F ρ s x) (entry H F ρ s f x)
      (step F s (!f) x) = 0 := by
  rw [entry,amount,undo,reward]
  by_cases b : Enabled H ρ x
  · rw [if_pos b,b.2]
    refine ⟨?_,wrong _ _ (unit F s f x)⟩
    have e := achieves (population ρ x) (unit F s f x)
    cases f <;> simpa only [step,Bool.false_eq_true,if_false,if_true,scale,cap,
      Complex.conj_re] using e
  rw [if_neg b]
  by_cases e : strength ρ x = population ρ x
  · have g : ρ x.1 x.2 = 0 := by
      by_contra p
      exact b ⟨h _ _ p,e⟩
    have m : population ρ x = 0 := by rw [← e,strength,g];simp
    simp [reading,cap,e,m]
  simp [reading,cap,e]

theorem outcomes (h : State ρ) (a : ExchangeRead.Stationary H ρ) (p : UnitPhases d)
    (F : Z → ℝ) (t s : ℝ) (f : Bool) :
    answer (test H F ρ s) F (rotate d ρ) t s f f = rate F ρ s ∧
    answer (test H F ρ s) F (rotate d ρ) t s f (!f) = 0 := by
  simp only [answer,test,born _ _ (rotate_state h p),(fun x => (fixed p ρ x).1),
    (fun x => (fixed p ρ x).2),rate]
  exact ⟨sum_congr rfl fun x _ => (coefficient a F s f x).1,
    sum_eq_zero fun x _ => (coefficient a F s f x).2⟩

theorem minimax (h : State ρ) (a : ExchangeRead.Stationary H ρ) (F : Z → ℝ) (t s : ℝ) :
    let V := test H F ρ s
    (Reservoir.POVM (record V) ∧ (∀ k, Legal H (record V k)) ∧ Certain V F ρ t s ∧
      ∀ d, UnitPhases d → ∀ f, answer V F (rotate d ρ) t s f f = rate F ρ s) ∧
    ∀ U, Device U → Certain U F ρ t s → ∃ d, UnitPhases d ∧
      fair U F (rotate d ρ) t s ≤ rate F ρ s ∧
      ∃ f, answer U F (rotate d ρ) t s f f ≤ rate F ρ s :=
  ⟨⟨proper.mp (device h H F s),all_laws H F ρ s,fun _ p f => (outcomes h a p F t s f).2,
    fun _ p f => (outcomes h a p F t s f).1⟩,fun _ g r => upper h g r⟩

end ClockNetwork.Abstain
