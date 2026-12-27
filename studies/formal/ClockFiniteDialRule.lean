import Formal.ClockFiniteDialCompress

/-!
A clock rule prescribes positive probabilities and time labels.
Its phases cancel between any two different energy levels.
One orientation of each gap suffices.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {G I A : Type} [Fintype G] [Fintype A]
variable {E : I → ℝ} {a : ℝ} {ω : G → ℝ}

open scoped ComplexConjugate

def Covers (E : I → ℝ) (a : ℝ) (ω : G → ℝ) :=
  ∀ i j, i ≠ j → ∃ g, ω g = a*(E i-E j) ∨ ω g = -(a*(E i-E j))

structure Rule (E : I → ℝ) (a : ℝ) (A : Type) [Fintype A] where
  time : A → ℝ
  prob : A → ℝ
  positive : ∀ i, 0 < prob i
  total : ∑ i, prob i = 1
  zero : ∀ i j, i ≠ j → ∑ k, (prob k:ℂ) * rotation (a*(E i-E j)) (time k) = 0

theorem Sample.both (D : Sample ω A) (g : G) :
    ∑ k, (D.prob k:ℂ) * rotation (-(ω g)) (D.time k) = 0 := by
  have e := congrArg (conj : ℂ → ℂ) (D.zero g)
  simpa only [map_sum,map_mul,Complex.conj_ofReal,flip_time,map_zero] using e

def Sample.rule (D : Sample ω A) (h : Covers E a ω) : Rule E a A where
  time := D.time
  prob := D.prob
  positive := D.positive
  total := D.total
  zero i j m := by
    obtain ⟨g,hg|hg⟩ := h i j m
    · rw [← hg]
      exact D.zero g
    have r := D.both g
    rwa [hg,neg_neg] at r

theorem finite (d : Covers E a ω) (h : ∀ g, ω g ≠ 0) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule E a A), Fintype.card A ≤ 2*Fintype.card G+1 ∧
      Function.Injective R.time ∧ ∀ k, R.time k ∈ Set.Icc 0 (length ω univ) := by
  obtain ⟨L,f,⟨D⟩,b⟩ := compress ω h
  exact ⟨L,f,D.rule d,b,D.distinct,D.window⟩

end ClockNetwork.FiniteDial
