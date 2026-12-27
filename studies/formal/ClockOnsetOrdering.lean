import Formal.ClockOnsetUniform

/-!
Arrange one full earlier measurement between the other
measurement's early labels and the cutoff. The two groups and
the target can then be recognized from the time alone.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Onset
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum Storage Density
open scoped ComplexConjugate
namespace Past
variable {A Y : Type} [Fintype A] [Fintype Y] {a t z : ℝ}

theorem earlier_rule (h : a ≠ 0) (z : ℝ) :
    ∃ (A : Type) (_ : Fintype A) (R : Rule levels a A), Fintype.card A ≤ 745 ∧
      Function.Injective R.time ∧ ∀ i, R.time i < z := by
  obtain ⟨A,m,S,b,d,o⟩ := clock_rule h
  let c := z - FiniteDial.length (gap a) univ - 1
  refine ⟨A,m,⟨fun i => S.time i + c,S.prob,S.positive,S.total,?_⟩,b,?_,?_⟩
  · intro i j p
    simp_rw [Onset.shift,← mul_assoc,← sum_mul,S.zero i j p,zero_mul]
  · exact fun _ _ e => d (add_right_cancel e)
  intro i
  change S.time i + c < z
  unfold c
  linarith [(o i).2]

structure Arrangement (a t z : ℝ) (A Y : Type) [Fintype A] [Fintype Y] where
  base : Rule levels a A
  D : Echo a t Y
  split : ℝ
  first : ∀ i, D.time i < split
  middle : ∀ i, split ≤ base.time i
  last : ∀ i, base.time i < z
  sep : split ≤ z
  order : z ≤ t
  injective : Function.Injective base.time

theorem arrange (h : a ≠ 0) (v : z ≤ t) :
    ∃ (A Y : Type) (_ : Fintype A) (_ : Fintype Y) (_ : Arrangement a t z A Y),
      Fintype.card (A ⊕ Option Y) ≤ 1491 := by
  obtain ⟨A,m,S,b,d,o⟩ := earlier_rule h z
  obtain ⟨s,p⟩ := (Set.finite_range S.time).bddBelow
  obtain ⟨Y,f,D,k,l⟩ := echo h t (min s z)
  refine ⟨A,Y,m,f,⟨S,D,min s z,l,fun i => (min_le_left _ _).trans (p (Set.mem_range_self i)),
    o,min_le_right _ _,v,d⟩,?_⟩
  rw [Fintype.card_sum,Fintype.card_option]
  omega

end Past

end ClockNetwork.Onset
