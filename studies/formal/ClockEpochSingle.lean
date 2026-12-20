import Formal.ClockEpochLate

/-!
A single signed preparation cannot carry guaranteed
direction under an unknown real origin. This includes
finite random choices of delay and binary readout, and
the origin may be required to be arbitrarily late.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Epoch
open Readout Resonance Register Offset Apparatus Grouped

open ExchangeRead EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

variable {u : J → ℝ}

theorem all_one (h : Removes F u) (ρ : Mat Z) (T : Operator Z) (v w : ℝ) :
    ∑ k, (BinaryStates.probability T (shifted F ρ (u k + v)) -
      BinaryStates.probability T (shifted F ρ (u k + w))) = 0 := by
  have e : ∀ k t, shifted F ρ (u k + t) =
      rotate (ExchangeRead.phase F (u k)) (shifted F ρ t) := by
    intro k t
    rw [add_comm,← compose];rfl
  simp only [e,average_diff]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases g : F j = F i
  · simp [entry,angle,g]
  rw [h j i g,zero_mul,mul_zero,Complex.zero_re]

theorem single (w : J → ℝ) (r : ∑ j, w j = 1) (T : J → Operator Z)
    (F : Z → ℝ) (ρ : Mat Z) (c : ℝ) (s : J → ℝ) :
    ∃ t ≥ c,
      (∑ j, w j * (ExchangeRead.single (T j) F ρ t (s j) true +
        ExchangeRead.single (T j) F ρ t (s j) false)/2) ≤ 1/2 ∧
      ∃ f, (∑ j, w j * ExchangeRead.single (T j) F ρ t (s j) f) ≤ 1/2 := by
  obtain ⟨I,_,_,v,z,l⟩ := late F c
  let g := fun (k : I) (j : J) =>
    BinaryStates.probability (T j) (shifted F ρ (v k+s j)) -
    BinaryStates.probability (T j) (shifted F ρ (v k+ -s j))
  have a : ∑ k, ∑ j, w j * g k j ≤ (Fintype.card I:ℝ)*0 := by
    rw [sum_comm,mul_zero]
    exact le_of_eq (sum_eq_zero fun j _ => by rw [← mul_sum];unfold g;rw [all_one l,mul_zero])
  obtain ⟨k,h⟩ := some_le (g:=fun k => ∑ j, w j * g k j) a
  refine ⟨v k,z k,?_⟩
  simp only [ExchangeRead.single,ToneRead.signed,Bool.false_eq_true,if_false,if_true]
  simp only [g,mul_sub,sum_sub_distrib] at h
  constructor
  · simp only [← sum_div,mul_add,mul_sub,mul_one,sum_sub_distrib,sum_add_distrib,r]
    linarith
  by_contra! b
  have p := b false
  have q := b true
  simp only [Bool.false_eq_true,if_false,if_true,mul_sub,mul_one,sum_sub_distrib,r] at p q
  linarith

end ClockNetwork.Epoch
