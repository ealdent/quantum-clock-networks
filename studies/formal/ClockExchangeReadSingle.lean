import Formal.ClockExchangeReadMinimax

/-!
One preparation cannot carry this guaranteed direction
signal. Averaging over the same finite phase choices
erases every off-diagonal entry. Even a finite lottery
of offsets and effects has an unfavorable phase choice.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ExchangeRead
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness Real
open scoped ComplexConjugate Kronecker
variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
variable {H F : Z → ℝ} {t s : ℝ} {f : Bool} {ρ σ : Mat Z}
variable {i j : Z} {M : Operator (Z × Z)}

theorem erase (e : i ≠ j) :
    multiplier (code : Key Z → Z → ℂ) i j = 0 := by
  have u : spot i i ≠ spot i j := by
    intro r
    have p := congrArg Complex.im r
    simp [spot,e] at p
  refine cancel (bump i) i j (nontrivial (unit_spot i) u) fun k => ?_
  rw [next_code,next_code,map_mul,mul_mul_mul_comm]

theorem single_sum (T : Operator Z) (F : Z → ℝ) (ρ : Mat Z) (t u : ℝ) :
    ∑ k : Key Z, (BinaryStates.probability T (shifted F (rotate (code k) ρ) t) -
         BinaryStates.probability T (shifted F (rotate (code k) ρ) u)) = 0 := by
  simp only [move_rotate,average_diff]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  by_cases b : j=i
  · subst j
    simp [entry,angle]
  rw [erase b,zero_mul,mul_zero,Complex.zero_re]

def single (T : Operator Z) (F : Z → ℝ) (ρ : Mat Z) (t s : ℝ) (f : Bool) :=
  let p := BinaryStates.probability T (shifted F ρ (t + ToneRead.signed f s))
  if f then p else 1-p

theorem one_copy (w : J → ℝ) (r : ∑ j, w j = 1) (T : J → Operator Z)
    (F : Z → ℝ) (ρ : Mat Z) (t : ℝ) (s : J → ℝ) :
    ∃ d, UnitPhases d ∧
      (∑ j, w j * (single (T j) F (rotate d ρ) t (s j) true +
        single (T j) F (rotate d ρ) t (s j) false)/2) ≤ 1/2 ∧
      ∃ f, (∑ j, w j * single (T j) F (rotate d ρ) t (s j) f) ≤ 1/2 := by
  let g := fun (k : Key Z) (j : J) =>
    BinaryStates.probability (T j) (shifted F (rotate (code k) ρ) (t+s j)) -
    BinaryStates.probability (T j) (shifted F (rotate (code k) ρ) (t+ -s j))
  have a : ∑ k, ∑ j, w j * g k j ≤ (Fintype.card (Key Z):ℝ)*0 := by
    rw [sum_comm,mul_zero]
    exact le_of_eq (sum_eq_zero fun j _ => by rw [← mul_sum];unfold g;rw [single_sum,mul_zero])
  obtain ⟨k,h⟩ := some_le (g:=fun k => ∑ j, w j * g k j) a
  refine ⟨code k,unit_code k,?_⟩
  simp only [single,ToneRead.signed,Bool.false_eq_true,if_false,if_true]
  simp only [g,mul_sub,sum_sub_distrib] at h
  constructor
  · simp only [← sum_div,mul_add,mul_sub,mul_one,sum_sub_distrib,sum_add_distrib,r]
    linarith
  by_contra! u
  have b := u false
  have c := u true
  simp only [Bool.false_eq_true,if_false,if_true,mul_sub,mul_one,sum_sub_distrib,r] at b c
  linarith

end ClockNetwork.ExchangeRead
