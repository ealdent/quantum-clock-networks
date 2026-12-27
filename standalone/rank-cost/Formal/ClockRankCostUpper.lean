import Formal.ClockRankCostApparatus

/-!
Choose the ladder length once for each accuracy. Counting all
distinct reference energies after compression gives a power of
the square root even when the rational rank is odd.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RankCost
open Readout Resonance Register Offset Apparatus Grouped

open Storage
variable {X : Type} [Fintype X] {H P : Operator X}

open Reservoir

theorem length_cost {ε : ℝ} (l : 0 < ε) :
    (Reservoir.length 2 (2*ε):ℝ) * Real.sqrt ε ≤ Real.sqrt 10 := by
  apply Real.le_sqrt_of_sq_le
  have h : (Reservoir.length 2 (2*ε):ℝ) ≤ Real.sqrt (target 2 (2*ε)) :=
    Nat.floor_le (Real.sqrt_nonneg _)
  have z := pow_le_pow_left₀ (by positivity) h 2
  rw [Real.sq_sqrt (by unfold target; positivity),target,le_div_iff₀ (by positivity)] at z
  rw [mul_pow,Real.sq_sqrt l.le]
  push_cast at z
  linarith only [z]

theorem upper (s : SymmetricOp H) (b : Sharp P) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 →
      ∃ n ∈ sizes H P ε, (n:ℝ) * (Real.sqrt ε)^rank H P ≤ C := by
  obtain ⟨F,K,I,i,E,h,f,k,w,c,⟨B⟩,d⟩ := RankCost.split s P
  obtain ⟨u,a,t⟩ := integral s E d
  refine ⟨((2*(width a:ℝ)+1) * Real.sqrt 10)^rank H P,by positivity,?_⟩
  intro ε l e
  have p : 0 < 2*ε := by positivity
  have q : 2*ε ≤ 1 := by linarith
  let n := Reservoir.length 2 (2*ε)
  letI : NeZero n := ⟨(length_pos 2 _ p q).ne'⟩
  have r := build n E B h s f k w b c
  have g := Storage.widen r (show Reservoir.error n 2/2 ≤ ε by
    linarith only [(tolerance 2 (2*ε) p q).1])
  refine ⟨_,eligible _ g,?_⟩
  have j := number a u t n
  rw [Fintype.card_fin] at j
  have y : (Fintype.card (Values n E):ℝ) ≤ ((2*(width a:ℝ)+1)*(n:ℝ))^rank H P := by
    exact_mod_cast j
  refine (mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ (Real.sqrt ε)^rank H P)).trans ?_
  rw [← mul_pow,mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (length_cost l)
    (by positivity)) _

end ClockNetwork.RankCost
