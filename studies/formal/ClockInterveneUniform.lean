import Formal.ClockInterveneTwoObservers

/-! Complete the minimax comparison. Equal populations and no
coherences give the nearest independent stationary model for both
the worst question pair and the average over fair private choices. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def uniformPair (i j : Pair) := diagOne i j / 4
def blank := tensor uniformPair uniformPair

theorem uniform_ok : State uniformPair := by
  constructor
  · norm_num [total,uniformPair,diagOne]
  refine ⟨Pair,inferInstance,fun i k => diagOne i k / 2,?_⟩
  intro i j
  simp [uniformPair,diagOne,div_eq_mul_inv,ite_mul]
  split_ifs <;> simp_all
  norm_num [map_ofNat]

theorem uniform_fixed : Invariant energy uniformPair := by
  intro i j e
  have m : i ≠ j := fun t => e (by rw [t])
  simp [uniformPair,diagOne,m]

theorem blank_count (a b r s : Bool) : count blank a b r s = 1/4 := by
  have h : Balanced blank := by
    intro i j m
    by_cases k : i.1 = j.1
    · simp [k]
    simp [blank,tensor,withProgram,uniformPair,diagOne,k] at m
  rw [count_formula (ρ := blank) (tensor_state uniform_ok uniform_ok) h,four_terms]
  norm_num [signal,slot,blank,tensor,withProgram,uniformPair,diagOne,low,high,up,down,flip]

theorem blank_radius (a b : Bool) : radius target blank a b = if a = b then 1/4 else 0 := by
  simp only [radius,Fintype.sum_bool,blank_count,target,twin_count]
  cases a <;> cases b <;> norm_num [wave,sgn,div_ofNat_re]

def average (ρ σ : Table Box) := (∑ a, ∑ b, radius ρ σ a b) / 4

theorem sharp_radii : State blank ∧ Independent blank ∧ Invariant whole blank ∧
    (∀ a b, radius target blank a b ≤ 1/4) ∧ average target blank = 1/8 := by
  refine ⟨tensor_state uniform_ok uniform_ok,prepared uniform_ok uniform_ok,
    tensor_fixed uniform_fixed uniform_fixed,?_,?_⟩
  · intro a b
    rw [blank_radius]
    split <;> norm_num
  norm_num [average,Fintype.sum_bool,blank_radius]

theorem both_floors {ρ : Table Box} (h : State ρ) (s : Independent ρ) (u : Invariant whole ρ) :
    (∀ ε, (∀ a b, radius target ρ a b ≤ ε) → 1/4 ≤ ε) ∧
    1/8 ≤ average target ρ := by
  have m (a b : Bool) := event_to_table target ρ target_optimal.1 h a b
  constructor
  · exact fun _ k => exclusion u s rate fun a b => (m a b).trans (k a b)
  have x := m false false
  have y := m true true
  rw [target_table] at x
  rw [target_table,same_input u s] at y
  norm_num only [if_true,if_false,Bool.false_eq_true] at x y
  simp only [average,Fintype.sum_bool]
  linarith [(abs_le.mp x).2,(abs_le.mp y).1,(abs_nonneg _).trans (m false true),
    (abs_nonneg _).trans (m true false)]

end ClockNetwork.Intervene.PairTest
