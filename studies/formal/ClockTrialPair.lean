import Formal.ClockSplitTrial
import Formal.ClockHeightLimit

/-!
Explicit normalized families with a flat distribution over seed labels.
The side-copy experiment has exactly the same energy as the coherent
trial and loses the entire exchange.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped Real
omit [NeZero n] [NeZero q] [Fact (2 < n)] in
def seed (n q : ℕ) (m : ℝ) (_ : Wall.Index n q) :=
  ((√m : ℂ)⁻¹ * Wall.base q) * Wall.base n

omit [Fact (2 < n)] in
theorem unit_seed {m : ℝ} (p : 0 < m) :
    weight (seed n q m) = 1 / m := by
  have a : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have b : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [weight,Fintype.sum_prod_type]
  simp only [seed,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    Complex.normSq_mul,Wall.base,Complex.normSq_inv,Complex.normSq_ofReal,← sq,
    Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt p.le]
  field_simp

def ideal (n q : ℕ) [NeZero n] [Fact (2 < n)] : Wave n q :=
  fill (seed n q (Circle.multiplicity n))

def trial (n q : ℕ) [NeZero n] [Fact (2 < n)] :=
  climbed (seed n q (normFactor n))

variable (e : (n:ZMod q) ≠ 0) (S : Split n)
def choice (b : Bool) := climbed (part S (seed n q (normFactor n)) b)
include e

theorem ideal_unit :
    weight (ideal n q) = 1 ∧ Wall.energy (fixed (graph n)) (ideal n q) = 0 := by
  have p := multiplicity_pos n
  constructor
  · rw [ideal,mass e,unit_seed p,mul_one_div,div_self p.ne']
  rw [ideal,fill,Wall.mode_energy _ e]
  simp [Wall.kinetic,weight,Wall.delta,seed]

theorem trial_unit :
    weight (trial n q) = 1 ∧ Wall.energy (fixed (graph n)) (trial n q) = expenseRatio n := by
  have p := norm_pos (n:=n) Fact.out
  constructor
  · rw [trial,measured e,unit_seed p,mul_one_div,div_self p.ne']
  rw [trial,paid e,unit_seed p,mul_one_div,expenseRatio]

theorem experiment :
    (∑ b, weight (choice (q:=q) S b)) = 1 ∧
    (∑ b, Wall.energy (fixed (graph n)) (choice (q:=q) S b)) = expenseRatio n ∧
    (∑ b, reading S (choice (q:=q) S b)) = √2 ∧
    (∀ z, (∑ b, Complex.normSq (choice S b z)) = Complex.normSq (trial n q z)) := by
  have h := norm_pos (n:=n) Fact.out
  unfold choice trial
  rw [copied_mass e,copied_cost e,copied_score e,unit_seed h,mul_one_div,
    div_self h.ne',mul_one_div,mul_one,expenseRatio]
  exact ⟨rfl,rfl,rfl,diagonal S _⟩

end ClockNetwork.Layer
