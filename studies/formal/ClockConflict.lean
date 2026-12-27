import Formal.ClockShared

/-!
Two independent diagrams can require opposite routes. A fully joint
controller that returns the OR of the incoming bits over both trials
on both outputs is overnormalised. Common-diagram trials have no such
obstruction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reuse

variable {V T B : Type}

open Relation Token

variable {X : Type} [Fintype X]

def both (r : X → V → V → Prop) (x : X × X) : Wires V Bool :=
  fun b => if b then r x.2 else r x.1

def probability (μ : X → ℝ) (P : X → Prop) := ∑ x, if P x then μ x else 0

def route (μ : X → ℝ) (r : X → V → V → Prop) (i j : V) :=
  probability μ (fun x => TransGen (r x) i j)

def separate (μ : X → ℝ) (x : X × X) := μ x.1 * μ x.2

omit [Fintype X] in
theorem clash {r : X → V → V → Prop} {x : X × X} {i j : V}
    (a : TransGen (r x.1) i j) (b : TransGen (r x.2) j i) :
    ¬WellFounded (edge (both r x)) := by
  have l (c d) (h : r x.1 c d) : edge (both r x) c d := ⟨false,h⟩
  have k (c d) (h : r x.2 c d) : edge (both r x) c d := ⟨true,h⟩
  exact impossible (a.mono l) (b.mono k)

theorem product_event (μ : X → ℝ) (P Q : X → Prop) :
    probability (separate μ) (fun x => P x.1 ∧ Q x.2) = probability μ P * probability μ Q := by
  rw [probability,Fintype.sum_prod_type,probability,probability,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by
    by_cases a : P i <;> by_cases b : Q j <;> simp [a,b,separate]

variable [Fintype V] [DecidableEq V]

theorem independent_lower (μ : X → ℝ) (nn : ∀ x, 0 ≤ μ x) (tot : ∑ x, μ x = 1)
    (r : X → V → V → Prop) (i j : V) :
    1 + route μ r i j * route μ r j i ≤ score (separate μ) (both r) (broadcast V Bool) := by
  have p : ∑ x, separate μ x = 1 := by simp [separate,Fintype.sum_prod_type,← mul_sum,tot]
  rw [route,route,← product_event]
  exact defect _ _ (fun _ => mul_nonneg (nn _) (nn _)) p _ (fun _ h => clash h.1 h.2)

def uniform (X : Type) [Fintype X] (_ : X) : ℝ := 1 / Fintype.card X

theorem uniform_nn (x : X) : 0 ≤ uniform X x := by unfold uniform; positivity

theorem uniform_sum [Nonempty X] : ∑ x, uniform X x = 1 := by
  have p : (Fintype.card X:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := X)).ne'
  unfold uniform
  rw [sum_const,card_univ,nsmul_eq_mul,one_div,mul_inv_cancel₀ p]

theorem uniform_count (P : X → Prop) : probability (uniform X) P =
    ((∑ x, if P x then 1 else 0 : ℕ) : ℝ) / Fintype.card X := by
  simp only [probability,uniform,div_eq_mul_inv,one_mul,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
  exact sum_congr rfl fun i _ => by split <;> simp

variable {G : SimpleGraph V}

def wires (G : SimpleGraph V) (z : Pattern G) := arrows z.val.2

theorem frequency (q : Track G) {i j : V} (e : i ≠ j) :
    route (uniform (Pattern G)) (wires G) i j =
      Token.chance (Circle.relay G i true) (fun a => sent a.2 j = some true) := by
  rw [route,uniform_count,sample q]
  have c : Fintype.card (Pattern G) = Token.count (fixed G) :=
    (Circle.count_via (fixed G) (Equiv.refl (Pattern G))).symm
  rw [c]
  congr 2
  refine sum_congr rfl fun z _ => ?_
  simp only [wires,sampled_route q z e]

theorem excess (q : Track G) [Nonempty V] {i j : V} (e : i ≠ j) :
    1 + Token.chance (Circle.relay G i true) (fun a => sent a.2 j = some true) *
        Token.chance (Circle.relay G j true) (fun a => sent a.2 i = some true) ≤
      score (separate (uniform (Pattern G))) (both (wires G)) (broadcast V Bool) := by
  haveI : Nonempty (Pattern G) := ⟨⟨(Classical.arbitrary V,_),valid_blank _ _⟩⟩
  rw [← frequency q e,← frequency q e.symm]
  exact independent_lower _ uniform_nn uniform_sum _ _ _

omit [Fintype V] [DecidableEq V] in
theorem independent_fails {n : ℕ} [NeZero n] [Fact (2 < n)] {i j : ZMod n} (e : i ≠ j) :
    1 + Circle.fraction n (Circle.pos i j) * Circle.fraction n (Circle.pos j i) ≤
      score (separate (uniform (Pattern (Circle.graph n)))) (both (wires (Circle.graph n)))
        (broadcast (ZMod n) Bool) := by
  rw [← Circle.signal_formula e,← Circle.signal_formula e.symm]
  exact excess (Circle.track n) e

omit [Fintype V] [DecidableEq V] in
theorem excess_bound {n : ℕ} [NeZero n] [Fact (2 < n)] :
    1 + 1/196 ≤ score (separate (uniform (Pattern (Circle.graph n))))
      (both (wires (Circle.graph n))) (broadcast (ZMod n) Bool) := by
  let i : ZMod n := 0
  have e := Circle.next_ne i
  have a := Circle.fraction_ge _ _ Fact.out (Circle.pos_positive e) (Circle.pos_lt ..)
  have b := Circle.fraction_ge _ _ Fact.out (Circle.pos_positive e.symm) (Circle.pos_lt ..)
  refine le_trans ?_ (independent_fails e)
  have d : (0:ℝ) ≤ 1/14 := by norm_num
  exact add_le_add_left ((show (1:ℝ)/196 = (1/14)*(1/14) by norm_num).trans_le
    (mul_le_mul a b d (d.trans a))) _

end ClockNetwork.Reuse
