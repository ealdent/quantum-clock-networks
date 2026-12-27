import Formal.ClockOrderProfile

/-!
Average over the arm choices at each fixed pair of starting position
and hidden color. The local acceptance ratio is identical in every
sector. This avoids a uniformity assumption across sectors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OrderBell
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

variable [NeZero q]
variable (e : (n:ZMod q) ≠ 0)
include e

theorem reindex (w : StateSpace n q → ℝ)
    (a : ∀ z, ¬ Wall.Legal (fixed (graph n)) z → w z = 0) :
    ∑ z, w z = ∑ c : ZMod q, ∑ t : ZMod n, ∑ j, w (Wall.put c (Circle.choose t j).val) := by
  have d (B : Type) [Fintype B] (f : Policy (graph n) B) (u : Wall.Space n q B → ℝ)
      (b : ∀ z, ¬Wall.Legal f z → u z = 0) :
      ∀ (inst : Fintype (Wall.Space n q B)) (dest : Fintype (Good f)), ∑ z ∈ @univ _ inst, u z =
        ∑ c : ZMod q, ∑ z ∈ @univ _ dest, u (Wall.put c z.val) := by
    let std : Fintype (Wall.Space n q B) := inferInstance
    let good : Fintype (Good f) := inferInstance
    intro inst dest
    have j := Subsingleton.elim dest good
    subst dest
    have k := Subsingleton.elim inst std
    subst inst
    exact Wall.sum_on f e u b
  rw [d Unit (fixed (graph n)) w a (inferInstance : Fintype (StateSpace n q))
    (inferInstance : Fintype (Pattern (graph n)))]
  refine sum_congr rfl fun c _ => ?_
  rw [← Equiv.sum_comp (pictures n) (fun z => w (Wall.put c z.val)),Fintype.sum_prod_type]
  rfl

variable (u : Wave n q) (k : clean u) (p : constant u)
def baseWeight := ∑ c : ZMod q, ∑ t : ZMod n, Complex.normSq (atBlank u t c)

include k
theorem average (w : StateSpace n q → ℝ) (f : State (graph n) Unit → ℝ) (m : ℝ)
    (a : ∀ z, u z = 0 → w z = 0)
    (b : ∀ (c : ZMod q) (t) (x : Rows n), Valid (fixed (graph n)) t x →
      w (Wall.texture t c,x) = f (t,x) * Complex.normSq (atBlank u t c))
    (d : ∀ t, ∑ j, f (Circle.choose t j).val = m) :
    ∑ z, w z = m * baseWeight u := by
  rw [reindex e w (fun z r => a z (k _ r)),baseWeight,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [← d t,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have g := b c _ _ (Circle.choose t j).property
  have l : (Circle.choose t j).val.1 = t := location t j
  change w (Wall.put c (Circle.choose t j).val) =
    f (Circle.choose t j).val * Complex.normSq (atBlank u t c)
  exact g.trans (congrArg (fun i => f (Circle.choose t j).val * Complex.normSq (atBlank u i c)) l)

include p
theorem measure : weight u = Circle.multiplicity n * baseWeight u := by
  apply average e u k _ (fun _ => 1)
  · intro z h; rw [h,map_zero]
  · intro c t x v; rw [one_mul,same_value u e p c v]
  intro t
  rw [sum_const,card_univ,Fintype.card_option,gap_count,nsmul_eq_mul,mul_one,Nat.cast_add,
    Nat.cast_one,Circle.multiplicity]

variable (S : Split n)
theorem first : signs S (attach u) = (Circle.multiplicity n - 2) * baseWeight u := by
  rw [born]
  apply average e u k _ (fun a => if a.2 a.1 = none then -1 else 1)
  · intro z h; rw [h,map_zero,mul_zero]
  · intro c t x v; rw [parity,zz S v,same_value u e p c v]
  intro t
  refine Eq.trans ?_ (sum_diagonal t)
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [location]

open scoped ComplexConjugate
theorem second : overlap S (attach u) = (Circle.multiplicity n - n) * baseWeight u := by
  rw [interference]
  apply average e u k _ (fun a => if available S a then 1 else 0)
  · intro z h; rw [h,map_zero,zero_mul,Complex.zero_re]
  · intro c t x v; exact fringe S u e p k c v
  exact fun t => sum_available t S

end ClockNetwork.OrderBell
