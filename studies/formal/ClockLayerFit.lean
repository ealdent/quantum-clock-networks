import Formal.ClockArmCost
import Formal.ClockWallModes
import Formal.ClockOrderProfile

/-!
At one color, fit the amplitudes to their blank values. Off the
single-wall support the comparison wave vanishes, so the potential
controls exactly the discarded part.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

theorem tally {B : Type} [Fintype B] (f : Policy (graph n) B) (u : State (graph n) B → ℂ) :
    ∀ I : Fintype (Word (graph n) B), (∑ a : Good f, Complex.normSq (u a.val - top u a.val.1)) =
      ∑ t, ∑ x ∈ @univ _ I, if Valid f t x then Complex.normSq (u (t,x) - top u t) else 0 := by
  let J : Fintype (Word (graph n) B) := inferInstance
  intro I
  have i := Subsingleton.elim I J
  subst I
  rw [← sum_good f (fun a => Complex.normSq (u a - top u a.1)),Fintype.sum_prod_type]

theorem sheet {B : Type} [Fintype B] (f : Policy (graph n) B) (v : State (graph n) B → ℂ)
    : ∀ I : Fintype (Word (graph n) B), (∀ t, (∑ x ∈ @univ _ I, if Valid f t x then
        Complex.normSq (v (t,x) - top v t) else 0) ≤ scale n * within f v t) →
    ∀ J : Fintype (State (graph n) B), @weight _ J (fun a => v a - Token.lift f (top v) a) ≤
      scale n * Wall.labor f v := by
  let std : Fintype (State (graph n) B) := inferInstance
  let rows : Fintype (Word (graph n) B) := inferInstance
  intro I
  have i := Subsingleton.elim I rows
  subst I
  intro bound J
  have q := Subsingleton.elim J std
  subst J
  have h := sum_le_sum (s:=univ) fun t _ => bound t
  rw [← mul_sum] at h
  have b := to_lift f v (top v)
  rw [Layer.tally f v rows] at b
  refine b.trans ?_
  rw [Wall.labor,mul_add]
  exact add_le_add (le_mul_of_one_le_left (errors_nn ..) (scale_ge Fact.out)) h

variable {q : ℕ} [NeZero q]
open Wall
variable {B : Type} [Fintype B] (f : Policy (graph n) B)
variable (e : (n:ZMod q) ≠ 0) (u : Space n q B → ℂ)
include e

theorem distance :
    weight (fun z => u z - mode f (seeds u) z) =
      weight u - (∑ c, weight (strip u c)) +
      ∑ c, weight (fun a => strip u c a - Token.lift f (top (strip u c)) a) := by
  have z (a : Space n q B) (h : ¬ Single a.1) : mode f (seeds u) a = 0 :=
    if_neg (fun ⟨t,b,_⟩ => h ⟨t,b⟩)
  have d (a : State (graph n) B) (c : ZMod q) :
      mode f (seeds u) (put c a) = Token.lift f (top (strip u c)) a :=
    placed_mode f e _ (a.1,c) a.2
  have k (a : Space n q B) :
      (if Single a.1 then 0 else Complex.normSq (u a - mode f (seeds u) a)) =
        (if Single a.1 then 0 else Complex.normSq (u a)) := by
    split
    · rfl
    next h => rw [z _ h,sub_zero]
  rw [reduced_mass e u,sum_strips,add_comm (∑ c, _),add_sub_cancel_right]
  rw [weight,sum_fibers e]
  simp only [k,d,weight,strip]
  rw [sum_comm,add_comm]

theorem combine : ∀ I : Fintype (Word (graph n) B), (∀ c t, (∑ x ∈ @univ _ I, if Valid f t x then
      Complex.normSq (strip u c (t,x) - top (strip u c) t) else 0) ≤
        scale n * within f (strip u c) t) →
    ∀ J : Fintype (Space n q B), @weight _ J (fun z => u z - mode f (seeds u) z) +
      scale n * kinetic (seeds u) ≤ scale n * Wall.energy f u := by
  let L : Fintype (Space n q B) := inferInstance
  let rows : Fintype (Word (graph n) B) := inferInstance
  intro I
  have i := Subsingleton.elim I rows
  subst I
  intro a J
  have j := Subsingleton.elim J L
  subst J
  have d := sum_le_sum (s:=univ) fun c _ =>
    Layer.sheet f (strip u c) rows (a c) (inferInstance : Fintype (State (graph n) B))
  rw [← mul_sum] at d
  have b := scale_ge (n:=n) Fact.out
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_lower f e u) (zero_le_one.trans b))
  rw [distance f e u,mul_add,mul_add]
  exact add_le_add (add_le_add (le_mul_of_one_le_left (mass_difference e u) b) d) le_rfl

theorem fit (v : OrderBell.Wave n q) :
    weight (fun z => v z - mode (fixed (graph n)) (seeds v) z) +
      scale n * kinetic (seeds v) ≤ scale n * Wall.energy (fixed (graph n)) v :=
  combine (fixed (graph n)) e v (inferInstance : Fintype (Rows n))
    (fun c t => mean_bound t (strip v c)) (inferInstance : Fintype (StateSpace n q))

end ClockNetwork.Layer
