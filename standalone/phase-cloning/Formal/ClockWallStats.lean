import Formal.ClockWallProgram

/-!
All joint program and history probabilities are the one-particle
ones, after summing over the colors. Local endpoint measurements do
not test the number of defects.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)]

open Program
variable {B : Type} [Fintype B] [NeZero q]
variable (F : Board (graph n) B) (h : Program.Field (ZMod n))

def state (q : ℕ) : Wave n q B := product F h q (base q * level (fixed (graph n)))

def stats (q : ℕ) [NeZero q] (P : (ZMod n → Bool) → State (graph n) B → Prop) :=
  ∑ p, ∑ a, if readAt (P p) a then Complex.normSq (state F h q p a) else 0

def records (q : ℕ) [NeZero q] (P : (ZMod n → Bool) → Word (graph n) B → Prop) :=
  ∑ p, ∑ a, if P p a.2 then Complex.normSq (state F h q p a) else 0

omit [NeZero q] in
theorem branch (p : ZMod n → Bool) (a : Space n q B) :
    state F h q p a = init h p * ground (run F p) q a := by
  simp only [state,product,ground,flat,level,count_independent (track n) (run F p)]
  split <;> ring

variable (w : (n:ZMod q) ≠ 0)
include w

theorem normalized : (∑ p, weight (state F h q p)) = 1 ∧ joint F h (state F h q) = 0 := by
  refine ⟨?_,product_zero _ _ w _⟩
  calc
    _ = weight (init h) := by
      refine sum_congr rfl fun p _ => ?_
      rw [show state F h q p = fun a => init h p * ground (run F p) q a from
        funext (branch F h p),weight_scale,(minimizes _ w).1,mul_one]
    _ = 1 := init_unit h

theorem stats_eq (P : (ZMod n → Bool) → State (graph n) B → Prop) :
    stats F h q P = Program.prob F h P := by
  rw [stats,Program.law F h (track n)]
  refine sum_congr rfl fun p _ => ?_
  rw [← law _ w,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [branch,Complex.normSq_mul]; split <;> simp

theorem records_eq (P : (ZMod n → Bool) → Word (graph n) B → Prop) :
    records F h q P = Program.prob F h (fun p a => P p a.2) := by
  rw [← stats_eq F h w]
  refine sum_congr rfl fun p _ => sum_congr rfl fun a _ => ?_
  by_cases e : Legal (run F p) a
  · obtain ⟨t,r,_⟩ := e
    simp [readAt,r]
  simp [state,product,flat,e]

omit w [Fintype B] in
theorem long_range (size : 1 < q) (c : n.Coprime q) {i j : ZMod n} (e : i ≠ j) :
    let report := fun b => records (Program.forward (graph n) i) (fair _) q
      (fun p x => p i = b ∧ sent x j = some true)
    report false = 0 ∧ report true = fraction n (pos i j)/2 ∧ 1/28 ≤ report true := by
  simp only [records_eq _ _ (twist size c)]
  exact (internal e).2.2

end ClockNetwork.Wall
