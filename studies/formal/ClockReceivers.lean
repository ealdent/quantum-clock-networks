import Formal.ClockFreeLaw
import Formal.ClockRoute

/-!
Two local flags mark one or two consecutive clockwise transfers.
Their probabilities count every blank and either direction of growth.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Carrier Relation
def copied (i : ZMod n) (x : Word (graph n) Bool) := sees x (i+1) i
def priorCopy (i : ZMod n) (x : Word (graph n) Bool) := sees x i (i-1)
def chain (i : ZMod n) (x : Word (graph n) Bool) := copied i x ∧ priorCopy i x

def oneP (n : ℕ) := (n.choose 3 : ℝ) / casesCount n
def twoP (n : ℕ) := ((n-1).choose 3 : ℝ) / casesCount n

variable (h : Program.Field (ZMod n)) (i : ZMod n)

theorem incidence (j : ZMod n) (e : i ≠ j) :
    standard h (fun x => EndAt (lane i j) x j) =
      ((n+1-pos i j).choose 3 : ℝ) / casesCount n := by
  rw [standard,Program.law _ h (track n)]
  have k (p : ZMod n → Bool) := delivery_sum (table (G:=graph n) p) e
  simp only [arrives (track n),table] at k
  simp only [k,← sum_mul]
  change weight (init h) * _ = _
  rw [init_unit,one_mul]

theorem one_receipt : standard h (copied i) = oneP n := by
  have d := next_ne i
  have f : copied i = fun x => EndAt (lane i (i+1)) x (i+1) := by
    funext x
    apply propext
    rw [delivered]
    refine ⟨fun s => .single ⟨⟨rfl,d.symm,d⟩,s⟩,?_⟩
    intro k
    obtain ⟨j,_,a⟩ := k.cases_tail.resolve_left d.symm
    have t : i = j := add_right_cancel a.1.1
    exact t.symm ▸ a.2
  rw [f,incidence h _ _ d,next_pos,Nat.add_sub_cancel,oneP]

omit [NeZero n] in
theorem prev_ne (i : ZMod n) : i ≠ i-1 :=
  fun k => next_ne i (by rw [← eq_add_of_sub_eq k.symm])

theorem prior_receipt : standard h (priorCopy i) = oneP n := by
  rw [← one_receipt h (i-1)]
  congr 1; funext x; rw [copied,priorCopy,sub_add_cancel]

theorem two_receipts : standard h (chain i) = twoP n := by
  have f : chain i = fun x => EndAt (lane (i-1) (i+1)) x (i+1) := by
    funext x
    apply propext
    rw [delivered]
    constructor
    · rintro ⟨a,b⟩
      exact ReflTransGen.tail (.single ⟨⟨(sub_add_cancel ..).symm,prev_ne i,diff i⟩,b⟩)
        ⟨⟨rfl,(diff i).symm,next_ne i⟩,a⟩
    intro k
    obtain ⟨j,l,r⟩ := k.cases_tail.resolve_left (diff i).symm
    have t : i = j := add_right_cancel r.1.1
    subst j
    obtain ⟨a,_,g⟩ := l.cases_tail.resolve_left (prev_ne i)
    have u : i-1 = a := sub_eq_iff_eq_add.mpr g.1.1
    exact ⟨r.2,by rw [priorCopy,u]; exact g.2⟩
  have a : pos (i-1) (i+1) = 2 := by
    have t := backward (i+1) i
    rw [next_pos] at t
    have k : 2 < n := Fact.out
    omega
  rw [f,incidence h _ _ (diff i),a,twoP,show n+1-2 = n-1 by omega]

end ClockNetwork.Fresh
