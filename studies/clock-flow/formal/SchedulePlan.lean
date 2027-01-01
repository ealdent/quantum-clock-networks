import ClockFlow.ScheduleSum

/-! A candidate schedule specifies which settings and which records
are visible at each cut. The actual data are one family of operators. -/
noncomputable section
namespace ClockFlow.Schedule
open Matrix Finset Conserving Tag Order
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I S L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {n k : ℕ} {p : L} {E : D → Operator I} {K : S → L → Operator I}

structure Plan (S L : Type*) (n : ℕ) (p : L) where
  input : ℕ → S → S
  record : ℕ → L → L
  pos : 0<n
  init : record 0=fun _ => p
  stop : record n=id
  known : input n=id
  stepIn : ∀ k<n, ∀ s, input k (input (k+1) s)=input k s
  stepOut : ∀ k<n, ∀ l, record k (record (k+1) l)=record k l
  stable : ∀ k≤n, ∀ s, input k (input k s)=input k s

variable {d : Plan S L n p}

def effects (K : S → L → Operator I) (s : S) (l : L) := (K s l)ᴴ * K s l

def partialEffect (d : Plan S L n p) (K : S → L → Operator I) (k : ℕ) (s : S) :=
  group (d.record k) (effects K s)

def completeAt (K : S → L → Operator I) := ∀ s, complete (K s)

def neutralAt (E : D → Operator I) (K : S → L → Operator I) :=
  ∀ s l i, Commute (K s l) (E i)

def passes (d : Plan S L n p) (K : S → L → Operator I) :=
  ∀ k≤n, ∀ s, partialEffect d K k s=partialEffect d K k (d.input k s)

def route (f : L → L) (M : L → Operator I) (b a : L) :=
  if f a=b then M a else 0

theorem begin_sum (d : Plan S L n p) (h : completeAt K) (s : S) (b : L) :
    partialEffect d K 0 s b=ready p 1 b := by
  rw [partialEffect,d.init,group_const,show ∑ i, effects K s i=1 from h s,ready]
  simp only [eq_comm (a:=p)]

omit [DecidableEq I] in
theorem finish_sum (d : Plan S L n p) (K : S → L → Operator I) (s : S) :
    partialEffect d K n s=effects K s := by
  rw [partialEffect,d.stop,group_id]

omit [DecidableEq I] in
theorem step_sum (d : Plan S L n p) (h : k<n) (K : S → L → Operator I) (s : S) :
    group (d.record k) (partialEffect d K (k+1) s)=partialEffect d K k s :=
  collapse (d.stepOut k h) _

end ClockFlow.Schedule
