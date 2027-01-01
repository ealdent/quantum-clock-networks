import ClockFlow.Angles
import ClockFlow.Best

/-! Substitute a transitive set by a single scalar in an arbitrary
exterior field. Division-free transfer identities also work at poles. -/
noncomputable section
namespace ClockFlow.Envelope
open Finset Complex

theorem series_identity (p q a b x y u : ℂ)
    (e : p*x = a*(u - I*y)) (f : q*y = b*(u + I*x)) :
    (p*q-a*b)*(x+y) = (a*q+b*p)*u := by
  have sqI : I^2+1=0 := by simp
  linear_combination (q+I*b)*e + (p-I*a)*f - a*b*(x+y)*sqI

theorem cycle_identity (p q r a b c x y z u : ℂ)
    (e : p*x = a*(u-I*y+I*z)) (f : q*y = b*(u-I*z+I*x)) (g : r*z = c*(u-I*x+I*y)) :
    (p*q*r-p*b*c-a*q*c-a*b*r)*(x+y+z) = (a*q*r+b*p*r+c*p*q-9*a*b*c)*u := by
  have sqI : I^2+1=0 := by simp
  linear_combination (q*r-3*b*c+I*(b*r-c*q))*e + (r*p-3*c*a+I*(c*p-a*r))*f +
    (p*q-3*a*b+I*(a*q-b*p))*g +
    (a*b*r*(2*z-x-y)+a*c*q*(2*y-x-z)+b*c*p*(2*x-y-z))*sqI

variable {P : Type*} {r : P → ℝ} {S : Matrix P P ℝ} {A B C : Finset P}
    {p q a b : ℝ}

/-- Positive comparisons across two disjoint blocks. -/
def Before (S : Matrix P P ℝ) (A B : Finset P) :=
  ∀ i ∈ A, ∀ j ∈ B, S i j = 1

theorem Before.disjoint (h : Before S A B) (s : Census.Signs S) : Disjoint A B := by
  apply disjoint_left.mpr
  intro i hi hj
  have := h i hi i hj
  rw [s.diag] at this
  norm_num at this

def total (r : P → ℝ) (A : Finset P) (x : P → ℂ) := ∑ j ∈ A, (r j : ℂ) * x j
def field (r : P → ℝ) (S : Matrix P P ℝ) (A : Finset P) (x : P → ℂ) (i : P) :=
  ∑ j ∈ A, ((r j * S i j : ℝ) : ℂ) * x j

theorem Before.positive (h : Before S A B) {i} (hi : i ∈ A) (r : P → ℝ) (x : P → ℂ) :
    field r S B x i = total r B x :=
  sum_congr rfl fun j hj => by rw [h i hi j hj,mul_one]

theorem Before.negative (h : Before S A B) (s : Census.Signs S) {i} (hi : i ∈ B)
    (r : P → ℝ) (x : P → ℂ) : field r S A x i = -total r A x := by
  rw [total,← sum_neg_distrib]
  exact sum_congr rfl fun j hj => by simp [s.skew i j,h j hj i hi]

def Transfers (r : P → ℝ) (S : Matrix P P ℝ) (A : Finset P) (p a : ℝ) :=
  ∀ (x : P → ℂ) (u : ℂ), (∀ i ∈ A, x i = u - I * field r S A x i) →
    (p : ℂ)*total r A x = (a : ℂ)*u

def OrderedTransfer (r : P → ℝ) (S : Matrix P P ℝ) (A : Finset P) :=
  Transfers r S A (Real.cos (angle r A)) (Real.sin (angle r A))

theorem singleton_transfer (s : Census.Signs S) (i : P) :
    OrderedTransfer r S {i} := by
  intro x u h
  have hi := h i (mem_singleton_self i)
  simp [field,s.diag] at hi
  simp [angle,total,hi,Real.sin_arctan,Real.cos_arctan]
  ring

theorem empty_transfer : OrderedTransfer r S ∅ := by
  intro x u _
  simp [angle,total]

variable [DecidableEq P]

theorem field_union (x : P → ℂ) (i : P) (h : Disjoint A B) :
    field r S (A ∪ B) x i = field r S A x i + field r S B x i := sum_union h

theorem total_union (x : P → ℂ) (h : Disjoint A B) :
    total r (A ∪ B) x = total r A x + total r B x := sum_union h

theorem angle_union (h : Disjoint A B) : angle r (A ∪ B) = angle r A + angle r B := sum_union h

theorem Transfers.series (e : Transfers r S A p a) (f : Transfers r S B q b)
    (s : Census.Signs S) (h : Before S A B) :
    Transfers r S (A ∪ B) (p*q-a*b) (a*q+b*p) := by
  intro x u hx
  have d := h.disjoint s
  have v := e x (u-I*total r B x) fun i hi => by
    rw [hx _ (mem_union_left B hi),field_union _ _ d,h.positive hi]
    ring
  have w := f x (u+I*total r A x) fun i hi => by
    rw [hx _ (mem_union_right A hi),field_union _ _ d,h.negative s hi]
    ring
  rw [total_union x d]
  push_cast
  exact series_identity _ _ _ _ _ _ _ v w

theorem OrderedTransfer.series (e : OrderedTransfer r S A) (f : OrderedTransfer r S B)
    (s : Census.Signs S) (h : Before S A B) :
    OrderedTransfer r S (A ∪ B) := by
  unfold OrderedTransfer
  rw [angle_union (h.disjoint s), Real.cos_add, Real.sin_add, mul_comm (Real.cos (angle r A))
    (Real.sin (angle r B))]
  exact Transfers.series e f s h

end ClockFlow.Envelope
