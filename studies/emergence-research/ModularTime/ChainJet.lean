import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

noncomputable section
namespace ModularTime.Harmonics
open Real Set Filter Topology
open Finset
open scoped ComplexConjugate

abbrev Seq := ℕ → ℂ

/-- Coefficients of f(z)/(1-u z f(z)). No convergence assumptions. -/
structure Returns (u : ℂ) (f x : Seq) : Prop where
  first : x 0 = f 0
  again : ∀ n, x (n+1) = f (n+1) + u * ∑ k ∈ range (n+1), x k*f (n-k)

/-- First two potentially different coefficients, including a possibly
zero leading difference. -/
structure Jet (d : ℕ) (f g : Seq) (a b : ℂ) : Prop where
  eq : ∀ k, k < d → f k=g k
  lead : f d-g d=a
  next : f (d+1)-g (d+1)=b

variable {d : ℕ} {f g x y : Seq} {a b u : ℂ}

theorem Returns.initial (p : Returns u f x) (q : Returns u g y)
    (e : ∀ k, k < d → f k=g k) : ∀ k, k < d → x k=y k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t
    cases k with
    | zero => rw [p.first,q.first,e _ t]
    | succ k =>
      rw [p.again,q.again,e _ t]
      congr 2
      apply sum_congr rfl
      intro i m
      rw [Finset.mem_range] at m
      rw [ih i m (by omega),e _ (by omega)]

theorem Returns.top (p : Returns u f x) (q : Returns u g y)
    (h : Jet d f g a b) : x d-y d=a := by
  cases d with
  | zero => rw [p.first,q.first,h.lead]
  | succ d =>
    have v : (∑ i ∈ range (d+1), x i*f (d-i)) =
        ∑ i ∈ range (d+1), y i*g (d-i) := by
      apply sum_congr rfl
      intro i m
      rw [Finset.mem_range] at m
      rw [p.initial q h.eq i m,h.eq _ (by omega)]
    rw [p.again,q.again,v,add_sub_add_right_eq_sub,h.lead]

theorem Returns.propagate (p : Returns u f x) (q : Returns u g y) (h : Jet d f g a b) :
    Jet d x y a (b+u*(f 0+g 0)*a) := by
  refine ⟨p.initial q h.eq,p.top q h,?_⟩
  rw [p.again,q.again]
  cases d with
  | zero =>
    simp only [sum_range_succ,sum_range_zero,Nat.sub_zero,p.first,q.first,zero_add]
    rw [← h.next,← h.lead]
    ring
  | succ d =>
    have v : (∑ i ∈ range d, x (i+1)*f (d+1-(i+1))) =
        ∑ i ∈ range d, y (i+1)*g (d+1-(i+1)) := by
      apply sum_congr rfl
      intro i m
      rw [Finset.mem_range] at m
      rw [p.initial q h.eq _ (by omega),h.eq _ (by omega)]
    rw [sum_range_succ,sum_range_succ (fun i => y i*g (d+1-i)),sum_range_succ',
      sum_range_succ' (fun i => y i*g (d+1-i)),v,p.first,q.first,
      Nat.sub_self,Nat.sub_zero,h.eq 0 (by omega)]
    rw [show x (d+1) = a+y (d+1) from sub_eq_iff_eq_add.mp (p.top q h),
      sub_eq_iff_eq_add.mp h.lead,sub_eq_iff_eq_add.mp h.next]
    ring

end ModularTime.Harmonics

