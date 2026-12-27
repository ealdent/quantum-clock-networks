import Formal.ClockFrontier
import Formal.ClockUrn

/-!
Sum all raw matrix elements, including transitions of invalid words.
In the legal component each undirected edge is counted once, from the
word with fewer occupied sites.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable (t : ZMod n)

theorem over (f : Rows n → ℝ) :
    (∑ x, if Valid (fixed (graph n)) t x then f x else 0) =
      f (blank _ _) + ∑ k ∈ range n, ∑ i ∈ range k, f (rowAt t k i) := by
  rw [← grading]
  symm
  let c := fun j => (Circle.choose t j).val.2
  have a : Function.Injective c := by
    intro i j h
    exact choose_inj t (Subtype.ext (Prod.ext ((location t i).trans (location t j).symm) h))
  refine Fintype.sum_of_injective c a _ _ ?_ ?_
  · intro x m
    refine if_neg fun k => m ?_
    obtain ⟨⟨s,j⟩,r⟩ := (pictures n).surjective ⟨(t,x),k⟩
    change Circle.choose s j = _ at r
    have b : s = t := (location s j).symm.trans
      (congrArg (fun i : Pattern (graph n) => i.val.1) r)
    subst s
    exact ⟨j,congrArg (fun i : Pattern (graph n) => i.val.2) r⟩
  intro j
  have v := (Circle.choose t j).property
  change Valid _ (Circle.choose t j).val.1 _ at v
  rw [location] at v
  exact (if_pos v).symm

variable (u : Rows n → ℂ)
def upward (x y : Rows n) := if grow t x y then Complex.normSq (u y - u x) else 0
def charge (x : Rows n) := ∑ y, upward t u x y
def labor := ∑ x, if Valid (fixed (graph n)) t x then charge t u x else 0

theorem charge_nn (x : Rows n) : 0 ≤ charge t u x :=
  sum_nonneg fun _ _ => by unfold upward; split <;> simp [Complex.normSq_nonneg]

theorem split_edge (x y : Rows n) :
    Laplacian.edge (arm (fixed (graph n)) t) u x y = upward t u x y + upward t u y x := by
  have a : arm (fixed (graph n)) t x y ↔ grow t x y ∨ grow t y x := by
    simp [arm,Link,grow,exists_or]
  have d (b : grow t x y) : ¬grow t y x := by
    obtain ⟨i,o⟩ := b
    rintro ⟨j,m⟩
    have p := o.1.size
    have r := m.1.size
    omega
  have s : Complex.normSq (u y-u x) = Complex.normSq (u x-u y) := by
    rw [← neg_sub (u x) (u y),Complex.normSq_neg]
  by_cases h : grow t x y
  · simp [Laplacian.edge,a,upward,h,d h,s]
  by_cases r : grow t y x <;> simp [Laplacian.edge,a,upward,h,r]

theorem expense (v : State (graph n) Unit → ℂ) :
    within (fixed (graph n)) v t = ∑ x, charge t (fun y => v (t,y)) x := by
  have expand (V B : Type) [DecidableEq V] [Fintype V] [Fintype B] (G : SimpleGraph V)
      (f : Policy G B) (w : State G B → ℂ) (i : V) :
      ∀ I : Fintype (Word G B), within f w i =
        (∑ x ∈ @univ _ I, ∑ y ∈ @univ _ I, Laplacian.edge (arm f i) (fun z => w (i,z)) x y)/2 := by
    let J : Fintype (Word G B) := inferInstance
    intro I
    have r := Subsingleton.elim I J
    subst I; rfl
  rw [expand _ _ _ _ _ _ (inferInstance : Fintype (Rows n))]
  simp only [split_edge, sum_add_distrib]
  conv_lhs => lhs; rhs; rw [sum_comm]
  exact add_self_div_two _

theorem clean_expense (h : ∀ x, ¬Valid (fixed (graph n)) t x → u x = 0) :
    ∑ x, charge t u x = labor t u := by
  refine sum_congr rfl fun x _ => ?_
  by_cases v : Valid (fixed (graph n)) t x
  · rw [if_pos v]
  rw [if_neg v,charge]
  refine sum_eq_zero fun y _ => ?_
  by_cases k : grow t x y
  · obtain ⟨i,o⟩ := k
    have b : ¬ Valid (fixed (graph n)) t y := fun a => v (a.down o.1)
    simp [upward,h _ b,h _ v]
  exact if_neg k

end ClockNetwork.Layer
