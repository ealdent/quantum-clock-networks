import ModularTime.EndScores
import Mathlib.Data.List.Sublists

noncomputable section
namespace ModularTime.Endpoints
open Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B R : Op H}

/-- Each ignored sign is actually measured, with all branch norms retained. -/
def read (B : Op H) : List (Op H) → H → ℝ
  | [] => mean B
  | A::l => ignored A (read B l)

def total (B : Op H) : List (Op H) → Op H
  | [] => B
  | A::l => total B l + A.comp ((total B l).comp A)

def run : List (Op H) → H → H
  | [], x => x
  | A::l, x => run l (A x)

variable {l : List (Op H)}

theorem sum_form (b : Bit B) (h : ∀ F ∈ l, Bit F) (x : H) :
    2^l.length * read B l x = quadratic (total B l) x := by
  induction l generalizing x with
  | nil => simp [read,total,observable b]
  | cons C l ih =>
    have c := h C List.mem_cons_self
    have t := ih (fun F w => h F (List.mem_cons_of_mem _ w))
    rw [read,ignored,List.length_cons,pow_succ',mul_assoc,mul_add,t,t]
    change 2*ignored C (quadratic (total B l)) x=_
    rw [ignored_form]
    simp only [total,quadratic,LinearMap.add_apply,LinearMap.comp_apply,
      inner_add_right,← c.sym,Complex.add_re]
    ring

theorem symmetric (b : Bit B) (h : ∀ F ∈ l, Bit F) (x y : H) :
    ⟪total B l x,y⟫_ℂ=⟪x,total B l y⟫_ℂ := by
  induction l generalizing x y with
  | nil => exact b.sym x y
  | cons C l ih =>
    have c := h C List.mem_cons_self
    have t := ih (fun F w => h F (List.mem_cons_of_mem _ w))
    simp only [total,LinearMap.add_apply,LinearMap.comp_apply,inner_add_left,inner_add_right]
    rw [t,c.sym,t,← c.sym x]

theorem sublists (B : Op H) (h : ∀ F ∈ l, Bit F) (x y : H) :
    (⟪x,total B l y⟫_ℂ).re =
      (l.sublists'.map fun s => (⟪run s x,B (run s y)⟫_ℂ).re).sum := by
  induction l generalizing x y with
  | nil => simp [total,run]
  | cons C l ih =>
    have c := h C List.mem_cons_self
    have t := ih (fun F w => h F (List.mem_cons_of_mem _ w))
    simp only [total,LinearMap.add_apply,LinearMap.comp_apply,inner_add_right,
      ← c.sym x,Complex.add_re,t,List.sublists'_cons,List.map_append,List.sum_append,
      List.map_map,Function.comp_def,run]

/-- The product of the first and last signs is the average of the
real words indexed by all sublists of the intervening settings. -/
theorem expansion (A : Op H) (b : Bit B) (h : ∀ F ∈ l, Bit F) (x : H) :
    2^l.length * signed A (read B l) x =
      (l.sublists'.map fun s => (⟪run s (A x),B (run s x)⟫_ℂ).re).sum := by
  rw [signed,mul_sub,sum_form b h,sum_form b h]
  change signed A (quadratic (total B l)) x = _
  rw [signed_sym A (symmetric b h),sublists B h]

end ModularTime.Endpoints

