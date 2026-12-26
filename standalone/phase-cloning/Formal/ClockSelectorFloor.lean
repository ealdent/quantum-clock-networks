import Formal.ClockSelectorStatic

/-!
Lower bounds on a one-ring Hamiltonian lift to the full pair
and to arbitrary entangled products. Slices retain their mass,
so no independence hypothesis on the state is required.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

open scoped ComplexConjugate

def Lower (F : Operator Y) (r : ℝ) := ∀ u, r * weight u ≤ (dot u (F u)).re

theorem lower_pair (F : Operator Y) (r : ℝ) (b : Lower F r) :
    Lower (independentOp F) (2*r) := by
  intro w
  have eq : dot w (independentOp F w) =
      (∑ y, dot (fun x => w (x,y)) (F (fun x => w (x,y)))) +
      (∑ x, dot (fun y => w (x,y)) (F (fun y => w (x,y)))) := by
    simp only [dot]
    rw [Fintype.sum_prod_type,sum_comm (f:=fun y x => conj (w (x,y))*F (fun z => w (z,y)) x)]
    simp only [independentOp,LinearMap.coe_mk,AddHom.coe_mk,mul_add,sum_add_distrib]
  have l : weight w = ∑ y, weight (fun x => w (x,y)) := by
    rw [weight,Fintype.sum_prod_type,sum_comm]; rfl
  have k : weight w = ∑ x, weight (fun y => w (x,y)) := Fintype.sum_prod_type _
  rw [eq,Complex.add_re,Complex.re_sum,Complex.re_sum,show 2*r = r+r by ring,add_mul]
  apply add_le_add
  · rw [l,mul_sum]; exact sum_le_sum fun _ _ => b _
  rw [k,mul_sum]; exact sum_le_sum fun _ _ => b _

theorem lower_site (F : Operator Y) (r : ℝ) (b : Lower F r) (i : Fin m) :
    Lower (onSite F i) r := by
  intro u
  let f := (Equiv.piSplitAt i (fun _ => Y)).symm
  have replace (x z : Y) y : f (x,y) i = x ∧ Function.update (f (x,y)) i z = f (z,y) := by
    refine ⟨by simp [f],?_⟩
    funext j
    by_cases p : j = i
    · subst j; simp [f]
    simp [f,p]
  have act (x : Y) y : onSite F i u (f (x,y)) = F (fun z => u (f (z,y))) x := by
    change F (fun z => u (Function.update (f (x,y)) i z)) (f (x,y) i) = _
    simp only [(replace _ _ _).2,(replace x x y).1]
  rw [weight,dot,← Equiv.sum_comp f,← Equiv.sum_comp f
    (fun x => conj (u x)*onSite F i u x),Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [act]
  rw [sum_comm,sum_comm (f:=fun x y => conj (u (f (x,y)))*F (fun z => u (f (z,y))) x),
    mul_sum,Complex.re_sum]
  exact sum_le_sum fun y _ => b (fun x => u (f (x,y)))

end ClockNetwork.Selection
