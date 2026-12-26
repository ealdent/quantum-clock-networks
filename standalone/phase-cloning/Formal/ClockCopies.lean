import Formal.ClockTwinResidual

/-!
Many noninteracting copies of one finite Hamiltonian. The space
is the full product basis, including all defects. The definition
acts on a single coordinate at a time.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

abbrev Operator (X : Type) := (X → ℂ) →ₗ[ℂ] (X → ℂ)
def SymmetricOp (G : Operator X) := ∀ u v, dot u (G v) = dot (G u) v
def Eigen (G : Operator X) (r : ℝ) (v : X → ℂ) := G v = (r:ℂ) • v

variable (G : Operator X)
variable {I : Type} [Fintype I] [DecidableEq I]

def onSite (i : I) : Operator (I → X) where
  toFun w x := G (fun z => w (Function.update x i z)) (x i)
  map_add' u v := by
    funext x
    exact congrFun (map_add G (fun z => u (Function.update x i z))
      (fun z => v (Function.update x i z))) (x i)
  map_smul' c v := by
    funext x
    exact congrFun (map_smul G c (fun z => v (Function.update x i z))) (x i)

def copies (I : Type) [Fintype I] [DecidableEq I] := ∑ i : I, onSite G i

omit [Fintype X] in
theorem copies_apply (v : (I → X) → ℂ) (x : I → X) :
    copies G I v x = ∑ i, G (fun z => v (Function.update x i z)) (x i) := by
  simp only [copies,LinearMap.sum_apply,Finset.sum_apply]; rfl

theorem onSite_sym (s : SymmetricOp G) (i : I) : SymmetricOp (onSite G i) := by
  intro u v
  let f := (Equiv.piSplitAt i (fun _ => X)).symm
  have first (x : X) y : f (x,y) i = x := by simp [f]
  have replace (x z : X) y : Function.update (f (x,y)) i z = f (z,y) := by
    funext j
    by_cases p : j = i
    · subst j; rw [Function.update_self,first]
    simp [f,p]
  rw [dot,dot,← Equiv.sum_comp f,← Equiv.sum_comp f (fun x => conj ((onSite G i) u x)*v x),
    Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,
    sum_comm (f:=fun (x : X) y => conj (onSite G i u (f (x,y))) * v (f (x,y)))]
  refine sum_congr rfl fun y _ => ?_
  have h (w : (I → X) → ℂ) (x : X) : onSite G i w (f (x,y)) =
      G (fun z => w (f (z,y))) x := by
    change G (fun z => w (Function.update (f (x,y)) i z)) (f (x,y) i) = _
    simp only [replace,first]
  simp only [h]
  exact s (fun z => u (f (z,y))) (fun z => v (f (z,y)))

theorem copies_sym (s : SymmetricOp G) : SymmetricOp (copies G I) := by
  intro u v
  simp only [dot,copies,LinearMap.sum_apply,Finset.sum_apply,map_sum,mul_sum,sum_mul]
  rw [sum_comm,sum_comm (f:=fun x i => conj (onSite G i u x)*v x)]
  exact sum_congr rfl fun i _ => onSite_sym G s i u v

end ClockNetwork.Register
