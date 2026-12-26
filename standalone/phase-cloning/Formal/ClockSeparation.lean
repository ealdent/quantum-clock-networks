import Formal.ClockExpansion

/-!
The Hamiltonian of two uncoupled banks acts independently
on each side. An orthonormal family of pairs with complementary
energies is contained entirely in one eigenspace.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X]

open scoped ComplexConjugate
variable {K : Type} [DecidableEq K]

def pairWave (u v : X → ℂ) (z : X × X) := u z.1 * v z.2

theorem pair_dot (u v a b : X → ℂ) :
    dot (pairWave u v) (pairWave a b) = dot u a * dot v b := by
  rw [dot,dot,dot,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp only [pairWave,map_mul]; ring

def togetherFamily (A B : Family K X) : Family K (X × X) where
  vec k := pairWave (A.vec k) (B.vec k)
  orth i j := by rw [pair_dot,A.orth,B.orth]; split <;> simp

variable (G : Operator X)
def independentOp : Operator (X × X) where
  toFun w z := G (fun x => w (x,z.2)) z.1 + G (fun y => w (z.1,y)) z.2
  map_add' u v := by
    funext z
    change G ((fun x => u (x,z.2))+(fun x => v (x,z.2))) _ +
      G ((fun y => u (z.1,y))+(fun y => v (z.1,y))) _ = _
    rw [map_add,map_add]
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    funext z
    change G (c • fun x => u (x,z.2)) _ + G (c • fun y => u (z.1,y)) _ = _
    rw [map_smul,map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem pair_sym (s : SymmetricOp G) : SymmetricOp (independentOp G) := by
  intro u v
  rw [dot,dot,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [independentOp,LinearMap.coe_mk,AddHom.coe_mk,map_add,mul_add,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_comm,sum_comm (f:=fun x y => conj (G (fun a => u (a,y)) x)*v (x,y))]
    exact sum_congr rfl fun y _ => s (fun x => u (x,y)) (fun x => v (x,y))
  exact sum_congr rfl fun x _ => s (fun y => u (x,y)) (fun y => v (x,y))

omit [Fintype X] in
theorem pair_energy (u v : X → ℂ) (a b : ℝ) (x : Eigen G a u) (y : Eigen G b v) :
    Eigen (independentOp G) (a+b) (pairWave u v) := by
  funext z
  have k : (fun i => pairWave u v (i,z.2)) = v z.2 • u :=
    funext fun _ => mul_comm ..
  change G (fun i => pairWave u v (i,z.2)) z.1 + G (u z.1 • v) z.2 =
    (↑(a+b):ℂ)*pairWave u v z
  rw [k,map_smul,map_smul,show G u = _ from x,show G v = _ from y]
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,pairWave]
  ring

omit [Fintype X] [DecidableEq K] in
theorem constant_energy [Fintype K] (w : K → X → ℂ) (E : ℝ)
    (h : ∀ k, Eigen G E (w k)) (c : K → ℂ) : Eigen G E (expand w c) := by
  rw [Eigen,apply_expansion w c G (fun _ => E) h]
  funext x
  rw [Pi.smul_apply,smul_eq_mul,expand,expand,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end ClockNetwork.Register
