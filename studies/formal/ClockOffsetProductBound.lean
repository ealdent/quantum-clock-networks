import Formal.ClockOffsetResponse

/-!
Two commuting tests for pure factors jointly control
the distance to the tensor product. Contract the first
factor, then bound the remaining error on the second.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Offset
open Readout Resonance Register

variable {D R : Type} [Fintype D] [Fintype R]

open scoped ComplexConjugate
open Selection

def prod (f : D → ℂ) (g : R → ℂ) (z : D × R) := f z.1*g z.2
def contracted (f : D → ℂ) (w : D × R → ℂ) (b : R) := dot f (fun a => w (a,b))
def failA (f : D → ℂ) (w : D × R → ℂ) :=
  ∑ b, weight (removed f (fun a => w (a,b)))
def failB (g : R → ℂ) (w : D × R → ℂ) :=
  ∑ a, weight (removed g (fun b => w (a,b)))

variable (f : D → ℂ) (g : R → ℂ) (w : D × R → ℂ)
theorem prod_mass : weight (prod f g) = weight f * weight g := by
  simp only [weight,Fintype.sum_prod_type,prod,map_mul,sum_mul,mul_sum]
  exact sum_comm

theorem contracted_dot : dot g (contracted f w) = dot (prod f g) w := by
  rw [dot,dot,Fintype.sum_prod_type,sum_comm (f:=fun x y => conj (prod f g (x,y))*w (x,y))]
  refine sum_congr rfl fun b _ => ?_
  rw [contracted,dot,mul_sum]
  exact sum_congr rfl fun a _ => by rw [prod,map_mul];ring

theorem contracted_mass (e : weight f = 1) :
    failA f w = weight w - weight (contracted f w) := by
  simp only [failA,removed_mass _ _ e,sum_sub_distrib]
  simp only [weight,Fintype.sum_prod_type,contracted]
  rw [sum_comm (f:=fun b a => Complex.normSq (w (a,b)))]

theorem contraction (e : weight f = 1) : weight (contracted f w) ≤ weight w := by
  apply sub_nonneg.mp
  rw [← contracted_mass f w e]
  exact sum_nonneg fun _ _ => weight_nn _

omit [Fintype R] in
theorem pass_through (T : Operator R) :
    T (contracted f w) = contracted f (fun p => T (fun b => w (p.1,b)) p.2) := by
  have a : contracted f w = expand (fun x b => w (x,b)) (fun x => conj (f x)) := rfl
  rw [a,expand_eq,map_sum]
  simp only [map_smul]
  rw [← expand_eq (fun x => T (fun b => w (x,b))) (fun x => conj (f x))];rfl

theorem contracted_error (e : weight f = 1) :
    weight (removed g (contracted f w)) ≤ failB g w := by
  let T := (1:Operator R) - outer g
  have k (z) : T z = removed g z := rfl
  rw [← k,pass_through]
  refine (contraction _ _ e).trans_eq ?_
  rw [weight,Fintype.sum_prod_type]
  rfl

theorem union_bound (a : weight f = 1) (b : weight g = 1) :
    weight (removed (prod f g) w) ≤ failA f w + failB g w := by
  have h : weight (prod f g) = 1 := by rw [prod_mass,a,b,one_mul]
  have k := contracted_error f g w a
  rw [removed_mass _ _ b,contracted_dot] at k
  rw [removed_mass _ _ h,contracted_mass _ _ a]
  linarith

end ClockNetwork.Offset
