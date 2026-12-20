import Formal.ClockRayFrameInvariants

/-!
The physical input is the tensor product of the actual ray projectors, one per labelled port. Every joint Born probability is a continuous function of those input matrices.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}
open BinarySign (op mat)
variable {M : Operator (Y → X)} {p : Equiv.Perm Y}

def joint (A : Y → Mat X) : Mat (Y → X) :=
  fun x y => ∏ i, A i (x i) (y i)

def read (M : Operator (Y → X)) (A : Y → Mat X) :=
  probability M (joint A)

def chance (M : Operator (Y → X)) (f g : Y → X → ℂ) (U : Mat X) :=
  rate (read M) f g U

theorem read_continuous (M : Operator (Y → X)) : Continuous (read M) := by
  have c : Continuous (joint (Y:=Y) (X:=X)) := by
    refine continuous_matrix fun x y => ?_
    exact continuous_finset_prod _ fun i _ => (continuous_apply i).matrix_elem _ _
  exact Complex.continuous_re.comp (((continuous_const (y:=mat M)).mul c).matrix_trace)

theorem blocked (h : Same f g) (M : Operator (Y → X)) :
    ∃ U : Mat X, BasisChange U ∧ chance M f g U ≤ 1/2 :=
  obstruction h (read_continuous M)

theorem stopped (h : Compatible f g c) (M : Operator (Y → X)) :
    ∃ U : Mat X, BasisChange U ∧ chance M f g U ≤ 1/2 :=
  blocked (align h) M

theorem combine (f : Y → X → ℂ) (U : Mat X) :
    joint (view f U) = ray (tensor (fun i => U *ᵥ f i)) := by
  ext x y
  simp only [joint,view,send]
  simp only [ray,Matrix.vecMulVec_apply,Pi.star_apply,
    Complex.star_def,tensor,map_prod,prod_mul_distrib]

omit [Fintype Y] in
theorem still (u : Normal f) (h : BasisChange U) :
    Normal (fun i => U *ᵥ f i) := fun i => (preserve h _ _).trans (u i)

theorem tensor_weight (u : Normal f) : weight (tensor f) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,tensor_dot,Complex.ofReal_one]
  exact prod_eq_one fun i _ => u i

theorem prepared (u : Normal f) (h : BasisChange U) :
    State (joint (view f U)) := by
  rw [combine]
  exact ⟨ray_psd _,by rw [trace_ray,tensor_weight (still u h),Complex.ofReal_one]⟩

end ClockNetwork.RayFrame
