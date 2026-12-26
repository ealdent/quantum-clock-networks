import Formal.ClockWitnessFourier

/-!
Bundle memory vectors into an orthogonal family of clock states.
The clock family need not span its ambient space.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K] [DecidableEq K]

open scoped ComplexConjugate
variable (A : Family K X) (w : K → Y → ℂ)
def bundle (z : X × Y) := expand A.vec (fun i => w i z.2) z.1
def extract (u : X × Y → ℂ) (i : K) (y : Y) := dot (A.vec i) (fun x => u (x,y))

omit [Fintype Y] in
theorem extracted : extract A (bundle A w) = w :=
  funext fun i => funext fun y => A.component (fun k => w k y) i

omit [Fintype Y] in
theorem injective_bundle : Function.Injective (bundle (Y:=Y) A) :=
  Function.LeftInverse.injective (g := extract A) (extracted A)

theorem bundle_dot (v : K → Y → ℂ) :
    dot (bundle A w) (bundle A v) = ∑ i, dot (w i) (v i) := by
  rw [dot,Fintype.sum_prod_type,sum_comm]
  change (∑ y, dot (expand A.vec (fun i => w i y)) (expand A.vec (fun i => v i y))) = _
  simp only [A.coordinates]
  unfold dot
  rw [sum_comm]

theorem bundle_mass : weight (bundle A w) = ∑ i, weight (w i) := by
  apply Complex.ofReal_injective
  rw [← dot_self,bundle_dot,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => dot_self _

omit [Fintype Y] in
theorem bundle_zero : bundle A w = 0 ↔ w = 0 := by
  have h : bundle A (0:K → Y → ℂ) = 0 := by funext z;simp [bundle,expand]
  rw [← h,(injective_bundle A).eq_iff]

omit [Fintype Y] in
theorem bundle_line (x : X) :
    (fun y => bundle A w (x,y)) = expand w (fun i => A.vec i x) := by
  funext y
  exact sum_congr rfl (fun i _ => mul_comm ..)

end ClockNetwork.Witness
