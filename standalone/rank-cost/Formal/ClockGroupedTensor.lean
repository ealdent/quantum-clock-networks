import Formal.ClockGroupedPartition

/-!
Product tests suffice for an operator identity and for preservation
of inner products. This supplies both statements for entangled inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Witness Selection

theorem dot_sum_left (f : I → X → ℂ) (v : X → ℂ) :
    dot (∑ i, f i) v = ∑ i, dot (f i) v := by
  rw [← dual,dot_sum_r,map_sum]
  simp only [dual]

def visit (A : Operator X) (B : Offset.Map Y Z) : Offset.Map (X × Y) (X × Z) where
  toFun u t := A (fun x => B (fun y => u (x,y)) t.2) t.1
  map_add' u v := by
    funext t
    let f (w : X × Y → ℂ) := fun x => B (fun y => w (x,y)) t.2
    have m : f (u+v) = f u + f v := by
      funext x
      exact congrFun (map_add B (fun y => u (x,y)) (fun y => v (x,y))) _
    change A (f (u+v)) t.1 = _
    rw [m,map_add]
    rfl
  map_smul' c u := by
    funext t
    let f (w : X × Y → ℂ) := fun x => B (fun y => w (x,y)) t.2
    have m : f (c • u) = c • f u := by
      funext x
      exact congrFun (map_smul B c (fun y => u (x,y))) _
    change A (f (c • u)) t.1 = _
    rw [m,map_smul]
    rfl

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem visit_product (A : Operator X) (B : Offset.Map Y Z) (u : X → ℂ) (v : Y → ℂ) :
    visit A B (product u v) = product (A u) (B v) := by
  funext t
  have m (x : X) : (fun y => product u v (x,y)) = u x • v := rfl
  have n (z : Z) : (fun x => u x * B v z) = B v z • u := by
    funext x
    exact mul_comm ..
  simp only [visit,LinearMap.coe_mk,AddHom.coe_mk,m,map_smul,Pi.smul_apply,smul_eq_mul,n]
  exact mul_comm ..

omit [Fintype Y] in
theorem columns (u : X × Y → ℂ) :
    ∑ x, product (Meter.ket x) (fun y => u (x,y)) = u := by
  funext t
  simp [sum_apply,product,Meter.ket]

omit [Fintype Y] [Fintype Z] in
theorem extend (A B : Offset.Map (X × Y) Z) (h : ∀ u v, A (product u v) = B (product u v))
    (w : X × Y → ℂ) : A w = B w := by
  rw [← columns w,map_sum,map_sum]
  exact sum_congr rfl fun _ _ => h ..

end ClockNetwork.Grouped
