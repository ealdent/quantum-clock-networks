import Formal.ClockToleranceSide

/-!
Expand the trial vector in an orthonormal family
of physical start cells, all with the same reference.
Bessel's inequality bounds the output in those cells.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y))
variable (t : Sharp L T) (e : Effect T)
variable (r : Y → ℂ) (h : weight r = 1) (p : Choice d)
def cells (r : Y → ℂ) (h : weight r = 1) : Family (Choice d) (Space d X × Y) where
  vec q := col L q start r
  orth q w := by
    rw [col,col,dot_product,pair_cell,dot_self,h,Complex.ofReal_one,mul_one]
    simp [valid,Offset.start]

def probe := expand (fun q => col L q start r) (stripe p)
def residual := defect L T (Offset.flat d) (Offset.flat d)
def component (q : Choice d) :=
  dot (col L q start r) (residual L T (probe L r p))

include h in
theorem probe_size : weight (probe L r p) = 2*n d := by
  apply Complex.ofReal_injective
  rw [← dot_self,← stripe_weight p,← dot_self]
  exact (cells L r h).coordinates ..

theorem action (q : Choice d) :
    component L T r p q =
      sides p (fun w => dot (col L q start r) (residual L T (col L w start r))) := by
  have f : residual L T (probe L r p) =
      expand (fun w => residual L T (col L w start r)) (stripe p) := by
    simp only [probe,expand_eq,map_sum,map_smul]
  rw [component,f,right_sum,stripe_sum]

include h in
theorem bessel {b : ℝ} (w : Witness.BoundedBy (residual L T) b) :
    weight (component L T r p) ≤ b * (2*n d) := by
  have j := ((cells L r h).bessel (residual L T (probe L r p))).trans (w _)
  rw [probe_size L r h] at j
  exact j

end ClockNetwork.Tolerance
