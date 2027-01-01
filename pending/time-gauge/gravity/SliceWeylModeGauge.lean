import SliceWeylModeTrace

/-! # Linearized curvature ignores infinitesimal diffeomorphism and conformal gauge -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

/-- The derivative part of the coordinate Riemann formula expressed in terms
of the differentiated connection, using commuting partials. -/
theorem curvature_connection (D : Four) (hd : ∀ a b, D a b = D b a)
    (hs : ∀ a b, Symmetric (D a b)) (i j k l : Axis) :
    curvature D i j k l = connection (D k) l j i - connection (D l) k j i := by
  unfold curvature connection
  rw [hd k l,hd k j,hd k i,hd l j,hd l i,hs i k l j,hs i l k j]
  ring

/-- Third derivatives of a lowered infinitesimal coordinate displacement.
The first three slots are differentiations, the fourth is the component. -/
structure Commuting (T : Four) : Prop where
  first : ∀ i j k l, T i j k l = T j i k l
  last : ∀ i j k l, T i j k l = T i k j l

def gauge (T : Four) : Four := fun i j k l => T i j k l + T i j l k

/-- Hessian contribution from 2 φ η, with F the Hessian of φ. -/
def pureTrace (F : Two) : Four := fun i j k l => 2 * F i j * flat k l

theorem curvature_gauge {T : Four} (h : Commuting T) : curvature (gauge T) = 0 := by
  funext i j k l
  simp only [curvature,gauge,Pi.zero_apply,h.first,h.last]
  ring

theorem curvature_trace (F : Two) :
    curvature (pureTrace F) = kul flat (-F) := by
  funext i j k l
  simp only [curvature,pureTrace,kul,Pi.neg_apply]
  ring

theorem weyl_zero (g b : Two) : weyl g b 0 = 0 := by
  apply add_left_cancel (a := weyl g b 0)
  rw [← weyl_add,add_zero,add_zero]

theorem linear_gauge (D : Four) {T : Four} (h : Commuting T) {F : Two} :
    linear (D + gauge T + pureTrace F) = linear D := by
  simp only [linear,curvature_add,weyl_add,curvature_gauge h,
    curvature_trace F,flat_dual.weyl_kul,add_zero]

#print axioms curvature_connection
#print axioms linear_gauge
end ADM.Slice.Tidal.Mode
