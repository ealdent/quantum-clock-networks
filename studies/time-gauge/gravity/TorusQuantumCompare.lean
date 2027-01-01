import TorusQuantumBase
import LatticeCompatibilityEmbed

/-! # Compatibility of nonlinear moduli charts on common physical inputs -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 990000

variable {S T : Finset Site} {s t c : ℝ}
  (u : TorusModuli.Chart S s c) (v : TorusModuli.Chart T t c)
  {d : Input S} {e : Input T}

theorem core_eq_of_field (hu : Inside s u.t d) (hv : Inside t v.t e)
    (hx : TorusModuli.field d.2.1 = TorusModuli.field e.2.1) : u.core d = v.core e := by
  apply Subtype.ext
  rw [← data_eq (u.core d),← data_eq (v.core e),u.phi,v.phi,u.metric hu,v.metric hv,hx]

theorem Z_eq_of_fields (hu : Inside s u.t d) (hv : Inside t v.t e)
    (hr : d.1 = e.1) (hx : TorusModuli.field d.2.1 = TorusModuli.field e.2.1)
    (hp : TorusModuli.field d.2.2 = TorusModuli.field e.2.2) : u.Z d = v.Z e := by
  refine u.bounds.compare v.bounds u.regular v.regular u.solves v.solves
    (s := TorusModuli.bind s u.t d) (t := TorusModuli.bind t v.t e)
    (core_eq_of_field u v hu hv hx) ?_ ?_
  · rw [hu.amount,hv.amount,hr]
  · rw [hu.prepare,hv.prepare,hr,hp]

/-- Equality does not require equal radii, centers, coefficient records or cutoffs. -/
theorem H_eq_of_fields (hu : Inside s u.t d) (hv : Inside t v.t e)
    (hr : d.1 = e.1) (hx : TorusModuli.field d.2.1 = TorusModuli.field e.2.1)
    (hp : TorusModuli.field d.2.2 = TorusModuli.field e.2.2) : u.H d = v.H e := by
  rw [TorusModuli.Chart.H,TorusModuli.Chart.H,← TorusModuli.field_pair,
    ← TorusModuli.field_pair,Z_eq_of_fields u v hu hv hr hx hp,hx,hp,hr]

/-- Extend just the wave coordinates and leave all five shear components intact. -/
def growCoord (k : S ⊆ T) (x : TorusModuli.Coord S) : TorusModuli.Coord T :=
  (x.1,LatticeChart.embedCoord k x.2)

theorem field_grow (k : S ⊆ T) (x : TorusModuli.Coord S) :
    TorusModuli.field (growCoord k x) = TorusModuli.field x := by
  simp only [TorusModuli.field,growCoord,LatticeChart.field_embedCoord]

#print axioms H_eq_of_fields
#print axioms field_grow

end ADM.Quantum.TorusQuantum
