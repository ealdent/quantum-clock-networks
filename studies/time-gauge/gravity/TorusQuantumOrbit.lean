import TorusQuantumBase

/-! # Translation equivariance with arbitrary homogeneous input -/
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

open LatticeLift
open LatticeChart (shifted shifted_add shifted_scale shifted_delta avg_diag_shift orbit_coordinates)

variable {S : Finset Site} {s c : ℝ} (u : TorusModuli.Chart S s c) {d : Input S}

/-- Translations rotate the wave quadratures and leave the two shear vectors fixed. -/
def orbit (v : Point) (x : TorusModuli.Coord S) : TorusModuli.Coord S :=
  (x.1,LatticeChart.orbit v x.2)

def action (v : Point) (d : Input S) : Input S :=
  (d.1,orbit v d.2.1,orbit v d.2.2)

theorem orbit_field (v : Point) (x : TorusModuli.Coord S) :
    TorusModuli.field (orbit v x) = shifted v (TorusModuli.field x) := by
  have he : shifted v (TorusModuli.uniform x.1) = TorusModuli.uniform x.1 := by
    funext i j
    change translate v ((TorusModuli.matrix x.1 i j) • (1 : R)) = _
    rw [translate_smul]
    rfl
  rw [TorusModuli.field,TorusModuli.field,shifted_add,he,orbit,LatticeChart.field_orbit]

theorem orbit_Z (v : Point) (hd : Inside s u.t d) (he : Inside s u.t (action v d)) :
    u.Z (action v d) = shifted v (u.Z d) := by
  apply u.regular.aligned.eqv
  constructor
  · change (g (u.core (action v d))).q = shifted v (g (u.core d)).q
    rw [u.metric he,u.metric hd,shifted_add,shifted_delta,← orbit_field]
    rfl
  · constructor
    · rw [he.amount,hd.amount]; rfl
    · rw [he.prepare,hd.prepare,shifted_scale,← orbit_field]; rfl

theorem invariant_on (v : Point) (hd : Inside s u.t d) (he : Inside s u.t (action v d)) :
    u.H (action v d) = u.H d := by
  rw [TorusModuli.Chart.H,TorusModuli.Chart.H,orbit_Z u v hd he,avg_diag_shift]
  simp only [TorusModuli.coordPair,action,orbit,orbit_coordinates]

#print axioms orbit_field
#print axioms orbit_Z
#print axioms invariant_on

end ADM.Quantum.TorusQuantum
