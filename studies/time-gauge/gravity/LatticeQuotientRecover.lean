import LatticeQuotientGeometry
import LatticeDynamics
import LatticeChartRead

/-! A physical matching test. The same spatial translation matches the
reconstructed metric and momentum iff it matches all chart coordinates. -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}
open LatticeLift LatticeReduced

private theorem coordinate_probe (i : ↥S) (b : Fin 2) (x : Coord S) :
    dotCoord (unitCoord i b) x = x i b := by
  classical
  simp [dotCoord, unitCoord, ite_mul, -Fin.sum_univ_two, -Finset.univ_eq_attach]

variable (u : Chart S s c) {x y : Input S}

theorem Chart.tt_projection (x : Input S) (r : Coord S) :
    avg (pair (field r) (u.P x)) = Real.exp (-(2*x.1)) * dotCoord r x.2.2 := by
  have hh : avg (pair (field r) (field x.2.2)) = dotCoord r x.2.2 := by
    rw [field,field,coordinate_pair,coordinate_sum]
    simp only [dotCoord,Fin.sum_univ_two]
  have hi := field_trig r
  rw [Chart.P,pair_add,pair_rate,map_add,map_smul,(u.complement x).cut _
    hi.sym hi.trace hi.div,add_zero,hh,smul_eq_mul]

private theorem recover_momentum {a : Point} (h₁ : x.1 = y.1)
    (hp : u.P x = shifted a (u.P y)) : x.2.2 = orbit a y.2.2 := by
  have he (r : Coord S) : dotCoord (orbit a r) x.2.2 = dotCoord (orbit a r) (orbit a y.2.2) := by
    apply mul_left_cancel₀ (Real.exp_pos (-(2*x.1))).ne'
    rw [← u.tt_projection x, dotCoord_orbit, h₁, ← u.tt_projection y, field_orbit,
      hp, avg_pair_shift]
  funext i b
  have h := he (orbit (-a) (unitCoord i b))
  rwa [orbit_comp,add_neg_cancel,orbit_at_zero,coordinate_probe,coordinate_probe] at h

/-- A pointwise criterion entirely in terms of the physical fields.
The translated y is automatically admissible once it matches x. -/
theorem Chart.translated_iff (a : Point) (hx : Inside s u.t x) (hy : Inside s u.t y) :
    x = action a y ↔ u.q x = shifted a (u.q y) ∧ (u.W x).P = shifted a (u.W y).P := by
  constructor
  · rintro rfl
    exact ⟨u.translated_metric a hy hx,u.translated_momentum a hy hx⟩
  rintro ⟨hq,hw⟩
  have h₁ : x.1 = y.1 := by
    rw [← u.scale_read hx 0, hq, shifted_scaleAt, u.scale_read hy]
  have h₂ : x.2.1 = orbit a y.2.1 := by
    have he := hq
    rw [u.physical_metric hx,u.physical_metric hy,h₁,shifted_scale,shifted_add,
      shifted_delta,←field_orbit] at he
    have ht := congrArg (fun z : Tensor R => Real.exp (-(2*y.1)) • z - delta) he
    simp only [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul,
      add_sub_cancel_left] at ht
    simpa only [extract_field] using congrArg (extract S) ht
  have hv := translated_volumeCovector (z:=u.z x) (w:=u.z y) hq
  change c • (volumeCovector (u.z x) 1).1 + u.P x =
    shifted a (c • (volumeCovector (u.z y) 1).1 + u.P y) at hw
  rw [hv,shifted_add,shifted_scale] at hw
  have hP := congrArg (fun z : Tensor R => z - c • shifted a (volumeCovector (u.z y) 1).1) hw
  simp only [add_sub_cancel_left] at hP
  have h₃ := recover_momentum u (a:=a) h₁ hP
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem Chart.same_orbit_iff (hx : Inside s u.t x) (hy : Inside s u.t y) :
    SameOrbit x y ↔ ∃ a : Point,
      u.q x = shifted a (u.q y) ∧ (u.W x).P = shifted a (u.W y).P :=
  exists_congr fun a => u.translated_iff a hx hy

#print axioms Chart.translated_iff
#print axioms Chart.same_orbit_iff
end ADM.Quantum.LatticeChart
