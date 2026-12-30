import TorusHomogeneousADM
import LatticeChartFlowODE

/-! # The empty wave section is an exact subsystem of the infinite chart -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusMetric
open LatticeAtlas (atomTT atom_pack toSequence)
variable {v : State}

theorem pure_lift (e : Input ∅) : Pure (includeFinite ∅ e) := by
  have hz (w : LatticeChart.Coord ∅) : toSequence ∅ w = 0 := by
    have h0 : w = 0 := by
      funext i
      exact False.elim (Finset.notMem_empty _ i.property)
    rw [h0,map_zero]
  exact ⟨hz _,hz _⟩

private theorem wave_projection {x : Coord} (h : x.2 = 0) (i : Index) :
    avg (pair (atomTT i) (frame x)) = 0 := by
  rw [← field_pair,atom_pack,frame_read,h]
  simp [coefficient]

theorem Rate.shear (hr : Rate u d v) (j : Fin 5) :
    v.2.1.1 j = u.velocity d (shearUnit j) ∧ v.2.2.1 j = u.force d (shearUnit j) := by
  simpa only [frame_hom] using And.intro (hr.position.1 j) (hr.momentum.1 j)

/-- A projected shear Hamiltonian orbit satisfies the velocity and momentum
tests on *all* modes, including every mode omitted from the finite system. -/
theorem full_rate (u : Atlas s c) (e : Input ∅) (hd : Ball s u.t (includeFinite ∅ e)) :
    Rate u (includeFinite ∅ e) (includeFinite ∅ (u.flow ∅ e)) := by
  have h (j : Fin 5) := Smooth.retained_shear hd j ∅
  simp only [project_include,(pure_lift e).truncate] at h
  have h' := pure_lift (u.flow ∅ e)
  refine ⟨rfl,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro j
    rw [frame_hom]
    exact (h j).1
  · intro i
    rw [wave_projection h'.1,(wave_zero u hd (pure_lift e) i).1]
  · intro j
    rw [frame_hom]
    exact (h j).2
  · intro i
    rw [wave_projection h'.2,(wave_zero u hd (pure_lift e) i).2]

theorem flow_smooth (u : Atlas s c) {e : Input ∅} (hd : Ball s u.t (includeFinite ∅ e)) :
    ContDiffAt ℝ ∞ (u.flow ∅) e := by
  apply TorusModuli.Response.canonicalField_smooth
  exact (u.analytic_H hd).contDiffAt.comp e (includeFinite ∅).contDiff.contDiffAt

#print axioms full_rate
#print axioms flow_smooth

end ADM.Quantum.TorusAtlas.Homogeneous
