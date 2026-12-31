import SliceFluxRows
import SliceFluxRowInverse

/-! # Differentiating the actual moving detector density -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
open ProperNormal

theorem Rows.drag_op {F : ℝ → Data} {A : Data} {V : ℝ → Vec R} {Z : Vec R}
    (hf : Rows F A) (hv : ∀ i, JetVariation (fun s => V s i) (Z i)) :
    Rows (fun s => drag (V s) (F s)) (drag Z (F 0) + drag (V 0) A) := by
  have hd := (Rows.sum Finset.univ (fun s i => GraphFlux.spatial i (V s i • F s))
    (fun i => GraphFlux.spatial i (Z i • F 0 + V 0 i • A))
    (fun i _ => (hf.smul (hv i)).spatial i)).neg
  simpa only [drag,map_add,Finset.sum_add_distrib,neg_add] using hd

theorem density_rows (X : Vec R) (F : Data) : Rows (pushDensity X F) (drag X F) :=
  rows_iff.mpr (pushDensity_jet X F)

theorem Rows.tangent {U V : ℝ → R} {M B : R} {F G : ℝ → Data} {D J : Data}
    (hf : Rows F D) (hg : Rows G J) (hu : JetVariation U M)
    (hv : JetVariation V B) (h : Spacelike (U 0)) :
    Rows (fun s => tangentDensity (U s) (V s) (F s) (G s))
      (J + curlOp (B • inverseAt (U 0) (F 0) + V 0 • invRate (U 0) M (F 0) D)) :=
  hg.add (((hf.inverse hu h).smul hv).curl)
#print axioms Rows.drag_op
#print axioms density_rows
#print axioms Rows.tangent

end ADM.Slice.GraphFlux
