import SliceFluxSample

/-! # Iterated strong derivatives of ordinary curvature readings -/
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
open Tidal.Fock (Core)
open WaveSharp.Particles (H)

/-- Outer velocity (M,D), inner (N,E), mixed (B,J). -/
def secondTest (T M N B : R) (F D E J : Data) : Data :=
  tangentDensity T M (tangentDensity T N F E)
    (J + curlOp (B • inverseAt T F + N • invRate T M F D))

def readTwice (T M N B : R) (F D E J : Data) (x : Core) : H :=
  deriv (fun s : ℝ => deriv (fun t : ℝ =>
    sample (T+s • M+t • (N+s • B)) (F+s • D+t • (E+s • J)) x) 0) 0

theorem tangentDensity_family (h : Spacelike T) (M N B : R) (F D E J : Data) :
    Tangent (fun s : ℝ => tangentDensity (T+s • M) (N+s • B) (F+s • D) (E+s • J))
      (fun s => J + curlOp (B • inverseAt (T+s • M) (F+s • D) +
        (N+s • B) • invRate (T+s • M) M (F+s • D) D)) :=
  (Tangent.line E J).add ((((Tangent.line F D).inverse h M).smul_line N B).curl)

theorem second_deriv (h : Spacelike T) (M N B : R) (F D E J : Data) (x : Core) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ =>
      sample (T+s • M+t • (N+s • B)) (F+s • D+t • (E+s • J)) x) 0)
      (sample T (secondTest T M N B F D E J) x) 0 := by
  have hd := sample_deriv h M (tangentDensity_family h M N B F D E J) x
  simp only [_root_.zero_smul,add_zero] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [h.line M] with s hs
  exact (sample_affine hs _ _ _ x).deriv

theorem readTwice_eq (h : Spacelike T) (M N B : R) (F D E J : Data) (x : Core) :
    readTwice T M N B F D E J x = sample T (secondTest T M N B F D E J) x :=
  (second_deriv h M N B F D E J x).deriv
#print axioms tangentDensity_family
#print axioms second_deriv
#print axioms readTwice_eq

end ADM.Slice.GraphFlux
