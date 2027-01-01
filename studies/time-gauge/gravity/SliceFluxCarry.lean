import SliceFluxPath
import SliceFluxDetectorRows

/-! # Readings carried by the diffeomorphism of marked detectors -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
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
open WaveSharp.Particles (H)
open Tidal.Fock (Space Core ground)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : R → Data → E} {L : H →L[ℝ] E} {x : Core}

def Reads (f : R → Data → E) (L : H →L[ℝ] E) (x : Core) : Prop :=
  ∀ T, Spacelike T → ∀ F, f T F = L (sample T F x)

theorem reads_sample (x : Core) : Reads (fun T F => sample T F x) (.id ℝ H) x :=
  fun _ _ _ => rfl

theorem reads_port {V : R} (k : Spacelike V) {y : Space} (hy : ‖y‖=1) (i : Index) :
    Reads (reading k y i) (coefficientPort i) ground := by
  intro U h F
  rw [reading_eq h k hy,coefficientPort_sample h]

theorem Reads.path (p : Reads f L x) {U : ℝ → R} {F : ℝ → Data} {M : R} {A : Data}
    (h : Spacelike (U 0)) (hu : JetVariation U M) (hf : Rows F A) :
    HasDerivAt (fun s : ℝ => f (U s) (F s))
      (L (sample (U 0) (tangentDensity (U 0) M (F 0) A) x)) 0 := by
  refine (L.hasFDerivAt.comp_hasDerivAt 0 (sample_path h hu hf x)).congr_of_eventuallyEq ?_
  filter_upwards [jet_space h hu] with s hs
  exact p _ hs _

def carry (f : R → Data → E) (T W M : R) (X : Vec R) (F : Data) (s : ℝ) :=
  f (deformHeight T W M s) (pushDensity (velocity T W M X) F s)

theorem Reads.carry_deriv (p : Reads f L x) (h : Spacelike T)
    (W M : R) (X : Vec R) (F : Data) :
    HasDerivAt (carry f T W M X F) (L (changeReading T W M X F x)) 0 := by
  have hd := p.path (U:=deformHeight T W M)
    (by simpa only [deformHeight,_root_.zero_smul,add_zero] using h)
    (JetVariation.line T (b T W M)) (density_rows (velocity T W M X) F)
  simpa only [carry,deformHeight,pushDensity_zero,_root_.zero_smul,add_zero,changeReading,motion]
    using hd
#print axioms reads_sample
#print axioms reads_port
#print axioms Reads.path
#print axioms Reads.carry_deriv

end ADM.Slice.GraphFlux.ProperNormal
