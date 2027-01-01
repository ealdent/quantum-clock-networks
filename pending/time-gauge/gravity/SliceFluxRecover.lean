import SliceFluxColumn

/-! # Uniquely identify the induced inverse metric from normal order effects -/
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
open Tidal.Fock (ground Core)
open WaveSharp.Particles (H)

/-- Difference of the two ordered derivative vectors on the vacuum. -/
def contrast (T W W' : R) (j : I) (F : Data) : H :=
  successive T W W' (sn j) (cs j) 0 0 F ground -
  successive T W W' (cs j) (sn j) 0 0 F ground

def Fits (T W W' : R) (Q : Tensor R) : Prop :=
  ∀ j F, contrast T W W' j F = sample T (drag (fun i => Q i j) F) ground

theorem inverse_fits (h : Spacelike T) (W W' : R) :
    Fits T W W' (up T W) := by
  intro j F
  rw [contrast,normals h,recover_column]

theorem fits_iff (h : Spacelike T) (W W' : R) (Q : Tensor R) :
    Fits T W W' Q ↔ Q = up T W := by
  constructor
  · intro hf
    have hv (j : I) : (fun i => Q i j) = fun i => up T W i j :=
      shift_injective h (fun F => (hf j F).symm.trans (inverse_fits h W W' j F))
    exact funext fun i => funext fun j => congrFun (hv j) i
  · rintro rfl
    exact inverse_fits h W W'

theorem sees_column (h : Spacelike T) {W : R} (hw : ∀ x, 0 < eval x W)
    (W' : R) (j : I) : ∃ F, contrast T W W' j F ≠ 0 := by
  by_contra! hn
  have he : (fun i => up T W i j) = (0 : Vec R) :=
    shift_injective h (fun F => by rw [← inverse_fits h W W' j F,shift_zero h,hn])
  have ha := congrArg (eval (0:Point)) (congrFun he j)
  have hh := hw 0
  simp only [Pi.zero_apply,up,map_zero,map_mul,map_add,map_pow,
    mul_assoc,← sq] at ha
  have hp : 0 < eval 0 W ^ 2 *
      (1 + eval 0 (invRoot T) ^ 2 * eval 0 (normal T j) ^ 2) := by positivity
  exact hp.ne' ha
#print axioms inverse_fits
#print axioms fits_iff
#print axioms sees_column

end ADM.Slice.GraphFlux.ProperNormal
