import SliceFluxCurvature

/-! # The graph creation vector is the integral of the metric-derived response -/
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
open Tidal (Slot)
open HJ.Flow
variable {c ħ : ℝ} {τ : R}

def detector (h : Spacelike (conformal c τ)) (ħ : ℝ) (u : Slot) (g : R) : Data :=
  plain h (single (g * gain c ħ τ) u)

theorem detector_read (h : Spacelike (conformal c τ)) (ħ : ℝ) (u : Slot) (g : R)
    (m : Label) (b : Bool) :
    2 * weight m * coefficient (conformal c τ) (m,b) (detector h ħ u g) =
      avg (weight m • (g * gain c ħ τ * slot (wave (conformal c τ) (m,b)) u)) := by
  rw [detector,plain_read,dot_single,map_smul,smul_eq_mul]
  ring

theorem smeared (h : Spacelike (conformal c τ)) (hh : 0 ≤ ħ) (u : Slot) (g : R) (m : Label) :
    creator (conformal c τ) (detector h ħ u g) m.val =
      average (fun x => eval x g * curvature c ħ τ u m x) := by
  rw [creator_val,phasor,detector_read,detector_read,average]
  congr 1
  all_goals
    rw [← means_eval]
    apply congrArg means
    funext x
    rw [curvature_identity c hh]
    simp only [map_smul,map_mul,smul_eq_mul,component,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring

#print axioms detector_read
#print axioms smeared

end ADM.Slice.GraphFlux
