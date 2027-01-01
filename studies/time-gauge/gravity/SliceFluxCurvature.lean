import SliceFluxComponent

/-! # Match a single unsmeared metric mode to its tetrad curvature -/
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
open Tidal.Mode (signedFactor signedCreation read)
open HJ.Flow

/-- Orthonormal-frame Weyl response of the actual metric mode at one
    event. Only a single coefficient is evaluated at a point. -/
def curvature (c ħ : ℝ) (τ : R) (u : Slot) (m : Label) (x : Point) : ℂ :=
  ((size c (eval x τ) ^ 2)⁻¹ : ℝ) *
    signedCreation ħ (read c m.property m.val.2 u (eval x τ) x)

theorem curvature_identity (c : ℝ) {ħ : ℝ} (hh : 0 ≤ ħ) (τ : R)
    (u : Slot) (m : Label) (x : Point) :
    curvature c ħ τ u m x =
      (eval x (gain c ħ τ):ℂ) * weight m * component (conformal c τ) u m x := by
  rw [curvature,Tidal.Mode.signed_read c hh,gain_eval,Tidal.scale,component_eq,conformal_eval,
    weight]
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_ofNat]
  ring

def means (f : Point → ℝ) : ℝ :=
  (∫ a in (0:ℝ)..2 * π, ∫ b in (0:ℝ)..2 * π, ∫ c in (0:ℝ)..2 * π, f ![a,b,c]) /
    (2 * π)^3

def average (f : Point → ℂ) : ℂ :=
  ⟨means (fun x => (f x).re),means (fun x => (f x).im)⟩

theorem means_eval (g : R) : means (fun x => eval x g) = avg g :=
  (avg_apply _).symm

#print axioms curvature_identity
#print axioms means_eval

end ADM.Slice.GraphFlux
