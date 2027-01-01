import SliceFluxEntry

/-! # Both real graph quadratures equal the signed curvature phase -/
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

def component (T : R) (u : Slot) (m : Label) (x : Point) : ℂ :=
  ⟨eval x (slot (wave T (m,false)) u),eval x (slot (wave T (m,true)) u)⟩

theorem slot_datum (T : R) (u : Slot) (m : Label) (r : ℝ) (x : Point) :
    eval x (slot (datum T m r) u) = signedFactor m.val.1 m.val.2 u *
      Real.cos (arg T (freq m.val.1) m.val.1 r x) := by
  cases u <;>
    simp only [slot,datum,times,field,plane,map_smul,smul_eq_mul,C_eval,signedFactor,
      orthogonalPartner,Pi.smul_apply,div_eq_mul_inv]
  ring

theorem component_eq (T : R) (u : Slot) (m : Label) (x : Point) :
    component T u m x =
      (signedFactor m.val.1 m.val.2 u : ℂ) *
        WaveSharp.phase (freq m.val.1 * eval x T - WaveSharp.angle m.val.1 x) := by
  rw [component,Tidal.Mode.phase_trig]
  apply Complex.ext <;>
    simp [wave,offset,slot_datum,arg,WaveSharp.angle,LocalHessian.phase,
      ← sub_eq_add_neg,Real.cos_sub_pi_div_two,-Complex.ofReal_cos,-Complex.ofReal_sin]

#print axioms slot_datum
#print axioms component_eq

end ADM.Slice.GraphFlux
