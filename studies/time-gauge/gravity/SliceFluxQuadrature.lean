import SliceFluxTest

/-! # Independent real quadratures of the complete signed mode system -/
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
/-- All nonzero signed torus momenta with both polarizations.
    The sign of the momentum is independent of phase quadrature. -/
abbrev Label := {m : Lattice × Fin 2 // m.1 ≠ 0}
abbrev Index := Label × Bool

def offset : Bool → ℝ
  | false => 0
  | true => -(π/2)

def datum (T : R) (m : Label) (r : ℝ) : Data :=
  times (plane m.val.1 m.val.2) (C T (freq m.val.1) m.val.1 r)

def wave (T : R) (i : Index) : Data := datum T i.1 (offset i.2)

theorem datum_flux (T : R) (m n : Label) (r s : ℝ) :
    flux T (datum T m r) (datum T n s) =
      if m=n then 2 * Real.cos (r-s) else 0 := by
  rw [flux,datum,datum,density_times,mode_flux T m.property n.property]
  simp only [Subtype.ext_iff,Prod.ext_iff]

theorem offset_cos (i j : Bool) :
    Real.cos (offset i-offset j) = if i=j then 1 else 0 := by
  cases i <;> cases j <;> simp [offset,Real.cos_pi_div_two]

theorem wave_flux (T : R) (i j : Index) :
    flux T (wave T i) (wave T j) = if i=j then 2 else 0 := by
  rw [wave,wave,datum_flux,offset_cos]
  simp only [Prod.ext_iff]
  split_ifs <;> norm_num <;> tauto

#print axioms datum_flux
#print axioms offset_cos
#print axioms wave_flux

end ADM.Slice.GraphFlux
