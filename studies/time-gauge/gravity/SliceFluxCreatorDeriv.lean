import SliceFluxMajorant
import SliceFluxDeformCurve

/-! # The tangent creation vector for simultaneous test and graph motion -/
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
variable {a : ℝ → Index → ℝ} {b : Index → ℝ} {s : ℝ}

theorem phasor_parts (u : Index → ℝ) (m : Label) :
    phasor u m = ((2 * weight m * u (m,false) : ℝ) : ℂ) +
      ((2 * weight m * u (m,true) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [phasor]

theorem phasor_deriv (ha : ∀ i, HasDerivAt (fun t => a t i) (b i) s) (m : Label) :
    HasDerivAt (fun t => phasor (a t) m) (phasor b m) s := by
  simp only [phasor_parts]
  exact ((ha _).const_mul _).ofReal_comp.add (((ha _).const_mul _).ofReal_comp.mul_const _)

variable {F : ℝ → Data} {G : Data} {N : R}

theorem derivative_at (h : Spacelike (T+s • N))
    (hf : Velocity (fun t => F (s+t)) G) (i : Index) :
    HasDerivAt (fun t : ℝ => coefficient (T+t • N) i (F t))
      (coefficient (T+s • N) i (G - rate (T+s • N) N (F s))) s := by
  have hd := hf.coefficient h N i
  simp only [add_zero] at hd
  rw [← sub_self s] at hd
  have ht := hd.comp_sub_const s s
  convert ht using 1
  funext t
  rw [add_assoc,← add_smul,show s+(t-s)=t by ring]

theorem creator_deriv (h : Spacelike (T+s • N)) (hf : Velocity (fun t => F (s+t)) G)
    (m : Label) :
    HasDerivAt (fun t : ℝ => creator (T+t • N) (F t) m.val)
      (creator (T+s • N) (G - rate (T+s • N) N (F s)) m.val) s := by
  simp only [creator_val]
  exact phasor_deriv (a:=fun t i => coefficient (T+t • N) i (F t))
    (derivative_at h hf) m

#print axioms phasor_parts
#print axioms phasor_deriv
#print axioms derivative_at
#print axioms creator_deriv

end ADM.Slice.GraphFlux
