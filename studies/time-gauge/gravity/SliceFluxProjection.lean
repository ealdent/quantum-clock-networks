import SliceFluxReading

/-! # The signed probability slope is a bounded coordinate of the strong response -/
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
open Tidal.Fock (Space ground code)
open WaveSharp (Momentum)
open WaveSharp.Particles (H)
open Quantum.AntiWick (basis basis_left)

def coefficientPort (i : Index) : H →L[ℝ] ℝ :=
  (weight i.1)⁻¹ •
    ((if i.2 then Complex.imCLM else Complex.reCLM).comp
      ((innerSL ℂ (basis Momentum (code i.1.val ::ₘ 0))).restrictScalars ℝ))

theorem coefficientPort_apply (i : Index) (a : H) :
    coefficientPort i a = (weight i.1)⁻¹ *
      (if i.2 then (a (code i.1.val ::ₘ 0)).im else (a (code i.1.val ::ₘ 0)).re) := by
  rw [coefficientPort,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
  rw [← basis_left]
  split <;> rfl

theorem coefficientPort_sample (h : Spacelike T) (i : Index) (F : Data) :
    coefficientPort i (sample T F ground) = avg (dot F (wave T i)) := by
  rw [coefficientPort_apply,sample_entry h,ordinary_coefficient h]
  have hw := (weight_pos i.1).ne'
  rcases i with ⟨m,b⟩
  cases b <;> simp only [phasor,Bool.false_eq_true,↓reduceIte] <;> dsimp only at hw <;>
    field_simp
#print axioms coefficientPort_apply
#print axioms coefficientPort_sample

end ADM.Slice.GraphFlux
