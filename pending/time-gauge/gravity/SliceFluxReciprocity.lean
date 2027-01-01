import SliceFluxPropagation

/-! # Antisymmetry between detectors on arbitrary spacelike graphs -/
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
variable {U : R}

theorem response_sum (h : Spacelike T) (U : R) (F G : Data) :
    HasSum (fun i => 2 * (twist (fun j => coefficient T j F) i * coefficient U i G))
      (flux U (response h U F) G) := by
  refine (flux_build U U (extracted h F).twist_rapid G).congr_fun fun i => ?_
  rw [← test_apply,test_wave,mul_left_comm]

theorem reciprocity (h : Spacelike T) (k : Spacelike U) (F G : Data) :
    flux U (response h U F) G = -flux T (response k T G) F := by
  apply (response_sum h U F G).unique
  refine (flipIndex.hasSum_iff.mpr (response_sum k T G F).neg).congr_fun ?_
  rintro ⟨m,b⟩
  cases b <;> simp [flipIndex,twist,ν] <;> ring

theorem vanishing_flux (T : R) (F G : Data)
    (hs : ∀ x, ¬ ZeroAt G x → ZeroAt F x) : flux T F G = 0 := by
  have he : density T F G = 0 := by
    apply eval_ext
    intro x
    rw [map_zero]
    by_cases h : ZeroAt G x
    · exact h.density_zero _ _
    exact (hs x h).zero_density _ _
  rw [flux,he,map_zero]

#print axioms response_sum
#print axioms reciprocity
#print axioms vanishing_flux

end ADM.Slice.GraphFlux
