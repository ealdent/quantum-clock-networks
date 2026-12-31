import SliceFluxDetect

/-! # Finite propagation by conservation and pointwise positivity -/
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
variable {U : R} {F : Data} {a : Index → ℝ} {x : Point}

/-- Agreement in a neighborhood of every label at which the test sees a signal. -/
def SameOn (F : Data) (T U : R) : Prop := ∀ y, ¬ ZeroAt F y → Same y T U

theorem SameOn.read (h : SameOn F T U) (i : Index) :
    coefficient T i F = coefficient U i F := by
  have he : density T F (wave T i) = density U F (wave U i) := by
    apply eval_ext
    intro y
    by_cases hz : ZeroAt F y
    · rw [hz.zero_density,hz.zero_density]
    exact density_at (h y hz) (EqAt.refl F y) (wave_at (h y hz).value i)
  simp only [coefficient,LinearMap.smul_apply,test_apply,flux,he]

theorem SameOn.response_eq (h : SameOn F T U) (ht : Spacelike T) (hu : Spacelike U) (V : R) :
    response ht V F = response hu V F := by
  apply build_congr
  intro i
  simp only [twist,h.read]

theorem SameOn.energy {ha : Rapid a} (h : SameOn (build T ha) T U) (hu : Spacelike U) (x : Point) :
    eval x (density T (build T ha) (build T ha)) =
      eval x (density U (build U ha) (build U ha)) := by
  have hp : ∀ y, 0 ≤ eval y (density U (build U ha) (build U ha) -
      density T (build T ha) (build T ha)) := by
    intro y
    rw [map_sub]
    by_cases hz : ZeroAt (build T ha) y
    · rw [hz.zero_density,sub_zero]
      exact density_nonneg hu _ _
    have he := build_at (h y hz).value ha
    rw [density_at (h y hz) he he,sub_self]
  have he := vanish hp (by rw [map_sub,sub_eq_zero]; exact conserved U T ha ha) x
  rw [map_sub,sub_eq_zero] at he
  exact he.symm

/-- Deforming only zero-data regions cannot create new radiation there. -/
theorem SameOn.propagate {ha : Rapid a} (h : SameOn (build T ha) T U) (hu : Spacelike U)
    (hz : ZeroAt (build T ha) x) : ZeroAt (build U ha) x := by
  apply detect hu
  rw [← h.energy hu,hz.zero_density]

#print axioms SameOn.read
#print axioms SameOn.response_eq
#print axioms SameOn.energy
#print axioms SameOn.propagate

end ADM.Slice.GraphFlux
