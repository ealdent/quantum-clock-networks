import SliceFluxFockMove

/-! # The vacuum action already distinguishes the full radiative quotient -/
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
open Tidal.Fock (Core Space embed ground vector j code)
variable {U : R} {F G : Data}

theorem vacuum_entry (h : Spacelike T) (F : Data) (m : Tidal.Fock.Mode) :
    j (vector (observable h F ground)) (code m ::ₘ 0) = creator T F m :=
  Tidal.Fock.vacuum_coeff (creator_sum h F) m

theorem phasor_injective {a b : Index → ℝ} (e : phasor a = phasor b) : a = b := by
  funext i
  obtain ⟨m,c⟩ := i
  have hp := (mul_pos zero_lt_two (weight_pos m)).ne'
  apply mul_left_cancel₀ hp
  cases c
  · exact congrArg Complex.re (congrFun e m)
  · exact congrArg Complex.im (congrFun e m)

theorem from_ground (h : Spacelike T) (k : Spacelike U)
    (e : observable h F ground = observable k G ground) (i : Index) :
    coefficient T i F = coefficient U i G := by
  suffices he : phasor (fun j => coefficient T j F) = phasor (fun j => coefficient U j G) from
    congrFun (phasor_injective he) i
  funext m
  rw [← creator_val,← creator_val,← vacuum_entry h,← vacuum_entry k,e]

theorem observable_iff (h : Spacelike T) (k : Spacelike U) :
    observable h F = observable k G ↔ ∀ i, coefficient T i F = coefficient U i G := by
  constructor
  · intro e
    exact from_ground h k (DFunLike.congr_fun e Tidal.Fock.ground)
  · intro e
    apply observable_eq
    funext j
    simp only [creator,phasor,e]

#print axioms vacuum_entry
#print axioms phasor_injective
#print axioms from_ground
#print axioms observable_iff

end ADM.Slice.GraphFlux
