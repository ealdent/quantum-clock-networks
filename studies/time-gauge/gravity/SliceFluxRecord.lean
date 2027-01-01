import SliceFluxCalibration

/-! # Identify a proper clock graph and expansion from binary pulse derivatives -/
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
open Tidal.Fock (Space)
variable {V : R} {x y : Space} {c d : ℝ} {τ σ : R}

/-- Four functional comparisons. The profiles f are arbitrary smooth
    scalar tests. All preparations are compared to the same signed reference. -/
structure SameRecord (k : Spacelike V) (x y : Space)
    (T W D U Z E : R) : Prop where
  alongAxis : Locked k x y T U axial
  across : Locked k x y T U oblique
  first : ∀ u f, once k x T W u f = once k y U Z u f
  second : ∀ u f, twice k x T W D u f = twice k y U Z E u f

theorem SameRecord.unique {k : Spacelike V} {W D U Z E : R}
    (rec : SameRecord k x y T W D U Z E) (h : Spacelike T) (g : Spacelike U)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hw : ∀ z, 0 < eval z W) :
    T = U ∧ W = Z ∧ D = E := by
  obtain ⟨ha,hb,hc,hd⟩ := rec
  obtain rfl := graph_identified h g hx hy ha hb
  obtain rfl := once_identifies h hx hy hc
  exact ⟨rfl,rfl,twice_identifies h hx hy hw hd⟩

theorem same_record_iff (k : Spacelike V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : Spacelike (conformal c τ)) (g : Spacelike (conformal d σ)) :
    SameRecord k x y
      (conformal c τ) (reciprocalScale c (conformal c τ)) (reciprocalSlope c)
      (conformal d σ) (reciprocalScale d (conformal d σ)) (reciprocalSlope d) ↔
      c = d ∧ τ = σ := by
  constructor
  · intro he
    obtain ⟨ht,_,hd⟩ := he.unique h g hx hy (reciprocalScale_pos c τ)
    obtain rfl := slope_injective hd
    exact ⟨rfl,time_injective c ht⟩
  · rintro ⟨rfl,rfl⟩
    constructor
    · intro u f
      rw [reading_eq h k hx,reading_eq h k hy]
    · intro u f
      rw [reading_eq h k hx,reading_eq h k hy]
    · intro u f
      rw [once_eq h k hx,once_eq h k hy]
    · intro u f
      rw [twice,twice,orderPort_eq h k hx,orderPort_eq h k hy]
#print axioms SameRecord.unique
#print axioms same_record_iff

end ADM.Slice.GraphFlux.ProperNormal
