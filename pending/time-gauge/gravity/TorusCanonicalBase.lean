import TorusQuadraticImplement

/-! # Symplectic operations that preserve the total number domain and the neutral sector. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
abbrev Motion := Space ≃ₗᵢ[ℂ] Space

structure Admissible (U : Motion) : Prop where
  domain : ∀ x : Space, regular (U x) ↔ regular x
  charge : ∀ x : Space, U x ∈ neutral ↔ x ∈ neutral

structure Row (U : Motion) (i : Site) (a b : ℂ) : Prop where
  lower : ∀ d : Bool, ∀ x : Space, regular x →
    fullAnnihilate (.inr (i,d)) (U x) =
      U (a • fullAnnihilate (.inr (i,d)) x + b • fullCreate (.inr (i,!d)) x)
  raise : ∀ d : Bool, ∀ x : Space, regular x →
    fullCreate (.inr (i,d)) (U x) =
      U (conj a • fullCreate (.inr (i,d)) x + conj b • fullAnnihilate (.inr (i,!d)) x)

structure Leaves (U : Motion) (j : AllMode) : Prop where
  lower : ∀ x : Space, regular x → fullAnnihilate j (U x) = U (fullAnnihilate j x)
  raise : ∀ x : Space, regular x → fullCreate j (U x) = U (fullCreate j x)

variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

theorem Admissible.thenDo (h : Admissible U) (k : Admissible V) : Admissible (U.trans V) where
  domain x := (k.domain _).trans (h.domain x)
  charge x := (k.charge _).trans (h.charge x)

theorem Admissible.inv (h : Admissible U) : Admissible U.symm where
  domain x := by simpa using (h.domain (U.symm x)).symm
  charge x := by simpa using (h.charge (U.symm x)).symm

theorem Leaves.thenDo (h : Leaves U j) (k : Leaves V j) (hu : Admissible U) :
    Leaves (U.trans V) j where
  lower x hx := by
    rw [LinearIsometryEquiv.trans_apply,k.lower _ ((hu.domain _).mpr hx),h.lower _ hx]
    rfl
  raise x hx := by
    rw [LinearIsometryEquiv.trans_apply,k.raise _ ((hu.domain _).mpr hx),h.raise _ hx]
    rfl

theorem Leaves.inv (h : Leaves U j) (hu : Admissible U) : Leaves U.symm j where
  lower x hx := by
    apply U.injective
    rw [←h.lower _ ((hu.inv.domain _).mpr hx)]
    simp
  raise x hx := by
    apply U.injective
    rw [←h.raise _ ((hu.inv.domain _).mpr hx)]
    simp

theorem Row.of_leaves (h : ∀ d, Leaves U (.inr (i,d))) :
    Row U i 1 0 where
  lower d x hx := by simp [(h d).lower _ hx]
  raise d x hx := by simp [(h d).raise _ hx]
#print axioms Admissible.thenDo
#print axioms Admissible.inv
#print axioms Leaves.thenDo
#print axioms Leaves.inv
#print axioms Row.of_leaves

end ADM.Quantum.Osgood.Quadratic.Canonical
