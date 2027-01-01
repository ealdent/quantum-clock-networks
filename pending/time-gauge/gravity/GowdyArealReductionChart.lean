import GowdyArealReduction

/-! # The complete chart of vacuum data before quotient by translations -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

open Cauchy
variable {d : Data} {s c L ε : ℝ} {φ γ : Field}

variable {R : ℝ}

open Set
def Shell (x : Chart) := x.data.Circle ∧ x.data.momentum = 0

structure Realizes (ε L R : ℝ) (x : Chart) (φ γ : Field) : Prop where
  ell : x.ell = log L
  dev : Development (original ε L R x.data) (R/L) (γ (R/L,0)) φ γ
  pi : logMomentum ε L (R/L) (original ε L R x.data) γ = x.piL

variable {x y : Chart} {ψ η : Field}

theorem admissible (h : Realizes ε L R x φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) : Shell x := by
  apply (full_data x.data hε hL hR x.piL).mp
  refine ⟨_,⟨φ,γ,h.dev,h.pi⟩,?_⟩
  rintro k ⟨v,w,hv,hk⟩
  exact ((determined hv (div_pos hR hL) hε hL _).mp hk).trans
    ((determined h.dev (div_pos hR hL) hε hL _).mp h.pi).symm

theorem exists_realization (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (x : Chart) :
    (∃ φ γ, Realizes ε L R x φ γ) ↔ x.ell = log L ∧ Shell x := by
  constructor
  · rintro ⟨φ,γ,h⟩
    exact ⟨h.ell,admissible h hε hL hR⟩
  rintro ⟨hl,hz⟩
  obtain ⟨b,⟨φ,γ,h,hp⟩,_⟩ := (full_data x.data hε hL hR x.piL).mpr hz
  exact ⟨φ,γ,hl,by rw [h.base]; exact h,hp⟩

theorem unique_realization (h : Realizes ε L R x φ γ) (k : Realizes ε L R x ψ η)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) :
    EqOn φ ψ halfPlane ∧ EqOn γ η halfPlane := by
  have ht := div_pos hR hL
  have he := ((determined k.dev ht hε hL _).mp k.pi).trans
    ((determined h.dev ht hε hL _).mp h.pi).symm
  have hh := k.dev
  rw [he] at hh
  exact h.dev.unique hh ht

theorem chart_of_trace (h : Development d (R/L) c φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) :
    Realizes ε L R ⟨log L,piAt ε L φ γ R,normalize ε L R d⟩ φ γ := by
  constructor
  · rfl
  · change Development (original ε L R (normalize ε L R d)) _ _ _ _
    rw [(invert hε hL hR d).1,h.base]
    exact h
  · change logMomentum _ _ _ (original ε L R (normalize ε L R d)) _ = piAt ε L φ γ R
    rw [(invert hε hL hR d).1,piAt_eq h.trace]

theorem realized_variation (h : Realizes ε L R x φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (v : Chart) (hv : v.data.Circle) :
    HasDerivAt (fun t => ham ε R (x.along v t)) (ratePair ε L R φ γ v) 0 := by
  have he := hamilton h.dev hε hL hR v hv
  dsimp only at he
  rw [(invert hε hL hR _).2,piAt_eq h.dev.trace,h.pi,← h.ell] at he
  exact he

#print axioms admissible
#print axioms exists_realization
#print axioms unique_realization
#print axioms chart_of_trace
#print axioms realized_variation

end ADM.Gowdy.ArealReduction
