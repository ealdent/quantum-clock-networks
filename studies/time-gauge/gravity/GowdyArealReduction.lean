import GowdyArealReductionGenerator

/-! # Hamilton's equation tested against every periodic variation, including scale -/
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

open ArealCharge (line)
variable {e : Data}

open ArealCanonical (position)
def ratePair (ε L R : ℝ) (φ γ : Field) (v : Chart) :=
  -deriv (piAt ε L φ γ) R * v.ell +
    ∫ x in 0..2*π, dt (position L φ) (R,x) * v.data.p x -
      dt (ArealCanonical.momentum ε L φ) (R,x) * v.data.g x

def ham (ε R : ℝ) (z : Chart) := energyAt ε R z.data z.ell

theorem traces (h : Trace d (R/L) φ) (ε : ℝ) :
    (fun x => position L φ (R,x)) = (normalize ε L R d).g ∧
    (fun x => ArealCanonical.momentum ε L φ (R,x)) = (normalize ε L R d).p := by
  constructor <;> funext x <;>
    simp only [position,ArealCanonical.momentum,normalize,(h x).1,(h x).2]

theorem trajectory_pair (h : Development d (R/L) c φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (v : Chart) :
    ratePair ε L R φ γ v =
      deriv (energyAt ε R (normalize ε L R d)) (log L) * v.ell +
        velocityPair ε L R (normalize ε L R d) v.data := by
  rw [ratePair,(backreaction h hε hL hR).deriv,neg_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  obtain ⟨ht,hp⟩ := ArealCanonical.equations hε hL hR h.field.regular h.wave x
  dsimp only
  rw [ht,hp]
  have hdx : dx (dx (position L φ)) (R,x) = deriv (deriv (normalize ε L R d).g) x := by
    change deriv (deriv (fun y => position L φ (R,y))) x = _
    rw [(traces h.trace ε).1]
  rw [hdx,show position L φ (R,x) = _ from congrFun (traces h.trace ε).1 x,
    show ArealCanonical.momentum ε L φ (R,x) = _ from congrFun (traces h.trace ε).2 x]

/-- Evaluate the variation at the actual metric and its canonically
normalized data. The test v may also vary the global scale. -/
theorem hamilton (h : Development d (R/L) c φ γ)
    (hε : ε^2 = 1) (hL : 0 < L) (hR : 0 < R) (v : Chart) (hv : v.data.Circle) :
    let z : Chart := ⟨log L,piAt ε L φ γ R,normalize ε L R d⟩
    HasDerivAt (fun t => ham ε R (z.along v t)) (ratePair ε L R φ γ v) 0 := by
  intro z
  rw [trajectory_pair h hε hL hR]
  exact first_variation hL hR (normalized_circle ε L R (h.necessary (div_pos hR hL)).1)
    hv ε v.ell

#print axioms traces
#print axioms trajectory_pair
#print axioms hamilton

end ADM.Gowdy.ArealReduction
