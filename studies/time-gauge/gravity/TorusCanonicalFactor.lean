import TorusCanonicalMeter
import TorusCanonicalClosure

/-! # Free phase between the two instantaneous detector frames. -/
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
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


def geometry (s c t : ℝ) : Scheme where
  p i := sendA (1/gain s c i) t
  q i := sendB (1/gain s c i) t
  apply A := meter s c A t
  acts A := meter_spec s c A t

def dial (s c : ℝ) (A : Finset Site) (t : ℝ) : Physical :=
  (geometry s c t).restrict A

def light (s c t : ℝ) : Physical :=
  (rotate_admissible (wave s c t)).restrict

def beam (s c p q : ℝ) : Physical :=
  (light s c p).symm.trans (light s c q)

variable (s : ℝ) {c : ℝ} (A : Finset Site) (t : ℝ)

theorem spin_observe {P : End} (hp : Supported A P) :
    observe (spin_spec s c A t).good.restrict P = observe (light s c t) P := by
  refine observe_on (spin_spec s c A t).good (rotate_admissible (wave s c t)) hp
    (spin_spec s c A t).rows (fun i _ => ?_)
  exact rotate_row _ i

theorem observe_phase {W Z : Physical} {z : ℂ}
    (h : ∀ x : ↥neutral, W x = z • Z x) (P : End) :
    observe W P = observe Z P := by
  refine ContinuousLinearMap.ext fun x => W.injective ?_
  rw [observe_apply,LinearIsometryEquiv.apply_symm_apply,h,h,observe_apply,
    LinearIsometryEquiv.apply_symm_apply,map_smul]

theorem calibrated_zero (hc : c ≠ 0) {P : End} (hp : Supported A P) :
    observe (dial s c A 0) (transport s c A 0 t P) =
      observe (light s c t) (observe (dial s c A t) P) := by
  have hf : transport s c A 0 t P = observe (physicalU s c A 0 t) P := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [observe_apply,physicalU_reverse,transport_apply]
  rw [hf,←spin_observe s A t (show Supported A (observe (dial s c A t) P) from (meter_spec s c A t).preserves hp),
    observe_trans,observe_trans]
  obtain ⟨z,_,hz⟩ := frame_factor s c A t hc (meter_spec s c A 0) (meter_spec s c A t)
  exact observe_phase (z:=z) (fun x => Subtype.ext (hz x.val)) P

theorem calibrated (hc : c ≠ 0) (r : ℝ) {P : End} (hp : Supported A P)
    (ht : Supported A (transport s c A r t P)) :
    observe (dial s c A r) (transport s c A r t P) =
      observe (beam s c r t) (observe (dial s c A t) P) := by
  rw [beam,←observe_trans,←observe_move,←calibrated_zero s A r hc ht,transport_comp]
  exact calibrated_zero s A t hc hp

#print axioms spin_observe
#print axioms observe_phase
#print axioms calibrated_zero
#print axioms calibrated

end ADM.Quantum.Osgood.Quadratic.Canonical
