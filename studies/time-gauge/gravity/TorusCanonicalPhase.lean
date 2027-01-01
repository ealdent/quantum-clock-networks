import TorusCanonicalRelational

/-! # Choosing a continuous phase without changing a measurement. -/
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


variable (s c : ℝ) (A : Finset Site)

/-- A continuous representative of the local detector frame. Its adjoint
action is identical to that of the instantaneous canonical data. -/
def continuousDial (t : ℝ) :=
  (spin_spec s c A t).good.restrict.symm.trans
    ((dial s c A 0).trans (physicalU s c A 0 t))

theorem spin_continuous (x : ↥neutral) :
    Continuous (fun t => (spin_spec s c A t).good.restrict x) := by
  have h : ∀ i, Continuous (fun t => only A (wave s c t) i) := by
    intro i
    by_cases hi : i ∈ A
    · simp only [only,if_pos hi,wave,waveAngle]; fun_prop
    simp only [only,if_neg hi]
    exact continuous_const
  exact (rotate_continuous h x.val).subtype_mk
    (fun t => ((spin_spec s c A t).good.charge _).mpr x.property)

theorem dial_continuous (x : ↥neutral) : Continuous (fun t => continuousDial s c A t x) := by
  exact continuous_motion s c A continuous_const continuous_id
    ((dial s c A 0).continuous.comp (reverse (spin_continuous s c A) x))

theorem beam_continuous {T : Type} [TopologicalSpace T] {p q : T → ℝ}
    (hp : Continuous p) (hq : Continuous q) (x : ↥neutral) :
    Continuous (fun z => beam s c (p z) (q z) x) :=
  move (fun y => (light_continuous s c y).comp hq)
    ((reverse (light_continuous s c) x).comp hp)

theorem continuous_phase (hc : c ≠ 0) (t : ℝ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : ↥neutral, continuousDial s c A t x = z • dial s c A t x := by
  obtain ⟨z,hz,h⟩ := frame_factor s c A t hc (meter_spec s c A 0) (meter_spec s c A t)
  refine ⟨z,hz,fun x => Subtype.ext ?_⟩
  change propagate s c A 0 t (meter s c A 0 ((spinning s c A t).symm x.val)) =
    z • meter s c A t x.val
  rw [h,LinearIsometryEquiv.apply_symm_apply]

theorem preferred (hc : c ≠ 0) (t : ℝ) (P : End) :
    observe (continuousDial s c A t) P = observe (dial s c A t) P := by
  obtain ⟨_,_,h⟩ := continuous_phase s c A hc t
  exact observe_phase h P

theorem preferred_inv (hc : c ≠ 0) (t : ℝ) (P : End) :
    observe (dial s c A t).symm P = observe (continuousDial s c A t).symm P := by
  apply (observe_move _ _ _).mp
  rw [preferred s c A hc,observe_inv]

#print axioms spin_continuous
#print axioms dial_continuous
#print axioms beam_continuous
#print axioms continuous_phase
#print axioms preferred
#print axioms preferred_inv

end ADM.Quantum.Osgood.Quadratic.Canonical
