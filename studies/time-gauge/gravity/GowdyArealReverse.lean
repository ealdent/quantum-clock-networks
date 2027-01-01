import GowdyArealReverseTower

/-! # The exact propagator for reversed canonical momentum

Apply the same conjugation at both endpoints. Its square is the
identity, so the propagator is complex-linear and composes exactly.
The Weyl covariance statement uses the reversed transfer at every
site, prior to restriction to spatially invariant states. -/

noncomputable section
namespace ADM.Gowdy.ArealReverse
open Weyl UV MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 2400

open Product
open Physical (Sector Local rotate shift fixed Covariant)

def evolution (s t : Time) : Op Sector :=
  (J.trans (Physical.evolution s t)).trans J

theorem evolution_apply (s t : Time) (x : Sector) :
    evolution s t x = J (Physical.evolution s t (J x)) := rfl

theorem identity (s : Time) (x : Sector) : evolution s s x = x := by
  rw [evolution_apply,Physical.identity,J_J]

theorem composition (s t u : Time) (x : Sector) :
    evolution t u (evolution s t x) = evolution s u x := by
  rw [evolution_apply,evolution_apply,J_J,Physical.composition,evolution_apply]

theorem continuity :
    Continuous (fun z : Time × Time × Sector => evolution z.1 z.2.1 z.2.2) :=
  by
    have hf : Continuous (fun z : Time × Time × Sector => (z.1,z.2.1,J z.2.2)) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (J.continuous.comp (continuous_snd.comp continuous_snd)))
    have hg := J.continuous.comp (Physical.continuity.comp hf)
    simpa only [Function.comp_def,evolution_apply] using hg

theorem covariant (s t : Time) :
    Covariant (fun i => rev (Fock.transfer s t i)) (evolution s t) := by
  intro i z x
  rw [evolution_apply,J_local,Physical.covariant s t i (flip z),J_local,
    flip_transfer,evolution_apply]

theorem evolution_rotate (s t : Time) (θ : ℕ → ℝ) (x : Sector) :
    rotate θ (evolution s t x) = evolution s t (rotate θ x) := by
  rw [evolution_apply,evolution_apply,J_rotate,← Physical.evolution_rotate,J_rotate]

theorem evolution_shift (s t : Time) (δ : ℝ) (x : Sector) :
    shift δ (evolution s t x) = evolution s t (shift δ x) :=
  evolution_rotate s t (Physical.angles δ) x

theorem evolution_fixed (s t : Time) (x : fixed) : evolution s t x.val ∈ fixed := by
  intro δ
  rw [evolution_shift,x.property δ]

def evolve (s t : Time) : Op fixed :=
  (J₀.trans (Physical.evolve s t)).trans J₀

theorem evolve_apply (s t : Time) (x : fixed) :
    evolve s t x = J₀ (Physical.evolve s t (J₀ x)) := rfl

theorem evolve_val (s t : Time) (x : fixed) :
    (evolve s t x).val = evolution s t x.val := rfl

theorem evolve_self (s : Time) (x : fixed) : evolve s s x = x :=
  Subtype.ext (identity s x.val)

theorem evolve_comp (s t u : Time) (x : fixed) :
    evolve t u (evolve s t x) = evolve s u x :=
  Subtype.ext (composition s t u x.val)

theorem evolve_symm (s t : Time) : (evolve s t).symm = evolve t s := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (evolve s t).injective
  rw [LinearIsometryEquiv.apply_symm_apply,evolve_comp,evolve_self]

theorem evolve_joint :
    Continuous (fun z : Time × Time × fixed => evolve z.1 z.2.1 z.2.2) :=
  by
    have hf : Continuous (fun z : Time × Time × fixed => (z.1,z.2.1,J₀ z.2.2)) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (J₀.continuous.comp (continuous_snd.comp continuous_snd)))
    have hg := J₀.continuous.comp (Physical.evolve_joint.comp hf)
    simpa only [Function.comp_def,evolve_apply] using hg

theorem evolve_J₀ (s t : Time) (x : fixed) :
    evolve s t (J₀ x) = J₀ (Physical.evolve s t x) := by
  rw [evolve_apply,J₀_J₀]

/-- Conjugation preserves the full joint position law. -/
theorem born_J (x : Sector) :
    Position₂.born (Position₂.observe (J x)) = Position₂.born (Position₂.observe x) := by
  unfold Position₂.born Position.born
  apply withDensity_congr_ae
  filter_upwards [J_ae x] with p hp
  simp only [hp,norm_star]

/-- With conjugate launch states, both orientations give identical
joint position statistics at the common reading. -/
theorem born_evolve (s t : Time) (x : fixed) :
    Position₂.born (Position₂.observe (evolve s t (J₀ x)).val) =
      Position₂.born (Position₂.observe (Physical.evolve s t x).val) := by
  rw [evolve_J₀,J₀_val,born_J]

theorem born_vacuum (s t : Time) :
    Position₂.born (Position₂.observe (evolve s t Physical.vacuum).val) =
      Position₂.born (Position₂.observe (Physical.evolve s t Physical.vacuum).val) := by
  simpa only [J₀_vacuum] using born_evolve s t Physical.vacuum

#print axioms evolution
#print axioms evolution_apply
#print axioms identity
#print axioms composition
#print axioms continuity
#print axioms covariant
#print axioms evolution_rotate
#print axioms evolution_shift
#print axioms evolution_fixed
#print axioms evolve
#print axioms evolve_apply
#print axioms evolve_val
#print axioms evolve_self
#print axioms evolve_comp
#print axioms evolve_symm
#print axioms evolve_joint
#print axioms evolve_J₀
#print axioms born_J
#print axioms born_evolve
#print axioms born_vacuum

end ADM.Gowdy.ArealReverse
