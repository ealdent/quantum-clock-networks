import ChernGrade
import ChernFamily
import WeightRestriction
import WeightDomainCharacter

/-! # A continuum of exact normalized algebraic solutions

Each solution is a character on the restricted algebra. All act on the
same test space, independently of the lapse, scalar coupling and Λ.
They assign zero to the volume. -/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler HJ Weight
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 200000

theorem label_allowed : Allowed label := Or.inr rfl
theorem volume_allowed (N : R) : Allowed (smearedVolume N) := Or.inl (Or.inr (top_volume N))

theorem not_base : ¬ Base label := by
  intro h
  obtain ⟨z,hz⟩ := surjective 1
  have e : region.calculus.value z label = 0 :=
    congrFun (congrArg Subtype.val (h.active.vanish weight_zero)) z
  exact one_ne_zero (hz.symm.trans e)

open Classical in
def assignment (t : ℝ) (a : L) : ℝ := if a = label then t else 0

theorem assignment_label (t : ℝ) : assignment t label = t := by simp [assignment]

theorem Base.killed (t : ℝ) {a : L} (ha : Base a) : Killed Allowed (assignment t) a :=
  ⟨Or.inl ha,by simp only [assignment,if_neg (show a ≠ label from fun e => not_base (e ▸ ha))]⟩

theorem consistent (t : ℝ) : Consistent Allowed (assignment t) := by
  obtain ⟨z,hz⟩ := surjective t
  have e {p : Poly L} (hp : Poly.Uses Allowed p) :
      Poly.ev (assignment t) p = Poly.ev (projection z) p := by
    induction p with
    | lit => rfl
    | atom a =>
      rw [Poly.ev_atom,Poly.ev_atom]
      rcases hp with h | rfl
      · exact (h.killed t).2.trans (active_zero z h.active).symm
      · rw [assignment_label,survives z weight_zero]
        exact hz.symm
    | add _ _ hi hj => rw [Poly.ev_add,Poly.ev_add,hi hp.1,hj hp.2]
    | mul _ _ hi hj => rw [Poly.ev_mul,Poly.ev_mul,hi hp.1,hj hp.2]
  intro p q hp hq h
  rw [e hp,e hq]
  exact projection_eq (hp.weaken fun _ a => a.eigen) (hq.weaken fun _ a => a.eigen) h z

theorem stable (t : ℝ) : Stable Allowed (assignment t) where
  consistent := consistent t
  zero := (base_of_zero (map_zero ofLabel)).killed t
  shift X _ ha := (ha.shift X).killed t
  metricShift N M _ ha := (ha.structure_shift N M).killed t
  contraction N _ _ ha hb := (ha.contract N hb).killed t
  potential u Λ N :=
    ⟨_,_,Base.killed t (Or.inl ⟨1/2,le_rfl,by norm_num,scale_curvature N⟩),
      Base.killed t (Or.inr (top_potential_all u Λ N)),potential_eq u Λ N⟩

abbrev Test := ↥(domain Allowed)
def character (t : ℝ) : Test →ₗ[ℂ] ℂ := evalAt (consistent t)
def observable : Test := ⟨atom label,atom_mem label_allowed⟩

theorem character_spec (t : ℝ) : Character (character t) := evalAt_character _

theorem character_label (t : ℝ) : character t observable = (t : ℂ) := by
  rw [character,observable,evalAt_atom _ label_allowed,assignment_label]

theorem character_injective : Function.Injective character := by
  intro t u h
  exact Complex.ofReal_injective ((character_label t).symm.trans
    ((LinearMap.congr_fun h observable).trans (character_label u)))

theorem character_volume (t : ℝ) (N : R) (p : Test) :
    character t ⟨mult (smearedVolume N) p.val,mult_mem (volume_allowed N) p.property⟩ = 0 :=
  (Silent.of_mult (consistent t) (Base.killed t (Or.inr (top_volume N))) p.property).value _

theorem constraints (t : ℝ) (p : Test) :
    (∀ u Λ N, character t ((stable t).normalOp u Λ N p) = 0) ∧
    (∀ X, character t ((stable t).tangentOp X p) = 0) ∧
    (∀ N M, character t ((stable t).deformOp N M p) = 0) :=
  ⟨fun u Λ N => ((stable t).normal_silent u Λ N p.property).value _,
   fun X => ((stable t).tangent_silent X p.property).value _,
   fun N M => ((stable t).deform_silent N M p.property).value _⟩

#print axioms not_base
#print axioms consistent
#print axioms stable
#print axioms character_spec
#print axioms character_label
#print axioms character_injective
#print axioms character_volume
#print axioms constraints
end ADM.Quantum.Chern
