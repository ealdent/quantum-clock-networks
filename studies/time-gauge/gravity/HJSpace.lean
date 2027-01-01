import HJCyclic
import HJScale

/-!
# The space of integrated local functionals

Two local expressions represent the same element precisely when their
normalized integrals agree at every configuration. Differentiating that
equality along each configuration curve fixes the momentum uniquely.
The contractions and vector fields therefore descend to the image.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

def integralMap : L →ₗ[ℝ] (Q → ℝ) where
  toFun a z := region.calculus.value z a
  map_add' a b := by
    funext z
    change avg (region.read z (a+b)) = avg (region.read z a) + avg (region.read z b)
    rw [map_add, map_add]
  map_smul' c a := by
    funext z
    change avg (region.read z (c • a)) = c • avg (region.read z a)
    rw [map_smul, map_smul]

abbrev Integrated : Type := ↥(LinearMap.range integralMap)

def ofLabel : L →ₗ[ℝ] Integrated := integralMap.rangeRestrict

@[simp] theorem ofLabel_eval (a : L) (z : Q) :
    (ofLabel a).val z = region.calculus.value z a := rfl

theorem ofLabel_surjective : Function.Surjective ofLabel := by
  intro f
  obtain ⟨a,ha⟩ := f.property
  exact ⟨a,Subtype.ext ha⟩

theorem ofLabel_eq (a b : L) :
    ofLabel a = ofLabel b ↔ ∀ z, region.calculus.value z a = region.calculus.value z b :=
  ⟨fun h z => congrFun (congrArg Subtype.val h) z, fun h => Subtype.ext (funext h)⟩

private def rawMomentum (z : Q) (f : Integrated) : Fields J :=
  region.calculus.momentum z f.property.choose

private theorem raw_derivative (z : Q) (f : Integrated) (v : Fields J) :
    HasDerivAt (fun r => f.val (region.calculus.vary z v r))
      (region.calculus.pair (rawMomentum z f) v) 0 := by
  have e : integralMap f.property.choose = f.val := f.property.choose_spec
  rw [← e]
  exact region.calculus.dval z v _

/-- A real-linear momentum on the space of integrated values. -/
def momentumAt (z : Q) : Integrated →ₗ[ℝ] Fields J where
  toFun := rawMomentum z
  map_add' f g := by
    apply region.calculus.separate
    intro v
    rw [map_add, LinearMap.add_apply]
    exact (raw_derivative z (f + g) v).unique ((raw_derivative z f v).add (raw_derivative z g v))
  map_smul' c f := by
    apply region.calculus.separate
    intro v
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact (raw_derivative z (c • f) v).unique ((raw_derivative z f v).const_mul c)

theorem momentumAt_deriv (z : Q) (f : Integrated) (v : Fields J) :
    HasDerivAt (fun r => f.val (region.calculus.vary z v r))
      (region.calculus.pair (momentumAt z f) v) 0 := raw_derivative z f v

@[simp] theorem momentumAt_label (z : Q) (a : L) :
    momentumAt z (ofLabel a) = region.calculus.momentum z a := by
  apply region.calculus.separate
  intro v
  exact (momentumAt_deriv z (ofLabel a) v).unique (region.calculus.dval z v a)

private def contract (N : R) (f g : Integrated) : Integrated :=
  ⟨fun z => region.calculus.pair (momentumAt z f)
    ((normal (Interaction.const 0) 0 N).A z (momentumAt z g)), by
      obtain ⟨a,rfl⟩ := ofLabel_surjective f
      obtain ⟨b,rfl⟩ := ofLabel_surjective g
      refine ⟨γ N a b, ?_⟩
      funext z
      rw [momentumAt_label, momentumAt_label]
      exact ((normal (Interaction.const 0) 0 N).sym z).on_atom a b⟩

def pairAt (N : R) : Integrated →ₗ[ℝ] Integrated →ₗ[ℝ] Integrated := by
  refine LinearMap.mk₂ ℝ (contract N) ?_ ?_ ?_ ?_
  all_goals
    intros
    apply Subtype.ext
    funext z
    simp only [contract, Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply,
      Pi.smul_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

theorem pairAt_eval (N : R) (f g : Integrated) (z : Q) :
    (pairAt N f g).val z = region.calculus.pair (momentumAt z f)
      ((normal (Interaction.const 0) 0 N).A z (momentumAt z g)) := rfl

@[simp] theorem pairAt_label (N : R) (a b : L) :
    pairAt N (ofLabel a) (ofLabel b) = ofLabel (γ N a b) := by
  apply Subtype.ext
  funext z
  rw [pairAt_eval, momentumAt_label, momentumAt_label, ofLabel_eval]
  exact (((normal (Interaction.const 0) 0 N).sym z).on_atom a b).symm

/-- The same construction works for any of the admitted vector fields,
including a field-dependent displacement. -/
def directionAt (s : region.calculus.Shift) : Module.End ℝ Integrated where
  toFun f := ⟨fun z => region.calculus.pair (momentumAt z f) (s.X z), by
    obtain ⟨a,rfl⟩ := ofLabel_surjective f
    refine ⟨s.S a, ?_⟩
    funext z
    rw [momentumAt_label]
    exact s.value z a⟩
  map_add' f g := by
    apply Subtype.ext
    funext z
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply]
  map_smul' c f := by
    apply Subtype.ext
    funext z
    simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply]
    rfl

theorem directionAt_eval (s : region.calculus.Shift) (f : Integrated) (z : Q) :
    (directionAt s f).val z = region.calculus.pair (momentumAt z f) (s.X z) := rfl

theorem directionAt_label (s : region.calculus.Shift) (a : L) :
    directionAt s (ofLabel a) = ofLabel (s.S a) := by
  apply Subtype.ext
  funext z
  rw [directionAt_eval, momentumAt_label, ofLabel_eval, s.value]

def shiftAt (X : Vec R) : Module.End ℝ Integrated := directionAt (tangent X)
def scaleAt : Module.End ℝ Integrated := directionAt metricDilation

@[simp] theorem shiftAt_label (X : Vec R) (a : L) :
    shiftAt X (ofLabel a) = ofLabel ((tangent X).S a) := directionAt_label _ _

@[simp] theorem scaleAt_label (a : L) :
    scaleAt (ofLabel a) = ofLabel (metricDilation.S a) := directionAt_label _ _

#print axioms ofLabel_surjective
#print axioms ofLabel_eq
#print axioms momentumAt_deriv
#print axioms momentumAt_label
#print axioms pairAt_label
#print axioms directionAt_label
#print axioms shiftAt_label
#print axioms scaleAt_label
end ADM.Quantum.HJ
