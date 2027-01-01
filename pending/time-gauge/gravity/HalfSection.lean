import HalfRepresentation

/-! # The cylinder polynomial has a canonical lift back to actual metric tests -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
open HalfFock (P B polys_induction field lit)
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1100000

def actual (v : Interaction) (z : Q) := region.read z (halfDensity * v.val)

theorem actual_eval (v : Interaction) (f : R) (z : Q) :
    (region.calculus.value z (generator v f) : ℂ) = B f (actual v z) := by
  change (avg (region.read z _) : ℂ) = _
  rw [generator,smearedHalf,mul_assoc,map_mul (region.read _),Region.read_const]
  rfl

theorem lifts (v : Interaction) (p : P) :
    ∃ q : Space v, ∀ z, q.val.val z = p.val (actual v z) := by
  induction p using polys_induction with
  | constant c =>
    refine ⟨c • start _,?_⟩
    intro z
    change (c • seed).val z = c
    rw [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,seed_apply,mul_one]
  | add p q ih ik =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ik
    exact ⟨a+b,fun z => congrArg₂ (·+·) (ha z) (hb z)⟩
  | step f p ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨Weight.insert (generator_allowed v f) a,fun z => ?_⟩
    rw [insert_val,mult_apply,actual_eval,ha]
    rfl

def sectionMap (v : Interaction) : P →ₗ[ℂ] Space v where
  toFun p := (lifts v p).choose
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    exact ((lifts v (p+q)).choose_spec z).trans
      (congrArg₂ (·+·) ((lifts v p).choose_spec z).symm ((lifts v q).choose_spec z).symm)
  map_smul' c p := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    exact ((lifts v (c • p)).choose_spec z).trans
      (congrArg (c • ·) ((lifts v p).choose_spec z).symm)

variable {v : Interaction}

theorem section_val (v : Interaction) (p : P) (z : Q) :
    (sectionMap v p).val.val z = p.val (actual v z) := (lifts v p).choose_spec z

theorem section_one (v : Interaction) : sectionMap v 1 = start _ := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  rw [section_val]
  exact (seed_apply z).symm

theorem section_step {a : L} (ha : Allowed v a) {f : R}
    (e : ofLabel a = ofLabel (generator v f)) (p : P) :
    sectionMap v (HalfFock.field f * p) = Weight.insert ha (sectionMap v p) := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  rw [section_val,insert_val,mult_apply,← ofLabel_eval,e,ofLabel_eval,actual_eval,section_val]
  rfl

theorem reduce_section (r : Reference v) (p : P) : reduce r (sectionMap v p) = p := by
  induction p using polys_induction with
  | constant c =>
    have k : lit c = c • (1:P) := by rw [← HalfFock.lit_mul,mul_one]
    rw [k,map_smul,section_one,map_smul,reduce_unit]
  | add p q ih ik => rw [map_add,map_add,ih,ik]
  | step f p ih =>
    rw [section_step (generator_allowed v f) rfl,reduce_high r _ rfl,ih]

#print axioms actual_eval
#print axioms lifts
#print axioms section_step
#print axioms reduce_section
end ADM.Quantum.Half
