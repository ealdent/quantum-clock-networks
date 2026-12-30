import WeightDomain

/-! # All normalized complex characters respecting conjugation

The admissible real assignments classify these maps. Values on excluded
labels carry no information. No norm or continuity hypothesis is used.
-/
noncomputable section
namespace ADM.Quantum.Weight
open Wheeler HJ
open Wheeler.Poly (Uses ev)
open scoped ComplexConjugate
set_option maxHeartbeats 840000
set_option synthInstance.maxHeartbeats 200000

variable {G : L → Prop} {r t : L → ℝ}

/-- A unital multiplicative complex-linear functional preserving the
pointwise conjugation of functions. -/
structure Character (χ : ↥(domain G) →ₗ[ℂ] ℂ) : Prop where
  unit : χ ⟨seed,seed_mem G⟩ = 1
  mul : ∀ {p q : Wave} (hp : p ∈ domain G) (hq : q ∈ domain G),
    χ ⟨waveMul p q,waveMul_mem hp hq⟩ = χ ⟨p,hp⟩ * χ ⟨q,hq⟩
  conjugation : ∀ {p : Wave} (hp : p ∈ domain G),
    χ ⟨waveConj p,waveConj_mem hp⟩ = conj (χ ⟨p,hp⟩)

theorem evalAt_character (h : Consistent G r) : Character (evalAt h) where
  unit := evalAt_seed h
  mul := evalAt_mul h
  conjugation := evalAt_conj h

namespace Character
variable {χ : ↥(domain G) →ₗ[ℂ] ℂ} {a b : Poly L}

private def realLift (ha : Uses G a) : domain G :=
  ⟨Domain.wave region.calculus.value a (.lit 0),wave_mem ha trivial⟩

private theorem realLift_apply (ha : Uses G a) (z : Q) :
    (realLift ha).val.val z = (ev (region.calculus.value z) a : ℂ) := by
  simp [realLift,Domain.wave,Domain.amp]

private theorem same {p q : domain G} (he : ∀ z, p.val.val z = q.val.val z) : p = q :=
  Subtype.ext (Subtype.ext (funext he))

private theorem real_eval (h : Character χ)
    (hr : ∀ a (ha : G a), χ ⟨atom a,atom_mem ha⟩ = (r a : ℂ)) (ha : Uses G a) :
    χ (realLift ha) = (ev r a : ℂ) := by
  induction a with
  | lit c =>
    have e : realLift ha = (c:ℂ) • (⟨seed,seed_mem G⟩ : domain G) := by
      refine same fun z => ?_
      rw [realLift_apply]
      change ((c:ℝ):ℂ) = (c:ℂ) * seed.val z
      rw [seed_apply,mul_one]
    rw [e,map_smul,h.unit,smul_eq_mul,mul_one,Poly.ev_lit]
  | atom a => exact hr a ha
  | add a b ia ib =>
    have e : realLift ha = realLift ha.1 + realLift ha.2 := by
      refine same fun z => ?_
      change (realLift ha).val.val z =
        (realLift ha.1).val.val z + (realLift ha.2).val.val z
      rw [realLift_apply,realLift_apply,realLift_apply,Poly.ev_add,Complex.ofReal_add]
    rw [e,map_add,ia ha.1,ib ha.2,Poly.ev_add,Complex.ofReal_add]
  | mul a b ia ib =>
    let p := realLift ha.1
    let q := realLift ha.2
    have e : realLift ha = (⟨waveMul p.val q.val,waveMul_mem p.property q.property⟩ : domain G) := by
      refine same fun z => ?_
      change (realLift ha).val.val z =
        (realLift ha.1).val.val z * (realLift ha.2).val.val z
      rw [realLift_apply,realLift_apply,realLift_apply,Poly.ev_mul,Complex.ofReal_mul]
    rw [e,h.mul p.property q.property,Poly.ev_mul,Complex.ofReal_mul]
    exact congrArg₂ (· * ·) (ia ha.1) (ib ha.2)

theorem of_atoms (h : Character χ)
    (hr : ∀ a (ha : G a), χ ⟨atom a,atom_mem ha⟩ = (r a : ℂ)) :
    ∃ e : Consistent G r, χ = evalAt e := by
  have e : Consistent G r := by
    intro a b ha hb he
    have eq : realLift ha = realLift hb := by
      refine same fun z => ?_
      rw [realLift_apply,realLift_apply,he z]
    apply Complex.ofReal_injective
    rw [← h.real_eval hr ha,← h.real_eval hr hb,eq]
  refine ⟨e,LinearMap.ext fun p => ?_⟩
  obtain ⟨a,b,ha,hb,hp⟩ := p.property
  have eq : p = realLift ha + Complex.I • realLift hb := by
    refine same fun z => ?_
    change p.val.val z = (realLift ha).val.val z + Complex.I * (realLift hb).val.val z
    rw [hp,realLift_apply,realLift_apply]
    rfl
  rw [evalAt_apply e p ha hb hp,eq,map_add,map_smul,h.real_eval hr ha,h.real_eval hr hb,
    smul_eq_mul]

theorem classify (h : Character χ) : ∃ r : L → ℝ, ∃ e : Consistent G r, χ = evalAt e := by
  classical
  refine ⟨fun a => if ha : G a then (χ ⟨atom a,atom_mem ha⟩).re else 0,h.of_atoms ?_⟩
  intro a ha
  rw [dif_pos ha]
  have e : waveConj (atom a) = atom a := by
    apply Subtype.ext
    funext z
    rw [waveConj_apply,atom_apply,Complex.conj_ofReal]
  apply Eq.symm
  apply Complex.conj_eq_iff_re.mp
  rw [← h.conjugation (atom_mem ha)]
  exact congrArg χ (Subtype.ext e)

end Character

theorem character_iff (χ : ↥(domain G) →ₗ[ℂ] ℂ) :
    Character χ ↔ ∃ r : L → ℝ, ∃ e : Consistent G r, χ = evalAt e := by
  refine ⟨Character.classify,?_⟩
  rintro ⟨r,e,rfl⟩
  exact evalAt_character e

theorem evalAt_eq_iff (h : Consistent G r) (k : Consistent G t) :
    evalAt h = evalAt k ↔ ∀ a, G a → r a = t a := by
  constructor
  · intro e a ha
    apply Complex.ofReal_injective
    rw [← evalAt_atom h ha,e,evalAt_atom k ha]
  · intro e
    obtain ⟨_,eq⟩ := (evalAt_character h).of_atoms (r := t)
      (fun a ha => by rw [evalAt_atom h ha,e a ha])
    exact eq

#print axioms evalAt_character
#print axioms Character.of_atoms
#print axioms Character.classify
#print axioms character_iff
#print axioms evalAt_eq_iff
end ADM.Quantum.Weight
