import HalfInterpolate
import HalfFockBase

/-! # Exact quotient onto all half-density cylindrical polynomials -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
open HalfFock
set_option synthInstance.maxHeartbeats 225000
set_option maxHeartbeats 1100000

variable {v : Interaction} (r : Reference v) {a : L}

def values (p : Space v) : R → ℂ := fun h => evalAt (coordinate_ok r h) p

theorem values_unit : values r (start (Allowed v)) = 1 :=
  funext fun h => evalAt_seed (coordinate_ok r h)

theorem values_sum (p q : Space v) : values r (p+q) = values r p + values r q :=
  funext fun _ => map_add _ _ _

theorem values_scale (c : ℂ) (p : Space v) : values r (c • p) = c • values r p :=
  funext fun _ => map_smul _ _ _

theorem values_low (hl : Low a) (p : Space v) :
    values r (Weight.insert (Or.inl hl : Allowed v a) p) = 0 := by
  funext h
  rw [values,eval_insert,coordinate_low _ _ hl,Complex.ofReal_zero,zero_mul]
  rfl

theorem values_high (ha : Allowed v a) {f : R}
    (e : ofLabel a = ofLabel (generator v f)) (p : Space v) :
    values r (Weight.insert ha p) = B f * values r p := by
  funext h
  rw [values,eval_insert,coordinate_image _ _ e]
  rfl

theorem values_mem (p : Space v) : values r p ∈ polys := by
  refine Weight.induction (fun q => values r q ∈ polys) ?_ ?_ ?_ ?_ p
  · dsimp only
    rw [values_unit]
    exact polys.one_mem
  · intro a b ha hb
    rw [values_sum]
    exact polys.add_mem ha hb
  · intro c a ha
    rw [values_scale]
    exact polys.smul_mem ha c
  · intro b hb q hq
    rcases hb with hl | ⟨f,e⟩
    · rw [values_low r hl]
      exact polys.zero_mem
    · rw [values_high r _ e]
      exact polys.mul_mem (B_mem f) hq

def reduce : Space v →ₗ[ℂ] P where
  toFun p := ⟨values r p,values_mem r p⟩
  map_add' a b := Subtype.ext (values_sum r a b)
  map_smul' c a := Subtype.ext (values_scale r c a)

theorem reduce_val (p : Space v) (h : R) :
    (reduce r p).val h = evalAt (coordinate_ok r h) p := rfl

theorem reduce_unit : reduce r (start (Allowed v)) = 1 := Subtype.ext (values_unit r)

theorem reduce_low (hl : Low a) (p : Space v) :
    reduce r (Weight.insert (Or.inl hl : Allowed v a) p) = 0 := Subtype.ext (values_low r hl p)

theorem reduce_high (ha : Allowed v a) {f : R}
    (e : ofLabel a = ofLabel (generator v f)) (p : Space v) :
    reduce r (Weight.insert ha p) = HalfFock.field f * reduce r p :=
  Subtype.ext (values_high r ha e p)

theorem reduce_onto : Function.Surjective (reduce r) := by
  intro p
  induction p using polys_induction with
  | constant z =>
    refine ⟨z • start _,?_⟩
    rw [map_smul,reduce_unit,← lit_mul,mul_one]
  | add p q ih ik =>
    obtain ⟨x,rfl⟩ := ih
    obtain ⟨y,rfl⟩ := ik
    exact ⟨x+y,map_add _ _ _⟩
  | step f p ih =>
    obtain ⟨x,rfl⟩ := ih
    exact ⟨_,reduce_high r (generator_allowed v f) rfl x⟩

theorem reduce_mul (p q : Space v) :
    reduce r ⟨waveMul p.val q.val,waveMul_mem p.property q.property⟩ =
      reduce r p * reduce r q := by
  apply HalfFock.ext
  intro h
  exact evalAt_mul (coordinate_ok r h) p.property q.property

theorem reduce_conj (p : Space v) :
    reduce r ⟨waveConj p.val,waveConj_mem p.property⟩ = adj (reduce r p) := by
  apply HalfFock.ext
  intro h
  exact evalAt_conj (coordinate_ok r h) p.property

#print axioms values_mem
#print axioms reduce_unit
#print axioms reduce_low
#print axioms reduce_high
#print axioms reduce_onto
#print axioms reduce_mul
#print axioms reduce_conj
end ADM.Quantum.Half
