import HalfQuotient

/-! # Transporting actions to the half-density quotient -/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ Weight
open HalfFock (P)
set_option synthInstance.maxHeartbeats 235000
set_option maxHeartbeats 1050000

variable {v : Interaction} (r : Reference v)

def Relates (p : Wave) (x : P) :=
  ∃ hp : p ∈ domain (Allowed v), reduce r ⟨p,hp⟩ = x

def Descends (T : Module.End ℂ Wave) (U : Module.End ℂ P) :=
  ∀ p : Space v, Relates r (T p.val) (U (reduce r p))

namespace Relates
variable {r} {p q : Wave} {x y : P}

theorem mem (hp : Relates r p x) : p ∈ domain (Allowed v) := hp.choose

theorem eq (hp : Relates r p x) (h : p ∈ domain (Allowed v)) :
    reduce r ⟨p,h⟩ = x := hp.choose_spec

theorem refl (r : Reference v) (p : Space v) : Relates r p.val (reduce r p) :=
  ⟨p.property,rfl⟩

theorem zero (r : Reference v) : Relates r 0 0 :=
  ⟨(domain (Allowed v)).zero_mem,map_zero (reduce r)⟩

theorem unit (r : Reference v) : Relates r seed 1 :=
  ⟨seed_mem _,reduce_unit r⟩

theorem add (hp : Relates r p x) (hq : Relates r q y) : Relates r (p+q) (x+y) := by
  refine ⟨(domain (Allowed v)).add_mem hp.mem hq.mem,?_⟩
  exact (map_add (reduce r) ⟨p,hp.mem⟩ ⟨q,hq.mem⟩).trans (congrArg₂ (·+·) hp.choose_spec hq.choose_spec)

theorem sub (hp : Relates r p x) (hq : Relates r q y) : Relates r (p-q) (x-y) := by
  refine ⟨(domain (Allowed v)).sub_mem hp.mem hq.mem,?_⟩
  exact (map_sub (reduce r) ⟨p,hp.mem⟩ ⟨q,hq.mem⟩).trans (congrArg₂ (·-·) hp.choose_spec hq.choose_spec)

theorem scale (hp : Relates r p x) (c : ℂ) : Relates r (c • p) (c • x) := by
  refine ⟨(domain (Allowed v)).smul_mem c hp.mem,?_⟩
  exact (map_smul (reduce r) c ⟨p,hp.mem⟩).trans (congrArg (c • ·) hp.choose_spec)

theorem mul (hp : Relates r p x) (hq : Relates r q y) : Relates r (waveMul p q) (x*y) :=
  ⟨waveMul_mem hp.mem hq.mem,(reduce_mul r ⟨p,hp.mem⟩ ⟨q,hq.mem⟩).trans
    (congrArg₂ (·*·) hp.choose_spec hq.choose_spec)⟩

theorem low (r : Reference v) {a : L} (h : Low a) : Relates r (atom a) 0 := by
  have e := reduce_low r h (start _)
  rw [insert_start] at e
  exact ⟨atom_mem (Or.inl h),e⟩

theorem high (r : Reference v) {a : L} {f : R}
    (e : ofLabel a = ofLabel (generator v f)) : Relates r (atom a) (HalfFock.field f) := by
  have h := reduce_high r (Or.inr ⟨f,e⟩) e (start _)
  rw [insert_start,reduce_unit,mul_one] at h
  exact ⟨atom_mem (Or.inr ⟨f,e⟩),h⟩

theorem label (r : Reference v) {a : L} (ha : Allowed v a) :
    ∃ x : P, Relates r (atom a) x := ⟨_,refl r ⟨atom a,atom_mem ha⟩⟩

theorem insert {a : L} (ha : Relates r (atom a) x) (hp : Relates r p y) :
    Relates r (mult a p) (x * y) := by
  rw [← waveMul_atom]
  exact ha.mul hp

theorem apply {T : Module.End ℂ Wave} {U : Module.End ℂ P}
    (hp : Relates r p x) (f : Descends r T U) : Relates r (T p) (U x) := by
  obtain ⟨h,rfl⟩ := hp
  exact f ⟨p,h⟩

end Relates

namespace Descends
variable {r} {A B : Module.End ℂ Wave} {S T : Module.End ℂ P}
theorem closed (h : Descends r A S) (p : Wave) (hp : p ∈ domain (Allowed v)) :
    A p ∈ domain (Allowed v) := (h ⟨p,hp⟩).mem

theorem comp (h : Descends r A S) (k : Descends r B T) :
    Descends r (A*B) (S*T) := fun p => (k p).apply h

theorem sub (h : Descends r A S) (k : Descends r B T) :
    Descends r (A-B) (S-T) := fun p => (h p).sub (k p)

theorem scale (h : Descends r A S) (c : ℂ) :
    Descends r (c • A) (c • S) := fun p => (h p).scale c

end Descends

#print axioms Relates.mul
#print axioms Relates.low
#print axioms Relates.high
#print axioms Relates.insert
#print axioms Relates.apply
#print axioms Descends.closed
#print axioms Descends.comp
end ADM.Quantum.Half
