import TwoSurface

/-! # Carrying operator identities to the signed profile lines -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1050000

variable {u : Interaction} (r : Independent u) (c : ℝ)
def Image (p : Wave) (x : P) := ∃ q : Test u, q.val = p ∧ surface r c q = x

namespace Image
variable {r c} {p q : Wave} {a : L} {x y : P}

theorem mem (h : Image r c p x) : p ∈ domain (Admits u) := by
  obtain ⟨b,rfl,_⟩ := h
  exact b.property

theorem eq (h : Image r c p x) (hp : p ∈ domain (Admits u)) : surface r c ⟨p,hp⟩ = x := by
  obtain ⟨b,rfl,rfl⟩ := h
  rfl

theorem refl (r : Independent u) (c : ℝ) (p : Test u) :
    Image r c p.val (surface r c p) := ⟨p,rfl,rfl⟩

theorem zero (r : Independent u) (c : ℝ) : Image r c 0 0 := ⟨0,rfl,map_zero _⟩

theorem add (hp : Image r c p x) (hq : Image r c q y) : Image r c (p+q) (x+y) := by
  obtain ⟨b,rfl,rfl⟩ := hp
  obtain ⟨d,rfl,rfl⟩ := hq
  exact ⟨b+d,rfl,map_add _ _ _⟩

theorem sub (hp : Image r c p x) (hq : Image r c q y) : Image r c (p-q) (x-y) := by
  obtain ⟨b,rfl,rfl⟩ := hp
  obtain ⟨d,rfl,rfl⟩ := hq
  exact ⟨b-d,rfl,map_sub (surface r c) b d⟩

theorem scale (hp : Image r c p x) (b : ℂ) : Image r c (b • p) (b • x) := by
  obtain ⟨q,rfl,rfl⟩ := hp
  exact ⟨b • q,rfl,map_smul _ _ _⟩

theorem mul (hp : Image r c p x) (hq : Image r c q y) : Image r c (waveMul p q) (x*y) := by
  obtain ⟨b,rfl,rfl⟩ := hp
  obtain ⟨d,rfl,rfl⟩ := hq
  exact ⟨OrderTest.times b d,rfl,surface_mul r c b d⟩

theorem insert (ha : Image r c (atom a) x) (hp : Image r c p y) :
    Image r c (mult a p) (x*y) := by
  rw [← waveMul_atom]
  exact ha.mul hp

theorem lower (r : Independent u) (c : ℝ) (h : Low a) : Image r c (atom a) 0 := by
  have e := surface_low r c h (start _)
  rw [insert_start] at e
  exact ⟨_,rfl,e⟩

theorem geo (r : Independent u) (c : ℝ) {f : R}
    (e : ofLabel a = ofLabel (generator bare f)) :
    Image r c (atom a) (HalfFock.field f) := by
  have k := surface_geo r c (.inl (.inr ⟨f,e⟩)) e (start _)
  rw [insert_start,surface_start,mul_one] at k
  exact ⟨_,rfl,k⟩

theorem mat (r : Independent u) (c : ℝ) {f : R}
    (e : ofLabel a = ofLabel (generator u f)) :
    Image r c (atom a) ((c:ℂ) • HalfFock.field f) := by
  have k := surface_matter r c (.inr (.inr ⟨f,e⟩)) e (start _)
  rw [insert_start,surface_start,mul_one] at k
  exact ⟨_,rfl,k⟩

theorem label (r : Independent u) (c : ℝ) (ha : Admits u a) : ∃ x : P, Image r c (atom a) x := by
  rcases ha with (hl | ⟨f,e⟩) | (hl | ⟨f,e⟩)
  · exact ⟨_,lower r c hl⟩
  · exact ⟨_,geo r c e⟩
  · exact ⟨_,lower r c hl⟩
  · exact ⟨_,mat r c e⟩

#print axioms mem
#print axioms eq
#print axioms insert
#print axioms lower
#print axioms geo
#print axioms mat
#print axioms label
end Image
end ADM.Quantum.Two
