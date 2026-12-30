import TwoTransport
import HalfDualSymmetry

/-! # Spatial transport and stability of the enlarged ADM domain -/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1190000

variable {u : Interaction} (r : Independent u) (c : ℝ) (X : Vec R)

theorem spatial_image (p : Test u) :
    Image r c (D X p.val) (HalfFock.D X (surface r c p)) := by
  refine Weight.induction (fun q => Image r c (D X q.val) (HalfFock.D X (surface r c q)))
    ?_ ?_ ?_ ?_ p
  · change Image r c (D X seed) (HalfFock.D X (surface r c (start _)))
    rw [D_seed,surface_start,HalfFock.D_one]
    exact Image.zero r c
  · intro p q h k
    rw [Submodule.coe_add,map_add,map_add,map_add]
    exact h.add k
  · intro d p h
    rw [Submodule.coe_smul_of_tower,map_smul,map_smul,map_smul]
    exact h.scale d
  · intro a ha x h
    obtain ⟨y,hy,hd⟩ := shift_label r c X ha
    have e : surface r c (Weight.insert ha x) = y * surface r c x :=
      (hy.insert (Image.refl r c x)).eq (Weight.insert ha x).property
    rw [insert_val,Half.shift_step,e,HalfFock.D_mul]
    exact (hd.mul (Image.refl r c x)).add (hy.insert h)

include r in
theorem spatial_mem (p : Wave) (hp : p ∈ domain (Admits u)) :
    D X p ∈ domain (Admits u) := (spatial_image r 0 X ⟨p,hp⟩).mem

def spatialOp (X : Vec R) : Module.End ℂ (Test u) :=
  (D X).restrict (p := domain (Admits u)) (spatial_mem r X)

theorem spatial_at (p : Test u) :
    surface r c (spatialOp r X p) = HalfFock.D X (surface r c p) :=
  (spatial_image r c X p).eq _

private theorem movable {a : L} {v : Interaction} (h : ∀ f, Admits u (generator v f))
    {N : R} (e : ofLabel a = ofLabel (generator v N)) :
    ∃ b, Half.Dual.Movable (Admits u) b ∧ atom a = atom b := by
  refine ⟨generator v N,?_,same_atom e⟩
  intro x
  have he : Half.Dual.smear x (generator v N) = generator v (x*N) := by
    simp only [Half.Dual.smear,generator,smearedHalf,map_mul,mul_assoc]
  rw [he]
  exact atom_mem (h _)

include r in
theorem stable : Half.Dual.Stable (Admits u) := by
  refine ⟨fun h => low _ h,?_,?_⟩
  · intro a h
    have rep (hl : Low a) : ∃ b, Half.Dual.Movable (Admits u) b ∧ atom a = atom b := by
      obtain ⟨b,d,e,l,r⟩ := hl.pure
      exact ⟨b,Half.Dual.Negative.movable ⟨d,e,l⟩ (fun k => low _ k),r⟩
    rcases h with (hl | ⟨f,e⟩) | (hl | ⟨f,e⟩)
    · exact rep hl
    · exact movable (geometry u) e
    · exact rep hl
    · exact movable (matter u) e
  · intro a p hp
    exact (domain _).smul_mem _ (spatial_mem r (Algebraic.axisX a) p hp)

theorem spatial_null {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : Test u →ₗ[ℂ] E)
    (hd : ∀ X p q, ⟪J (spatialOp r X p),J q⟫_ℂ = ⟪J p,J (spatialOp r X q)⟫_ℂ)
    {a : L} (ha : Low a) (p : Test u) :
    J (Weight.insert (low u ha) p) = 0 := by
  apply (stable r).null J _ ha p
  intro f x y
  have e (q : Test u) :
      (stable r).axis f q = Complex.I • spatialOp r (Algebraic.axisX f) q := rfl
  rw [e,e,map_smul,map_smul,inner_smul_left,inner_smul_right,Complex.conj_I,hd,neg_mul,
    neg_add_cancel]

#print axioms spatial_image
#print axioms spatial_at
#print axioms stable
#print axioms spatial_null
end ADM.Quantum.Two
