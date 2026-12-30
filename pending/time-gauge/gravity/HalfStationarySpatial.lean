import HalfStationaryNormal
import HalfDualSymmetry

/-! # The remaining spatial action is half-density transport of the clock -/
noncomputable section
namespace ADM.Quantum.Stationary
open TorusSpace Wheeler HJ Weight
open Half (generator Low)
open HalfFock (P)
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1190000

/-- A check of the spatial action on labels suffices on any such algebra. -/
theorem lift_transport {G : L → Prop} (F : domain G →ₗ[ℂ] P) (X : Vec R)
    (unit : F (start _) = 1)
    (mul : ∀ p q, F (OrderTest.times p q) = F p * F q)
    (label : ∀ {a : L} (ha : G a), ∃ q : domain G, q.val = D X (atom a) ∧
      F q = HalfFock.D X (F (Weight.insert ha (start _)))) (p : domain G) :
    ∃ v : domain G, v.val = D X p.val ∧ F v = HalfFock.D X (F p) := by
  have step {a : L} (ha : G a) (q : domain G) :
      F (Weight.insert ha q) = F (Weight.insert ha (start _)) * F q := by
    rw [← mul]
    apply congrArg F
    apply Subtype.ext
    rw [insert_val,insert_start]
    exact (waveMul_atom a q.val).symm
  refine Weight.induction (fun p => ∃ v : domain G,
    v.val = D X p.val ∧ F v = HalfFock.D X (F p)) ?_ ?_ ?_ ?_ p
  · refine ⟨0,(D_seed X).symm,?_⟩
    rw [map_zero,unit,HalfFock.D_one]
  · rintro p q ⟨v,hv,ev⟩ ⟨w,hw,ew⟩
    exact ⟨v+w,by rw [Submodule.coe_add,hv,hw,Submodule.coe_add,map_add],
      by rw [map_add,ev,ew,map_add,map_add]⟩
  · rintro c p ⟨v,hv,ev⟩
    exact ⟨c • v,by rw [Submodule.coe_smul_of_tower,hv,Submodule.coe_smul_of_tower,map_smul],
      by rw [map_smul,ev,map_smul,map_smul]⟩
  · rintro a ha p ⟨v,hv,ev⟩
    obtain ⟨w,hw,ew⟩ := label ha
    refine ⟨OrderTest.times w p + Weight.insert ha v,?_,?_⟩
    · rw [Submodule.coe_add,insert_val,insert_val,Half.shift_step,← hv,← hw]
      rfl
    rw [map_add,mul,step ha v,step ha p,ew,ev,HalfFock.D_mul]

variable (u : Interaction) (r : Critical u) (X : Vec R)

theorem shift_label {a : L} (ha : Admits u a) :
    ∃ q : Test u, q.val = D X (atom a) ∧
      surface u r q = HalfFock.D X (surface u r (Weight.insert ha (start _))) := by
  have hl (h : Low a) : ∃ q : Test u, q.val = D X (atom a) ∧
      surface u r q = HalfFock.D X (surface u r (Weight.insert (low u h) (start _))) := by
    refine ⟨(-Complex.I) • Weight.insert (low u (Half.low_tangent X h)) (start _),?_,?_⟩
    · rw [Submodule.coe_smul_of_tower,insert_start,D_atom]
    rw [map_smul,surface_low u r (Half.low_tangent X h),surface_low u r h,smul_zero,map_zero]
  rcases ha with (h | ⟨f,e⟩) | (h | ⟨f,e⟩)
  · exact hl h
  · refine ⟨Complex.I • Weight.insert (clock u (HalfFock.transport X f)) (start _),?_,?_⟩
    · rw [Submodule.coe_smul_of_tower,insert_start,Two.same_atom e,Two.generator_shift]
    rw [map_smul,surface_clock u r (clock u _) rfl,surface_clock u r _ e,
      surface_start,mul_one,mul_one,HalfFock.D_field]
  · exact hl h
  · refine ⟨Complex.I • Weight.insert (energy u (HalfFock.transport X f)) (start _),?_,?_⟩
    · rw [Submodule.coe_smul_of_tower,insert_start,Two.same_atom e,Two.generator_shift]
    rw [map_smul,surface_energy u r (energy u _) rfl,surface_energy u r _ e,
      smul_zero,map_zero]

theorem spatial_lift (p : Test u) : ∃ v : Test u, v.val = D X p.val ∧
    surface u r v = HalfFock.D X (surface u r p) :=
  lift_transport (surface u r) X (surface_start u r) (surface_mul u r) (shift_label u r X) p

include r in
theorem spatial_mem (p : Wave) (hp : p ∈ domain (Admits u)) :
    D X p ∈ domain (Admits u) := by
  obtain ⟨q,e,_⟩ := spatial_lift u r X ⟨p,hp⟩
  exact e ▸ q.property

def spatialOp (X : Vec R) : Module.End ℂ (Test u) :=
  (D X).restrict (p := domain (Admits u)) (spatial_mem u r X)

theorem spatial_at (p : Test u) :
    surface u r (spatialOp u r X p) = HalfFock.D X (surface u r p) := by
  obtain ⟨q,e,h⟩ := spatial_lift u r X p
  rw [show spatialOp u r X p = q from Subtype.ext e.symm]
  exact h

private theorem movable {a : L} {v : Interaction} (h : ∀ f, Admits u (generator v f))
    {N : R} (e : ofLabel a = ofLabel (generator v N)) :
    ∃ b, Half.Dual.Movable (Admits u) b ∧ atom a = atom b := by
  refine ⟨generator v N,?_,Two.same_atom e⟩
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
    · exact movable u (clock u) e
    · exact rep hl
    · exact movable u (energy u) e
  · intro a p hp
    exact (domain _).smul_mem _ (spatial_mem u r (Algebraic.axisX a) p hp)

theorem spatial_null {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : Test u →ₗ[ℂ] E)
    (hd : ∀ X p q, ⟪J (spatialOp u r X p),J q⟫_ℂ = ⟪J p,J (spatialOp u r X q)⟫_ℂ) :
    Drops J := by
  intro a ha p
  apply (stable u r).null J _ ha p
  intro f x y
  have e (q : Test u) :
      (stable u r).axis f q = Complex.I • spatialOp u r (Algebraic.axisX f) q := rfl
  rw [e,e,map_smul,map_smul,inner_smul_left,inner_smul_right,Complex.conj_I,hd,neg_mul,
    neg_add_cancel]

#print axioms lift_transport
#print axioms spatial_at
#print axioms stable
#print axioms spatial_null
end ADM.Quantum.Stationary
