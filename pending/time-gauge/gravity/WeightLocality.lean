import WeightInsertion

/-! # A local differential identity survives composition in one slot

The derivative of an identity of the form Σ fᵢ daᵢ = 0 has two parts.
Differentiating the fᵢ gives finite rank. Differentiating the daᵢ gives
a local operator. Consequently both parts vanish separately. -/
noncomputable section
namespace Wheeler.Calculus.Insertion
open Poly
set_option maxHeartbeats 980000
variable {Q L V P : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
  {C : Calculus Q L V P} {u : L → L} {F : Poly L}

def Relation (C : Calculus Q L V P) (u : L → L) (F : Poly L) : Prop :=
  ∀ q, mom C q u F = 0

theorem base (h : ∀ q, C.val q F = 0) : Relation C id F := by
  intro q
  rw [mom_id]
  exact C.grad_eq (G := .lit 0) h q

theorem Relation.derivative (h : Relation C u F) (q : Q) (v w : V) :
    C.pair (contact C q u F v) w +
    C.pair (mom C q u (freeze (C.dirAt q v) F)) w = 0 := by
  have p := (Path.const F).freeze_at (x := fun t => C.dirAt (C.vary q v t) w ∘ u)
    (dx := C.hessAt q v w ∘ u) (fun a => C.dmom q v (u a) w)
  have g := p.deriv (x := fun t => C.value (C.vary q v t))
    (dx := C.dirAt q v) (C.dval q v)
  have e (y : Q) : ev (C.value y) (freeze (C.dirAt y w ∘ u) F) = 0 := by
    rw [← val,value_mom,h y,map_zero,LinearMap.zero_apply]
  simp only [C.start,ev_add,freeze_lit,ev_lit,add_zero,e] at g
  have b := g.unique (hasDerivAt_const (0:ℝ) (0:ℝ))
  rw [freeze_comm (C.value q) (C.dirAt q v) _ F] at b
  rw [← value_contact,← value_mom]
  exact b

theorem Relation.no_contact (h : Relation C u F) (D : C.Locality) (q : Q) :
    contact C q u F = 0 := by
  apply Contact.vanish D.nodiscrete (local_contact C q u F D)
  letI := finite_span C q u F
  apply Submodule.finiteDimensional_of_le (S₂ := span C q u F)
  rintro _ ⟨v,rfl⟩
  have e : contact C q u F v = -mom C q u (freeze (C.dirAt q v) F) := by
    apply C.separate
    intro w
    rw [map_neg,LinearMap.neg_apply]
    exact eq_neg_of_add_eq_zero_left (h.derivative q v w)
  rw [e]
  exact Submodule.neg_mem _ (span_freeze C q u F _ (mem_span C q u _))

theorem within (C : Calculus Q L V P) (s : C.Shift) (u : L → L)
    (q : Q) (v : V) (p : Poly L) :
    C.pair (mom C q (s.S ∘ u) p) v =
    C.pair (contact C q u p v) (s.X q) + C.pair (mom C q u p) (s.dX q v) := by
  unfold mom contact
  induction p with
  | lit => simp [push]
  | atom a => exact s.diff q v (u a)
  | add _ _ hf hg | mul _ _ hf hg =>
    simp only [push,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hf,hg]
    ring

theorem Relation.compose (h : Relation C u F) (D : C.Locality) (s : C.Shift) :
    Relation C (s.S ∘ u) F := by
  intro q
  apply C.separates
  intro v
  rw [within,h.no_contact D,h q,LinearMap.zero_apply,map_zero,LinearMap.zero_apply,
    LinearMap.zero_apply,add_zero]

theorem Relation.evaluate (h : Relation C u F) (s : C.Shift) (q : Q) :
    C.val q (freeze (C.value q ∘ s.S ∘ u) F) = 0 := by
  have e : C.value q ∘ s.S ∘ u = C.dirAt q (s.X q) ∘ u :=
    funext (fun a => s.value q (u a))
  rw [e,value_mom,h q,map_zero,LinearMap.zero_apply]

#print axioms base
#print axioms Relation.derivative
#print axioms Relation.no_contact
#print axioms within
#print axioms Relation.compose
#print axioms Relation.evaluate
end Wheeler.Calculus.Insertion
