import ClockFlow.MixExact

/-! The remaining routing condition is a finite reachability
question on Boolean tables. A class cannot cancel an entire column. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

abbrev Plot (I : Type*) := I → I → Prop
def plot (C : Kit I) (V : Local I) : Plot I := fun i j => ∃ k, link C i k ∧ V k j ≠ 0
def after (P Q : Plot I) : Plot I := fun i j => ∃ k, P i k ∧ Q k j

inductive Route (C : Kit I) : Plot I → Prop where
  | id : Route C (link C)
  | basicGate {U : Local I} : basic C U → Route C (plot C U)
  | join {P Q : Plot I} : Route C P → Route C Q → Route C (after P Q)

theorem live (h : Reversible U) (j : I) : ∃ i, U i j ≠ 0 := by
  by_contra! e
  have v := congrArg (fun M : Local I => M j j) h.1
  simp [Matrix.mul_apply,e] at v

theorem plot_id (C : Kit I) : plot C 1 = link C := by
  funext i j
  apply propext
  constructor
  · rintro ⟨_,p,t⟩
    exact p.trans (id_link t)
  exact fun p => ⟨_,p,by simp⟩

theorem plot_mul (u : Made C U) (v : Made C V) :
    plot C (U*V) = after (plot C U) (plot C V) := by
  funext i j
  apply propext
  constructor
  · rintro ⟨x,g,h⟩
    obtain ⟨k,a,b⟩ := via h
    exact ⟨k,⟨x,g,a⟩,k,.refl _,b⟩
  rintro ⟨k,⟨p,a,x⟩,l,b,y⟩
  obtain ⟨r,h⟩ := live (u.mul v).unit j
  obtain ⟨s,c,d⟩ := via h
  exact ⟨r,a.trans (u.travels (b.trans (v.travels (.refl j) y d)) x c),h⟩

theorem tables {P : Plot I} : Route C P ↔ ∃ U, WordOf C U ∧ P=plot C U := by
  constructor
  · intro r
    induction r with
    | id => exact ⟨_,.one,(plot_id _).symm⟩
    | basicGate x => exact ⟨_,.device x,rfl⟩
    | join _ _ a b =>
      obtain ⟨_,x,rfl⟩ := a
      obtain ⟨_,y,rfl⟩ := b
      exact ⟨_,x.mul y,(plot_mul x.made y.made).symm⟩
  rintro ⟨U,p,rfl⟩
  induction p with
  | one => rw [plot_id]; exact .id
  | device x => exact .basicGate x
  | mul u v a b => rw [plot_mul u.made v.made]; exact a.join b

theorem decide_support :
    Made C U ↔ Reversible U ∧ ∃ P, Route C P ∧ ∀ ⦃i j⦄, U i j ≠ 0 → P i j := by
  rw [exact_control]
  constructor
  · rintro ⟨h,V,v,a⟩
    refine ⟨h,plot C V,tables.mpr ⟨_,v,rfl⟩,?_⟩
    intro i j b
    obtain ⟨k,n⟩ := live v.made.unit j
    exact ⟨k,a b n,n⟩
  rintro ⟨h,P,q,r⟩
  obtain ⟨V,v,rfl⟩ := tables.mp q
  refine ⟨h,V,v,?_⟩
  intro i j k b n
  obtain ⟨l,t,s⟩ := r b
  exact t.trans (v.made.travels (.refl k) s n)

end ClockFlow.Mixing
