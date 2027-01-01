import ClockFlow.MixPush

/-! A combinatorial test involving only which entries are zero.
Close equality under the supports of devices and their inverses. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

inductive link (C : Kit I) : I → I → Prop where
  | refl (i : I) : link C i i
  | symm {i j : I} : link C i j → link C j i
  | trans {i j k : I} : link C i j → link C j k → link C i k
  | move {i j a b : I} {U : Local I} : basic C U → link C i j →
      U a i ≠ 0 → U b j ≠ 0 → link C a b

def travels (C : Kit I) (U V : Local I) :=
  ∀ ⦃i j a b⦄, link C i j → U a i ≠ 0 → V b j ≠ 0 → link C a b

theorem link.co (h : link C i j) : together C i j := by
  induction h with
  | refl => exact together.refl _ _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k
  | move b _ x y h => exact h.push (.device b) x y

omit [DecidableEq I] in
theorem via (h : (U*V) i j ≠ 0) : ∃ l, U i l ≠ 0 ∧ V l j ≠ 0 := by
  by_contra! b
  apply h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro l _
  by_cases k : U i l=0
  · rw [k,zero_mul]
  rw [b l k,mul_zero]

theorem travels.mul {X Y : Local I} (h : travels C U V) (k : travels C X Y) :
    travels C (U*X) (V*Y) := by
  intro i j a b z p q
  obtain ⟨_,s,t⟩ := via p
  obtain ⟨_,v,w⟩ := via q
  exact h (k z t w) s v

theorem stationary (c : ∀ ⦃i j⦄, U i j ≠ 0 → link C i j)
    (d : ∀ ⦃i j⦄, V i j ≠ 0 → link C i j) : travels C U V :=
  fun _ _ _ _ z p q => (c p).trans (z.trans (d q).symm)

theorem id_link (h : (1 : Local I) i j ≠ 0) : link C i j := by
  by_cases b : i=j
  · subst j; exact .refl _
  exact False.elim (h (one_apply_ne b))

theorem mask_link {a : I} (h : mask a z i j ≠ 0) : link C i j := by
  by_cases e : i=j
  · subst j; exact .refl _
  exact False.elim (h (by simp [mask,e]))

theorem Made.travels (h : Made C U) : Mixing.travels C U U := by
  induction h with
  | one => exact stationary (fun _ _ => id_link) (fun _ _ => id_link)
  | phase => exact stationary (fun _ _ => mask_link) (fun _ _ => mask_link)
  | device a => exact fun _ _ _ _ => link.move a
  | mul _ _ x y => exact x.mul y

theorem exact_link : link C i j ↔ together C i j := by
  refine ⟨link.co,?_⟩
  rintro ⟨v,⟨U,k,g,c⟩,a,b⟩
  exact g.travels (.refl k) (by rwa [c i]) (by rwa [c j])

end ClockFlow.Mixing
