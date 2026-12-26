import ClockFlow.MixReflection

/-! Taking the half gate as a physical primitive has an exact
consequence for the connected components. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {U V : Local I} {i j k : I} {n m : ℤ}

omit [DecidableEq I] [Fintype I] in
theorem joined.refl (U : Local I) (i : I) : joined U i i := ⟨0,.stay i⟩

omit [DecidableEq I] [Fintype I] in
theorem joined.symm : joined U i j → joined U j i
  | ⟨_,v⟩ => ⟨_,v.turn⟩

omit [DecidableEq I] [Fintype I] in
theorem joined.trans : joined U i j → joined U j k → joined U i k
  | ⟨_,v⟩,⟨_,w⟩ => ⟨_,v.append w⟩

omit [DecidableEq I] [Fintype I] in
theorem edge (h : U i j ≠ 0) : joined U i j := ⟨_,(Walk.go h).turn⟩

theorem monotone {C : Kit I}
    (h : ∀ ⦃i j⦄, U i j ≠ 0 → link C i j) (a : joined U i j) : link C i j := by
  obtain ⟨_,w⟩ := a
  induction w with
  | stay => exact .refl _
  | go p => exact (h p).symm
  | turn _ b => exact b.symm
  | append _ _ b d => exact b.trans d

omit [Fintype I] in
theorem half_inside (x : halfGate U i j ≠ 0) : joined U i j := by
  by_cases n : i=j
  · subst i; exact .refl _ _
  by_cases w : U i j=0
  · exact False.elim (x (by simp [halfGate,w,n]))
  exact edge w

theorem root_links (r : Reversible U) (e : Uᴴ=U) :
    link (single (halfGate_laws r e).2) i j ↔ joined U i j := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _ _
    | symm _ b => exact b.symm
    | trans _ _ b d => exact b.trans d
    | @move i j a b V d _ x y w =>
      rcases d with u|u
      · change V=halfGate U at u
        subst V
        exact (half_inside x).trans (w.trans (half_inside y).symm)
      change Vᴴ=halfGate U at u
      have p : halfGate U i a ≠ 0 := by rw [← u]; simpa using x
      have q : halfGate U j b ≠ 0 := by rw [← u]; simpa using y
      exact (half_inside p).symm.trans (w.trans (half_inside q))
  apply monotone
  intro a b x
  exact link.move (.inl rfl) (.refl b) (half_edge e x) (half_diag e b)

theorem root_full (r : Reversible U) (e : Uᴴ=U) :
    (∀ V, Reversible V → Made (single (halfGate_laws r e).2) V) ↔ connected U := by
  rw [universal]
  exact forall_congr' fun _ => forall_congr' fun _ => root_links r e

end ClockFlow.Mixing
