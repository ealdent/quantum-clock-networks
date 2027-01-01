import ClockFlow.MixSwitch

/-! The coherent switch collapses all predictable readings
in each connected component. It gives exactly full control there. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {U V : Local I} {i j k : I} {n m : ℤ}

variable {A : Local (Bool × I)} {x y : Bool × I}

theorem switch_within (r : Reversible U) (a : (switched r).allows A) (b : A x y ≠ 0) :
    joined U x.2 y.2 := by
  by_cases h : x.2=y.2
  · rw [h]; exact .refl _ _
  rcases a with e|e <;> subst A
  · by_cases q : U x.2 y.2=0
    · exact False.elim (b (by cases k : x.1 <;> simp [control,k,h,q]))
    exact edge q
  exact False.elim (b (by simp [coin,RelativeCode.there,h]))

theorem switch_basic (r : Reversible U) (a : basic (switched r) A) (b : A x y ≠ 0) :
    joined U x.2 y.2 := by
  rcases a with h|h
  · exact switch_within r h b
  exact (switch_within r h (x:=y) (y:=x) (by simpa using b)).symm

theorem lifted (r : Reversible U) (a : joined U i j) :
    link (switched r) (false,i) (false,j) := by
  obtain ⟨_,w⟩ := a
  induction w with
  | stay => exact .refl _
  | go p => exact (switch_edge r p).symm
  | turn _ b => exact b.symm
  | append _ _ b d => exact b.trans d

theorem switch_links (r : Reversible U) :
    link (switched r) x y ↔ joined U x.2 y.2 := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _ _
    | symm _ b => exact b.symm
    | trans _ _ b d => exact b.trans d
    | move u _ p q w =>
      exact (switch_basic r u p).trans (w.trans (switch_basic r u q).symm)
  intro h
  exact (coin_pair r x.1 false x.2).trans ((lifted r h).trans (coin_pair r false y.1 y.2))

theorem switch_full (r : Reversible U) :
    (∀ V, Reversible V → Made (switched r) V) ↔ connected U := by
  rw [universal]
  exact ⟨fun h i j => (switch_links r).mp (h (false,i) (false,j)),
    fun h x y => (switch_links r).mpr (h _ _)⟩

theorem switch_blur (r : Reversible U) (c : connected U) {L : Type*}
    {f : Bool × I → L} (p : predictable (switched r) f) (x y : Bool × I) :
    f x=f y := by
  obtain ⟨g,a,_⟩ := factors p
  rw [← a x,← a y,same.mpr ((switch_links r).mpr (c x.2 y.2))]

end ClockFlow.Mixing
