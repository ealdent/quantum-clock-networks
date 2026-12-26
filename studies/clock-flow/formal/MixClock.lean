import ClockFlow.MixTable

/-! A reading is predictable if each device takes all input
labels with that reading to one output reading. Recover the finest one. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

def blocks (C : Kit I) : Setoid I where
  r := link C
  iseqv := ⟨link.refl,link.symm,link.trans⟩

abbrev Reading (C : Kit I) := Quotient (blocks C)

def label (C : Kit I) (i : I) : Reading C := Quotient.mk _ i

theorem same : label C i = label C j ↔ link C i j :=
  ⟨Quotient.exact,fun h => Quotient.sound (s:=blocks C) h⟩

theorem every (C : Kit I) : Function.Surjective (label C) := Quotient.mk_surjective

def choice (h : Made C U) (i : I) := Classical.choose (live h.unit i)

theorem hits (h : Made C U) (i : I) : U (choice h i) i ≠ 0 :=
  Classical.choose_spec (live h.unit i)

def motion (h : Made C U) : Reading C → Reading C :=
  Quotient.map (choice h) (fun i j e => h.travels e (hits h i) (hits h j))

theorem predict (h : Made C U) (p : U i j ≠ 0) :
    motion h (label C j) = label C i :=
  same.mpr (h.travels (.refl j) (hits h j) p)

theorem backward (h : Made C U) (p : U i j ≠ 0) :
    motion h.adj (label C i) = label C j :=
  predict h.adj (by simpa using p)

def permute (h : Made C U) : Reading C ≃ Reading C where
  toFun := motion h
  invFun := motion h.adj
  left_inv := by
    intro x
    obtain ⟨i,rfl⟩ := every C x
    obtain ⟨j,n⟩ := live h.unit i
    rw [predict h n,backward h n]
  right_inv := by
    intro x
    obtain ⟨i,rfl⟩ := every C x
    obtain ⟨j,n⟩ := live h.adj.unit i
    have a : U i j≠0 := by simpa using n
    rw [backward h a,predict h a]

variable {L : Type*}

def predictable (C : Kit I) (f : I → L) :=
  ∀ U, basic C U → ∃ g : L → L, ∀ ⦃i j⦄, U i j ≠ 0 → g (f j) = f i

theorem canonical (C : Kit I) : predictable C (label C) :=
  fun _ h => ⟨permute (.device h),fun _ _ => predict (.device h)⟩

theorem factors {f : I → L} (h : predictable C f) :
    ∃! g : Reading C → L, ∀ i, g (label C i) = f i := by
  have w (i j : I) (a : link C i j) : f i=f j := by
    induction a with
    | refl => rfl
    | symm _ b => exact b.symm
    | trans _ _ b c => exact b.trans c
    | move u _ x y b =>
      obtain ⟨_,p⟩ := h _ u
      rw [← p x,← p y,b]
  refine ⟨Quotient.lift f w,fun _ => rfl,?_⟩
  intro g k
  funext x
  obtain ⟨i,rfl⟩ := every C x
  exact k i

end ClockFlow.Mixing
