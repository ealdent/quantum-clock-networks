import ClockFlow.BasisProbability
import ClockFlow.SectorUnitary

/-! A single permutation moves every mobile label. Improve a
permutation fixing a mobile label by one transposition. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {x : I → ℂ} {i j : I} {e : L → I → ℂ}

open Finset

omit [Fintype I] [DecidableEq I] in
theorem permitted.trans {k : I} (a : permitted D e i j) (b : permitted D e j k) :
    permitted D e i k :=
  ⟨a.1.trans b.1,fun _ => (a.2 _).trans (b.2 _)⟩

def mobile (D : K → Operator I) (e : L → I → ℂ) (i : I) :=
  ∃ j, i≠j ∧ permitted D e i j

def moved (f : Equiv.Perm I) := univ.filter fun i => f i≠i

theorem derange (D : K → Operator I) (e : L → I → ℂ) :
    ∃ f : Equiv.Perm I, (∀ i, permitted D e i (f i)) ∧ ∀ i, mobile D e i → f i≠i := by
  classical
  let S := univ.filter fun f : Equiv.Perm I => ∀ i, permitted D e i (f i)
  have n : S.Nonempty := ⟨1,mem_filter.mpr ⟨mem_univ _,fun i => .refl _ _ _⟩⟩
  obtain ⟨f,u,a⟩ := S.exists_max_image (fun f => (moved f).card) n
  have h : ∀ i, permitted D e i (f i) := (mem_filter.mp u).2
  refine ⟨f,h,?_⟩
  rintro i ⟨j,n,w⟩ t
  let g := (Equiv.swap i j).trans f
  have b : g i≠i := by
    have m := f.injective.ne n.symm
    rw [t] at m
    simpa [g] using m
  have c : g j=i := by simp [g,t]
  have k (l) (p : l≠i) (q : l≠j) : g l=f l :=
    congrArg f (Equiv.swap_apply_of_ne_of_ne p q)
  have m : g ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun l => ?_⟩
    by_cases p : l=i
    · subst l; simpa [g] using w.trans (h j)
    by_cases q : l=j
    · subst l; rw [c]; exact w.symm
    rw [k l p q]; exact h l
  apply (a g m).not_gt
  apply card_lt_card
  constructor
  · intro l v
    obtain ⟨_,p⟩ := mem_filter.mp v
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases r : l=i
    · subst l; exact b
    by_cases s : l=j
    · subst l; rw [c]; exact n
    rw [k l r s]; exact p
  exact fun r => (mem_filter.mp (r (mem_filter.mpr ⟨mem_univ i,b⟩))).2 t

theorem perm_device [Nonempty I] (d : distinguishes D) {f : Equiv.Perm I}
    (h : ∀ i, permitted D e i (f i)) :
    allowed (charges e) (Cells.perm f) ∧ selectable D (channel (Cells.perm f)) := by
  refine option_iff.mpr ⟨unitary.mem_iff.mpr (Cells.perm_unitary _),(graph_test d).mpr ?_⟩
  intro a b p
  have w : f b=a := by by_contra n; simp [Cells.perm,n] at p
  rw [← w]
  exact (h _).symm

end ClockFlow.Conserving
