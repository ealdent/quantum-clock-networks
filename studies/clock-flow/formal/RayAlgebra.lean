import ClockFlow.Strip

/-! Two-sided multiplicative orbits and the two algebras separated by
a successful test. For adjoint-closed bounded operators the double
centralizer is the generated von Neumann algebra. -/
noncomputable section
namespace ClockFlow.Rays
open Set
variable {A : Type*} [Monoid A] {S B M : Set A} {x y : A} {s t : ℝ}

structure Flow (A : Type*) [Monoid A] where
  act : ℝ → A ≃* A
  add : ∀ t s x, act (t+s) x = act t (act s x)
  origin : ∀ x, act 0 x = x

abbrev alg (S : Set A) := S.centralizer.centralizer

theorem lift_alg (h : S ⊆ M.centralizer) : alg S ⊆ M.centralizer := by
  have w := centralizer_subset (centralizer_subset h)
  rwa [centralizer_centralizer_centralizer] at w

theorem under (h : S ⊆ M) (m : alg M = M) : alg S ⊆ M := by
  exact (centralizer_subset (centralizer_subset h)).trans m.subset

theorem words (h : x ∈ Submonoid.closure S) : x ∈ alg S := by
  apply mem_centralizer_iff.mpr
  intro y hy
  change Commute y x
  induction h using Submonoid.closure_induction with
  | mem x hx => exact (show Commute x y from mem_centralizer_iff.mp hy x hx).symm
  | one => exact Commute.one_right _
  | mul _ _ _ _ p q => exact p.mul_right q

theorem preserve (f : A ≃* A) (g : ∀ x ∈ S, f x ∈ S) (h : x ∈ alg S) : f x ∈ alg S := by
  apply mem_centralizer_iff.mpr
  intro y hy
  have d : f.symm y ∈ S.centralizer := by
    apply mem_centralizer_iff.mpr
    intro w hw
    apply f.injective
    rw [map_mul,map_mul,f.apply_symm_apply]
    exact mem_centralizer_iff.mp hy _ (g w hw)
  have e := congrArg f (mem_centralizer_iff.mp h _ d)
  rwa [map_mul,map_mul,f.apply_symm_apply] at e

namespace Flow
variable (a : Flow A)

def rev : Flow A where
  act t := a.act (-t)
  add t s x := by rw [neg_add,a.add]
  origin x := by rw [neg_zero,a.origin]

def pos (S : Set A) := {y | ∃ x ∈ S, ∃ t : ℝ, 0 ≤ t ∧ a.act t x = y}
def all (S : Set A) := {y | ∃ x ∈ S, ∃ t : ℝ, a.act t x = y}
abbrev ray (S : Set A) := alg (a.pos S)

theorem pos_le (S : Set A) : a.pos S ⊆ a.all S := by
  rintro y ⟨x,hx,t,_,rfl⟩
  exact ⟨x,hx,t,rfl⟩

theorem included (h : a.all S ⊆ M) (m : alg M = M) : a.ray S ⊆ M :=
  under ((a.pos_le _).trans h) m

theorem positive (h : x ∈ a.pos S) (p : 0 ≤ t) : a.act t x ∈ a.pos S := by
  obtain ⟨y,k,s,q,rfl⟩ := h
  exact ⟨y,k,t+s,add_nonneg p q,a.add _ _ _⟩

theorem inward (h : x ∈ a.ray S) (p : 0 ≤ t) : a.act t x ∈ a.ray S :=
  preserve _ (fun _ hx => a.positive hx p) h

def Test (S B : Set A) := ∀ x ∈ S, ∀ y ∈ B, ∀ t : ℝ, 0 ≤ t → Commute (a.act t x) y

theorem separate (h : a.Test S B) : a.rev.ray B ⊆ (a.ray S).centralizer := by
  apply lift_alg
  unfold ray alg
  rw [centralizer_centralizer_centralizer]
  rintro _ ⟨y,hy,s,hs,rfl⟩
  apply mem_centralizer_iff.mpr
  rintro _ ⟨x,hx,t,ht,rfl⟩
  change Commute (a.act t x) (a.act (-s) y)
  apply Commute.of_map (a.act s).injective
  rw [← a.add,← a.add,add_neg_cancel,a.origin]
  exact h _ hx _ hy _ (add_nonneg hs ht)

end Flow
end ClockFlow.Rays
