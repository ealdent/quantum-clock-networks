import ClockFlow.OrbitDistinct

/-! The candidate channel solving a nonzero vector prescription
is unique, or the possible answers already contain an injection of the unit interval. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}

def solutions (D : K → Operator I) (H : L → Operator I) (M N : Matrix I J ℂ) :=
  {f | ∃ U, allowed H U ∧ selectable D (channel U) ∧ U*M=N ∧ f=channel U}

omit [DecidableEq J] [Fintype J] in
theorem only_solution [Nonempty I] (t : determines (tests D H) M) (N : Matrix I J ℂ) :
    (solutions D H M N).Subsingleton := by
  rintro _ ⟨U,a,b,k,rfl⟩ _ ⟨V,u,v,l,rfl⟩
  rw [t.eq (option_iff.mp ⟨a,b⟩).2 (option_iff.mp ⟨u,v⟩).2 (k.trans l.symm)]

omit [DecidableEq J] in
theorem family [Nonempty I] (m : M≠0) (t : ¬determines (tests D H) M)
    (k : equalTests (options D H) M N) :
    ∃ F : ℝ → Operator I → Operator I,
      Set.MapsTo F (Set.Icc 0 1) (solutions D H M N) ∧ Set.InjOn F (Set.Icc 0 1) := by
  obtain ⟨U,u,a,r⟩ := (common_unitary (tests_adj D H)).mpr k
  obtain ⟨P,p⟩ := cover_exists (tests_adj D H) M
  have n : P≠1 := mt p.criterion.mpr t
  refine ⟨_,?_,different_channels m u p.1 p.2.1 p.2.2.1 n⟩
  intro x e
  have w := freedom_valid p.1 p.2.1 (arc_ok e)
  have q := (option_iff (D:=D) (H:=H) (U:=U * freedom P (arcPoint x))).mpr
    ⟨(unitary _).mul_mem u w.1,central_mul a w.2⟩
  exact ⟨_,q.1,q.2,by rw [Matrix.mul_assoc,freedom_keeps p.2.2.1,r],rfl⟩

omit [DecidableEq J] in
theorem count_test [Nonempty I] (m : M≠0) (k : equalTests (options D H) M N) :
    (solutions D H M N).Countable ↔ determines (tests D H) M := by
  refine ⟨?_,fun t => (only_solution t N).countable⟩
  intro h
  by_contra z
  obtain ⟨_,a,b⟩ := family m z k
  exact (not_le_of_gt zero_lt_one)
    (Cardinal.Real.Icc_countable_iff.mp (a.countable_of_injOn b h))

omit [DecidableEq J] in
theorem unique_test [Nonempty I] (m : M≠0) (k : equalTests (options D H) M N) :
    (solutions D H M N).Subsingleton ↔ determines (tests D H) M :=
  ⟨fun h => (count_test m k).mp h.countable,fun t => only_solution t N⟩

end ClockFlow.Conserving
