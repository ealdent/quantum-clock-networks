import ModularTime.Crossings
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Compare two clocks without time labels, a nonrecurrence assumption,
or a continuous matching of their readings. Inclusion of one whole orbit
suffices. There is no dimension or compactness condition here. -/
namespace ModularTime.Time
open Set Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℝ → E} {u v : E} {a b x y : ℝ}

variable {A B : E → E}

def agrees (f : ℝ → E) (A B : E → E) (c : ℝ) :=
  {t | A (f t) = c • B (f t)}

theorem few (p : Run f A a) (q : Run g B b) :
    ({t | f t ∈ range g} \ (agrees f A B (a/b) ∪ agrees f A B (-(a/b)))).Countable := by
  apply ((crossings p q).image Prod.fst).mono
  rintro t ⟨⟨s,eq⟩,h⟩
  refine ⟨(t,s),⟨eq.symm,?_,?_⟩,rfl⟩
  · intro e
    change A (f t) = (a/b) • B (g s) at e
    rw [eq] at e
    exact h (Or.inl e)
  intro e
  change A (f t) = (-(a/b)) • B (g s) at e
  rw [eq] at e
  exact h (Or.inr e)

theorem motion (p : Run f A a) (q : Run g B b)
    (ca : Continuous A) (cb : Continuous B) (share : range f ⊆ range g) :
    ∃ c, (c = a/b ∨ c = -(a/b)) ∧ ∀ t, A (f t) = c • B (f t) := by
  let S := agrees f A B (a/b)
  let T := agrees f A B (-(a/b))
  have closed (c : ℝ) : IsClosed (agrees f A B c) := by
    have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (p.moves t).continuousAt
    exact isClosed_eq (ca.comp cf) (continuous_const.smul (cb.comp cf))
  have cover : univ ⊆ S ∪ T := by
    have d := (few p q).dense_compl ℝ
    have v : Dense (S ∪ T) := d.mono (by
      intro x hx
      by_contra bad
      exact hx ⟨share (mem_range_self x),bad⟩)
    rw [← v.closure_eq]
    exact closure_minimal (Subset.refl _) ((closed _).union (closed _))
  by_cases s : ∀ t, A (f t) = (a/b) • B (f t)
  · exact ⟨_,Or.inl rfl,s⟩
  refine ⟨_,Or.inr rfl,?_⟩
  by_contra r
  push_neg at s r
  obtain ⟨t,ht⟩ := s
  obtain ⟨u,hu⟩ := r
  have h := isPreconnected_closed_iff.mp isPreconnected_univ S T (closed _) (closed _) cover
    ⟨u,mem_univ u,(cover (mem_univ u)).resolve_right hu⟩
    ⟨t,mem_univ t,(cover (mem_univ t)).resolve_left ht⟩
  obtain ⟨z,_,hz,he⟩ := h
  change A (f z) = (a/b) • B (f z) at hz
  change A (f z) = (-(a/b)) • B (f z) at he
  rw [neg_smul,← hz] at he
  have zero : A (f z) = 0 := by
    have n : (2:ℝ) • A (f z) = 0 := by rw [two_smul,← sub_neg_eq_add,← he,sub_self]
    exact (smul_eq_zero.mp n).resolve_left (by norm_num)
  have e := p.speed z
  rw [zero,norm_zero] at e
  exact p.positive.ne e

theorem follow (p : Run f A a) (q : Run g B b)
    {K : NNReal} (cb : LipschitzWith K B) (atOrigin : f x = g y)
    {c : ℝ} (matchAll : ∀ t, A (f t) = c • B (f t)) :
    ∀ t, f t = g (y + c*(t-x)) := by
  have l := (c • (ContinuousLinearMap.id ℝ E)).lipschitz.comp cb
  have h : f = fun t => g (y + c*(t-x)) := by
    refine ODE_solution_unique_univ (v := fun _ z => c • B z) (s := fun _ => univ)
      (t₀ := x) (fun _ => l.lipschitzOnWith) (fun t => ⟨?_,mem_univ _⟩)
      (fun t => ⟨?_,mem_univ _⟩) ?_
    · change HasDerivAt f (c • B (f t)) t
      rw [← matchAll]
      exact p.moves t
    · have v : HasDerivAt (fun t => y + c*(t-x)) c t := by
        simpa using (((hasDerivAt_id' t).sub_const x).const_mul c).const_add y
      exact (q.moves _).scomp t v
    simpa using atOrigin
  exact congrFun h

theorem untimed (p : Run f A a) (q : Run g B b)
    (ca : Continuous A) {K : NNReal} (cb : LipschitzWith K B)
    (share : range f ⊆ range g) :
    ∃ c, (c = a/b ∨ c = -(a/b)) ∧
      ∀ x y, f x = g y → ∀ t, f t = g (y + c*(t-x)) := by
  obtain ⟨c,w,e⟩ := motion p q ca cb.continuous share
  exact ⟨c,w,fun _ _ h => follow p q cb h e⟩

end
end ModularTime.Time
