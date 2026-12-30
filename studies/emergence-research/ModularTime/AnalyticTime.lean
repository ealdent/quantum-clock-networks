import ModularTime.Untimed

/-! An uncountable intersection suffices for analytic clocks. The
alternative is a countable set of shared observations, which may be
dense. The affine conclusion relates full maps and generators. -/
namespace ModularTime.Time
open Set Filter Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℝ → E} {u v : E} {a b x y : ℝ}

theorem differential (p : AnalyticOnNhd ℝ f univ) (A B : E →L[ℝ] E) (c : ℝ) :
    (∀ t, A (f t) = c • B (f t)) ∨ (agrees f A B c).Countable := by
  have u := (A.analyticOnNhd univ).comp p (mapsTo_univ _ _)
  have v := ((c • B).analyticOnNhd univ).comp p (mapsTo_univ _ _)
  rcases u.eqOn_or_eventually_ne_of_preconnected v isPreconnected_univ with same|fewest
  · exact Or.inl (fun t => same (mem_univ t))
  have m : (agrees f A B c)ᶜ ∈ codiscrete ℝ := fewest
  have d := (mem_codiscrete'.mp m).2
  rw [compl_compl] at d
  exact Or.inr (IsLindelof.of_coe.countable d)

variable {A B : E →L[ℝ] E}

theorem countable_or_same (p : Run f A a) (q : Run g B b)
    (an : AnalyticOnNhd ℝ f univ) :
    (range f ∩ range g).Countable ∨
    ∃ c, (c = a/b ∨ c = -(a/b)) ∧ ∀ t, A (f t) = c • B (f t) := by
  rcases differential an A B (a/b) with h|h
  · exact Or.inr ⟨_,Or.inl rfl,h⟩
  rcases differential an A B (-(a/b)) with v|v
  · exact Or.inr ⟨_,Or.inr rfl,v⟩
  left
  apply (((few p q).union (h.union v)).image f).mono
  rintro _ ⟨⟨t,rfl⟩,ht⟩
  refine ⟨t,?_,rfl⟩
  by_cases u : t ∈ agrees f A B (a/b) ∪ agrees f A B (-(a/b))
  · exact Or.inr u
  exact Or.inl ⟨ht,u⟩

/-- No time labels, common ordering, phase-unwrapping function or
nonrecurrence hypothesis. Agreement is on the observed linear span. -/
theorem uncountable (p : Run f A a) (q : Run g B b)
    (an : AnalyticOnNhd ℝ f univ)
    (common : ¬ (range f ∩ range g).Countable) :
    ∃ c, (c = a/b ∨ c = -(a/b)) ∧
      (∀ x ∈ Submodule.span ℝ (range f), A x = c • B x) ∧
      ∀ x y, f x = g y → ∀ t, f t = g (y + c*(t-x)) := by
  obtain ⟨c,h,w⟩ := (countable_or_same p q an).resolve_left common
  refine ⟨c,h,?_,fun _ _ eq => follow p q B.lipschitz eq w⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨t,rfl⟩ := h
    exact w t
  | zero => simp
  | add x y _ _ ix iy => rw [map_add,map_add,smul_add,ix,iy]
  | smul r x _ ix => rw [map_smul,map_smul,ix,smul_comm]

end
end ModularTime.Time
