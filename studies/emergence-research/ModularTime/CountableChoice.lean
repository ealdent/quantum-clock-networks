import ModularTime.Ruler
import ModularTime.TwoRates

namespace ModularTime.Choice
open Set Real Returns Ruler
open scoped ComplexConjugate
noncomputable section
variable {X Y : Type*} [MetricSpace X] {f : ℝ → X}

theorem fiber (p : Dial f) (x : X) : {s | f s = x}.Countable := by
  obtain ⟨d,l,e⟩ := p.gap
  have c (n : ℤ) : (segment d n ∩ {t | f t = x}).Subsingleton := by
    intro s a t b
    exact e s t (diameter a.1 b.1) (a.2.trans b.2.symm)
  refine (countable_iUnion (fun n => (c n).countable)).mono ?_
  intro t m
  obtain ⟨n,h⟩ := tile l t
  exact mem_iUnion.mpr ⟨n,h,m⟩

/-- A fixed live first block allows only countably many second
blocks, even if one forgets all the time labels and the list order. -/
theorem others (A : ℕ → ℝ → X) (B : ℕ → ℝ → Y) (x : X)
    (live : ∀ n t, A n t = x → Dial (A n)) :
    {z | ∃ n t, A n t = x ∧ B n t = z}.Countable := by
  have c (n : ℕ) : {t | A n t = x}.Countable := by
    by_cases h : ∃ t, A n t = x
    · obtain ⟨t,v⟩ := h
      exact fiber (live _ _ v) _
    rw [show {t | A n t = x} = ∅ by ext t;simp;exact fun e => h ⟨t,e⟩]
    exact countable_empty
  refine (countable_iUnion (fun n => (c n).image (B n))).mono ?_
  rintro _ ⟨n,t,m,rfl⟩
  exact mem_iUnion.mpr ⟨n,t,m,rfl⟩

theorem phases : ¬(range phase).Countable := by
  intro g
  have r : Set.Countable (Complex.arg '' range phase) := by exact g.image _
  have v : Ioo 0 π ⊆ Complex.arg '' range phase := by
    intro a h
    refine ⟨phase a,mem_range_self a,?_⟩
    rw [phase,Complex.arg_exp_mul_I,toIocMod_eq_self]
    exact ⟨by linarith [h.1,pi_pos],by linarith [h.2]⟩
  obtain ⟨x,a,b,c⟩ := (r.dense_compl ℝ).exists_between pi_pos
  exact a (v ⟨b,c⟩)

theorem escape {E : Type*} [AddCommGroup E] [Module ℂ E] (b : E) (nz : b ≠ 0)
    (A : ℕ → ℝ → X) (B : ℕ → ℝ → E) (x : X)
    (live : ∀ n t, A n t = x → Dial (A n)) :
    ∃ s, ∀ n t, A n t = x → B n t ≠ phase s • b := by
  by_contra! h
  apply phases
  have r := others A B x live
  refine (r.preimage (f := fun z : ℂ => z • b) (smul_left_injective ℂ nz)).mono ?_
  rintro _ ⟨s,rfl⟩
  exact h s
end
end ModularTime.Choice
