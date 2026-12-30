import ModularTime.StepSmall

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

open ModularTime.ReturnTest

variable {X I : Type*} [Nonempty X] {f : X → ℝ} {g : I → X → ℝ}

def Linked (f : X → ℝ) (g : I → X → ℝ) :=
  ∀ x y, ∃ p : ℝ → X, p 0=x ∧ p 1=y ∧
    AnalyticLine (f ∘ p) ∧ ∀ i, AnalyticLine (g i ∘ p)

omit [Nonempty X] in
theorem all_orient (a : Linked f g) {i : I} (sq : ∀ x, f x^2 = g i x^2) :
    f = g i ∨ f = -g i := by
  by_cases z : ∀ x, f x = 0
  · left
    funext x
    have he := sq x
    rw [z,zero_pow (by decide : 2≠0)] at he
    exact (z x).trans (sq_eq_zero_iff.mp he.symm).symm
  push Not at z
  obtain ⟨x,hx⟩ := z
  have same {v : X → ℝ} (h : f x = v x) (hs : ∀ t, f t^2=v t^2)
      (reg : ∀ p : ℝ → X, AnalyticLine (g i ∘ p) → AnalyticLine (v ∘ p)) : f=v := by
    funext y
    obtain ⟨p,h0,h1,af,b⟩ := a x y
    have e := one_sign af (reg p (b i)) (by simpa [h0] using h) (by simpa [h0] using hx)
      (fun t => hs (p t))
    simpa [h1] using congrFun e 1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq x) with h|h
  · exact .inl (same h sq (fun _ z => z))
  · exact .inr (same (v:=-g i) h (by simpa using sq) (fun _ z => z.neg))

theorem separate (a : Linked f g) (s : Finset I) :
    ∃ x, ∀ i ∈ s, f x^2 = g i x^2 → ∀ y, f y^2 = g i y^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary X,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases good : ∀ y, f y^2 = g i y^2
    · exact ⟨x,by simpa [good] using hx⟩
    push Not at good
    obtain ⟨y,hy⟩ := good
    obtain ⟨p,h0,h1,af,b⟩ := a x y
    have prev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j ∈ s, f (p t)^2 = g j (p t)^2 → ∀ u, f u^2=g j u^2 := by
      apply (Finset.eventually_all s).mpr
      intro j hj
      by_cases he : f x^2=g j x^2
      · exact .of_forall (fun _ _ => hx j hj he)
      have near : ∀ᶠ t in 𝓝 (0:ℝ), f (p t)^2 ≠ g j (p t)^2 :=
        (isOpen_ne_fun (af.continuous.pow 2) ((b j).continuous.pow 2)).mem_nhds
          (by simpa [h0] using he)
      exact near.mono (fun _ h e => False.elim (h e))
    have fresh : ∃ t, (∀ j ∈ s, f (p t)^2=g j (p t)^2 → ∀ u, f u^2=g j u^2) ∧
        f (p t)^2 ≠ g i (p t)^2 := by
      by_contra! hn
      have e := (af.pow 2).eq_of_eventuallyEq ((b i).pow 2) (prev.mono hn)
      exact hy (by simpa [h1] using congrFun e 1)
    obtain ⟨t,ht,hn⟩ := fresh
    exact ⟨p t,by simpa [hn] using ht⟩

theorem one_more [Fintype I] (a : Linked f g) :
    ∃ x, ∀ i, f x^2 = g i x^2 → f=g i ∨ f= -g i := by
  obtain ⟨x,hx⟩ := separate a Finset.univ
  exact ⟨x,fun i e => all_orient a (hx i (Finset.mem_univ _) e)⟩

end ModularTime.ReturnSteps

