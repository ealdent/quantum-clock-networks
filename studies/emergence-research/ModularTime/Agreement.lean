import ModularTime.Transport

/-! The elapsed-time relation is a subgroup relation. A second use
of Baire gives a short arc with bounded representatives. -/
namespace ModularTime.Ruler
open Set Filter Topology Metric
noncomputable section
variable {X : Type*} [MetricSpace X] {f g : ℝ → X}

def regular (f g : ℝ → X) : Prop :=
  ∀ a b s t, f a = g s → f b = g t → f (a-b) = g (s-t)

theorem coherent (p : Dial f) (q : Dial g) (seen : range f ⊆ range g)
    (z : f 0 = g 0) : regular f g := by
  choose u w using fun t => seen (mem_range_self t)
  intro a b s t h k
  have m := compatible p q (fun i => (w i).symm) z b (a-b)
  rw [add_sub_cancel] at m
  rw [← m,sub_eq_add_neg,sub_eq_add_neg,q.slide ((w _).trans h)]
  have r := q.slide ((w _).trans k) (s-u b-t)
  rw [show u b+(s-u b-t) = s + -t by ring,show t+(s-u b-t) = s + -u b by ring] at r
  exact r.symm

theorem short (p : Dial f) (q : Dial g) (seen : range f ⊆ range g) (r : regular f g)
    (d : ℝ) (pos : 0 < d) :
    ∃ a : ℝ, 0 < a ∧ ∀ t ∈ Icc 0 a, ∃ s, f t = g s ∧ |s| ≤ d := by
  let Y := fun n : ℤ => f ⁻¹' (g '' segment d n)
  have closed : ∀ n, IsClosed (Y n) := fun n =>
    (isCompact_Icc.image q.cont).isClosed.preimage p.cont
  have cov (t : ℝ) : ∃ n, t ∈ Y n := by
    obtain ⟨v,h⟩ := seen (mem_range_self t)
    obtain ⟨n,k⟩ := tile pos v
    exact ⟨n,v,k,h⟩
  obtain ⟨n,a,b,⟨x,_,ax,xb⟩,l⟩ := restricted_cover isClosed_univ univ_nonempty closed cov
  obtain ⟨u,hu,z⟩ := l ⟨mem_univ x,ax,xb⟩
  refine ⟨(b-x)/2,by linarith,?_⟩
  rintro t ⟨j,k⟩
  obtain ⟨v,hv,y⟩ := l (show t+x ∈ _ ∩ Ioo a b from
    ⟨mem_univ _,by linarith,by linarith⟩)
  refine ⟨v-u,?_,diameter hv hu⟩
  simpa only [add_sub_cancel_right] using r _ _ v u y.symm z.symm

omit [MetricSpace X] in
theorem regular.add (r : regular f g) (z : f 0 = g 0) (a b s t : ℝ)
    (h : f a = g s) (k : f b = g t) : f (a+b) = g (s+t) := by
  simpa only [zero_sub,sub_neg_eq_add] using r _ _ _ _ h (r _ _ _ _ z k)

def agrees (r : regular f g) (z : f 0 = g 0) (c : ℝ) : AddSubgroup ℝ where
  carrier := {t | f t = g (c*t)}
  zero_mem' := by simp [z]
  add_mem' := by
    intro a b h k
    change f (a+b) = g _
    rw [mul_add]
    exact r.add z _ _ _ _ h k
  neg_mem' := by
    intro a h
    change f (-a) = g _
    simpa only [zero_sub,mul_neg] using r _ _ 0 (c*a) z (show f a = g _ from h)

end
end ModularTime.Ruler
