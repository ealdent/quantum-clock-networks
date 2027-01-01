import ClockFlow.RayAlgebra

/-! Generation by finite words and the scalar strip property make the
state vector cyclic for each of the two generated half-orbits. -/
noncomputable section
namespace ClockFlow.Rays
open Set
variable {A : Type*} [Monoid A] {S B M : Set A} {x y : A} {s t : ℝ}

namespace Flow
variable (a : Flow A)

theorem eventually_inside (p : x ∈ Submonoid.closure (a.all S)) :
    ∃ c : ℝ, ∀ t, c < t → a.act t x ∈ a.ray S := by
  suffices ∃ c : ℝ, ∀ t, c < t → a.act t x ∈ Submonoid.closure (a.pos S) by
    obtain ⟨c,d⟩ := this
    exact ⟨c,fun t ht => words (d t ht)⟩
  induction p using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨w,hw,s,rfl⟩ := hy
    exact ⟨-s,fun t ht => Submonoid.subset_closure ⟨w,hw,t+s,by linarith,a.add _ _ _⟩⟩
  | one => exact ⟨0,fun t _ => by rw [map_one]; exact Submonoid.one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r,g⟩ := hx
    obtain ⟨s,d⟩ := hy
    refine ⟨max r s,fun t ht => ?_⟩
    rw [map_mul]
    exact Submonoid.mul_mem _ (g t (max_lt_iff.mp ht).1) (d t (max_lt_iff.mp ht).2)

variable {V : Type*} [Zero V] (read : V → A → ℂ)

/-- For read v x = ⟨v,x Ω⟩ this is cyclicity. -/
def Total (S : Set A) := ∀ v, (∀ x ∈ S, read v x = 0) → v = 0

structure Words (S : Set A) : Prop where
  dense : Total read (Submonoid.closure (a.all S))
  analytic : ∀ v x, x ∈ Submonoid.closure (a.all S) →
    ∃ (h : ℝ) (F : ℂ → ℂ), 0 < h ∧ Continuous F ∧ DifferentiableOn ℂ F (Edge.band h) ∧
      ∀ z : ℂ, z.im ≤ 0 → F z = read v (a.act z.re x)

theorem total (p : a.Words read S) : Total read (a.ray S) := by
  intro v d
  apply p.dense v
  intro x hx
  obtain ⟨c,q⟩ := a.eventually_inside hx
  obtain ⟨h,F,k,u,g,t⟩ := p.analytic v x hx
  have l : Edge.Boundary c h F := by
    refine ⟨u,g,fun z hz h0 => ?_⟩
    rw [t z h0]
    exact d _ (q _ hz)
  have r := l.bottom k 0
  rw [Complex.ofReal_zero,t 0 le_rfl,Complex.zero_re,a.origin] at r
  exact r

structure Standard (M N : Set A) : Prop where
  sub : N ⊆ M
  proper : N ≠ M
  half : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ N, a.act t x ∈ N
  cyclic : Total read N
  relative : Total read (M ∩ N.centralizer)

/-- The center of M cannot be cyclic. This covers all nontrivial
factors in the standard representation. -/
theorem standard (m : alg M = M) (c : ¬ Total read (M ∩ M.centralizer))
    (s : a.all S ⊆ M) (b : a.rev.all B ⊆ M)
    (p : a.Words read S) (q : a.rev.Words read B) (h : a.Test S B) :
    a.Standard read M (a.ray S) := by
  have z : Total read (M ∩ (a.ray S).centralizer) := by
    intro v r
    apply a.rev.total read q v
    intro x hx
    exact r x ⟨a.rev.included b m hx,a.separate h hx⟩
  exact ⟨a.included s m,fun t => c (by rw [t] at z; exact z),fun _ e _ y => a.inward y e,
    a.total read p,z⟩

end Flow
end ClockFlow.Rays
