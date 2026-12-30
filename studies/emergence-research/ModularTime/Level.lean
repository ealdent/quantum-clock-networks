import ModularTime.Even

/-! Spheres at all but countably many radii contain no nonconstant
continuous path in the orbit, even if its closure is much larger. -/
namespace ModularTime.Ruler
open Set Filter Topology Metric
noncomputable section
variable {X : Type*} [MetricSpace X] {f g : ℝ → X}

def listed (g : ℝ → X) := range (fun r : ℚ => dist (g r) (g 0))

def piece (g : ℝ → X) (d R : ℝ) (n : ℤ) :=
  (g '' segment d n) ∩ sphere (g 0) R

theorem piece_small (q : Dial g) {d R : ℝ} (safe : R ∉ listed g)
    (sep : ∀ s t, |s-t| ≤ d → g s = g t → s = t) (n : ℤ)
    (Y : Set X) (h : Y ⊆ piece g d R n) (c : IsPreconnected Y) :
    Y.Subsingleton := by
  have k {s t : ℝ} (hs : s ∈ segment d n) (ht : t ∈ segment d n)
      (a : g s ∈ Y) (b : g t ∈ Y) (e : s < t) : False := by
    obtain ⟨r,lo,hi⟩ := exists_rat_btwn e
    let U := g '' Icc (n*d) r
    let V := g '' Icc r (n*d+d)
    have cov : Y ⊆ U ∪ V := by
      intro y hy
      obtain ⟨x,⟨i,j⟩,rfl⟩ := (h hy).1
      rcases le_total x (r:ℝ) with u|u
      · exact Or.inl ⟨x,⟨i,u⟩,rfl⟩
      exact Or.inr ⟨x,⟨u,j⟩,rfl⟩
    obtain ⟨x,xY,⟨u,z,rfl⟩,⟨v,w,l⟩⟩ := isPreconnected_closed_iff.mp c U V
      (isCompact_Icc.image q.cont).isClosed (isCompact_Icc.image q.cont).isClosed cov
      ⟨_,a,s,⟨hs.1,lo.le⟩,rfl⟩ ⟨_,b,t,⟨hi.le,ht.2⟩,rfl⟩
    have u' : u ∈ segment d n := ⟨z.1,z.2.trans (w.1.trans w.2)⟩
    have v' : v ∈ segment d n := ⟨z.1.trans (z.2.trans w.1),w.2⟩
    have m : u = r := le_antisymm z.2 (by rw [← sep v u (diameter v' u') l];exact w.1)
    apply safe
    refine ⟨r,?_⟩
    change dist (g r) (g 0) = R
    rw [← m]
    exact (h xY).2
  intro x hx y hy
  obtain ⟨s,hs,rfl⟩ := (h hx).1
  obtain ⟨t,ht,rfl⟩ := (h hy).1
  rcases lt_trichotomy s t with e|rfl|e
  · exact (k hs ht hx hy e).elim
  · rfl
  exact (k ht hs hy hx e).elim

theorem level (q : Dial g) {R : ℝ} (safe : R ∉ listed g)
    (c : Continuous f) (seen : range f ⊆ range g)
    (r : ∀ t, dist (f t) (g 0) = R) : ∀ t, f t = f 0 := by
  obtain ⟨d,p,k⟩ := q.gap
  apply thin c (piece g d R)
    (fun n => (isCompact_Icc.image q.cont).isClosed.inter isClosed_sphere)
    _ (piece_small q safe k)
  intro t
  obtain ⟨s,z⟩ := seen (mem_range_self t)
  obtain ⟨n,h⟩ := tile p s
  exact ⟨n,⟨s,h,z⟩,r t⟩

end
end ModularTime.Ruler
