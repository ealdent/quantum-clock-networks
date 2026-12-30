import ModularTime.OrderedCover

namespace ModularTime.Epoch
open Set
noncomputable section

open Filter Topology Function Equiv
variable {L X : Type*} [TopologicalSpace L] [MetricSpace X]
  {π : L → X} {G : Subgroup (Perm L)} {a b : Perm L}

variable [ConditionallyCompleteLinearOrder L] [OrderTopology L] [DenselyOrdered L]
  (c : Cover π G)
include c

omit [DenselyOrdered L] in
theorem Cover.unique (u : a ∈ G) (v : b ∈ G) (s : StrictMono a)
    (t : StrictMono b) {x : L} (same : a x = b x) : a = b := by
  have k : b⁻¹ * a = 1 :=
    c.free (G.mul_mem (G.inv_mem v) u) ((plus_inv t).comp s)
      (x := x) (by rw [Perm.mul_apply,same,Perm.inv_apply_self])
  exact (inv_mul_eq_one.mp k).symm

theorem Cover.compare (u : a ∈ G) (v : b ∈ G) (s : StrictMono a)
    (t : StrictMono b) {x : L} (h : a x < b x) (y : L) : a y < b y := by
  by_contra! k
  obtain ⟨z,e⟩ := intermediate_value_univ₂ (c.motion a u) (c.motion b v) h.le k
  exact h.ne (congrArg (fun w : Perm L => w x) (c.unique u v s t e))

theorem Cover.centre (u : a ∈ G) (s : StrictAnti a) (x : L) : ∃ z, a z = z := by
  rcases le_total x (a x) with h|h
  · exact intermediate_value_univ₂ (c.motion a u) continuous_id (a := a x) (b := x)
      (s.antitone h) h
  exact intermediate_value_univ₂ (c.motion a u) continuous_id (a := x) (b := a x)
    h (s.antitone h)

theorem Cover.reflection (u : a ∈ G) (s : StrictAnti a) (x : L) :
    ∃ w ∈ G, StrictAnti (w : L → L) ∧ w x = x := by
  obtain ⟨z,h⟩ := c.centre u s x
  obtain ⟨b,v,e⟩ := c.transitive x z
  refine ⟨b⁻¹ * (a * b),G.mul_mem (G.inv_mem v) (G.mul_mem u v),?_,?_⟩
  · intro l r k
    rcases (c.motion b v).strictMono_of_inj b.injective with q|q
    · apply q.lt_iff_lt.mp
      simpa only [Perm.mul_apply,Perm.apply_inv_self] using s (q k)
    apply q.lt_iff_gt.mp
    simpa only [Perm.mul_apply,Perm.apply_inv_self] using s (q k)
  simp only [Perm.mul_apply,e,h]
  exact b.symm_apply_eq.mpr e.symm

theorem Cover.go (x y : L) : ∃ w ∈ G, StrictMono (w : L → L) ∧ w x = y := by
  obtain ⟨a,u,h⟩ := c.transitive x y
  rcases (c.motion a u).strictMono_of_inj a.injective with s|s
  · exact ⟨a,u,s,h⟩
  obtain ⟨b,v,t,k⟩ := c.reflection u s x
  exact ⟨a*b,G.mul_mem u v,s.comp t,by rw [Perm.mul_apply,k,h]⟩

/-- A square is always increasing. Every decreasing symmetry squares
to the identity, including lifts of circle reflections. -/
theorem Cover.reverse_twice (u : a ∈ G) (s : StrictAnti a) (x : L) :
    a*a = 1 := by
  obtain ⟨z,h⟩ := c.centre u s x
  exact c.free (G.mul_mem u u) (s.comp s) (x := z)
    (by simp only [Perm.mul_apply,h])
end
end ModularTime.Epoch
