import ClockFlow.Polygon

/-! The angle test for a simple ground state. No balance condition
on the bare position probabilities is needed. -/
noncomputable section
namespace ClockFlow.Scale
open Complex
open scoped ComplexConjugate Real
variable {s t : ℝ} {l : List ℝ} {u : List ℂ} {z w : ℂ}

theorem dead (h : ¬ Live u) (l : List ℝ) (len : u.length = l.length) :
    form l u = 0 := by
  induction u generalizing l with
  | nil => cases l <;> simp_all [form,dot,area4]
  | cons z u ih =>
    cases l with
    | nil => simp at len
    | cons s l =>
      have a : z = 0 := by by_contra n; exact h ⟨z,by simp,n⟩
      have b : ¬ Live u := by
        rintro ⟨v,m,n⟩
        exact h ⟨v,List.mem_cons_of_mem _ m,n⟩
      have e := ih b l (Nat.succ.inj len)
      simp only [form,squares] at e
      simpa [form,a,area4,squares,dot] using e

theorem Ground.stable (g : Ground l) : Stable l := by
  intro u a b
  by_cases c : Live u
  · exact (g u a b c).le
  exact (dead c l a).ge

theorem Ground.left (g : Ground (s::t::l)) : 0 < s+t := by
  let v := List.replicate l.length (0 : ℂ)
  have len : v.length = l.length := List.length_replicate
  have zz : v.sum = 0 := by simp [v]
  have nop : ¬ Live v := by
    rintro ⟨z,m,n⟩
    exact n (List.eq_of_mem_replicate m)
  have e := dead nop l len
  have h := g (1 :: -1 :: v) (by simp [len]) (by simp [zz]) ⟨1,by simp,one_ne_zero⟩
  simp [form,squares,dot,area4,zz] at h
  unfold form squares at e
  linarith

theorem Ground.merge (g : Ground (s::t::l)) : Ground (Scale.merge s t :: l) := by
  intro x len sum live
  cases x with
  | nil => simp at len
  | cons v u =>
    obtain ⟨z,w,rfl,e⟩ := optimal_split g.left v
    have a := g (z::w::u) (by simp_all only [List.length_cons]) (by
      simpa only [List.sum_cons,add_assoc] using sum) (join_live live)
    rw [combine g.left,e,normSq_zero,zero_div,add_zero] at a
    exact a

theorem Stable.extend (h : 0 < s+t) (g : Stable (merge s t :: l)) :
    Stable (s::t::l) := by
  rintro (_|⟨z,_|⟨w,u⟩⟩) len sum <;> simp at len
  rw [combine h]
  apply add_nonneg _ (div_nonneg (normSq_nonneg _) h.le)
  apply g
  · simpa using len
  simpa only [List.sum_cons,add_assoc] using sum

theorem extend_ground (h : 0 < s+t) (g : Ground (merge s t :: l)) :
    Ground (s::t::l) := by
  rintro (_|⟨z,_|⟨w,u⟩⟩) len sum live <;> simp at len
  have a : ((z+w)::u).length = (merge s t :: l).length := by simpa using len
  have b : ((z+w)::u).sum = 0 := by simpa only [List.sum_cons,add_assoc] using sum
  rw [combine h]
  by_cases p : Live ((z+w)::u)
  · exact add_pos_of_pos_of_nonneg (g _ a b p) (div_nonneg (normSq_nonneg _) h.le)
  apply add_pos_of_nonneg_of_pos (g.stable _ a b)
  apply div_pos _ h
  apply normSq_pos.mpr
  intro bad
  have v : z+w = 0 := by by_contra n; exact p ⟨_,List.mem_cons_self ..,n⟩
  obtain ⟨rfl,rfl⟩ := vanish h bad v
  obtain ⟨x,m,n⟩ := live
  exact p ⟨x,by simpa [n] using m,n⟩

theorem small_ground (l : List ℝ) (h : l.length ≤ 1) : Ground l := by
  intro v a b c
  obtain ⟨z,m,n⟩ := c
  cases v with
  | nil => simp at m
  | cons x v =>
    have : v = [] := List.length_eq_zero_iff.mp (by simp at a; omega)
    subst v
    simp at b
    simp [b,n] at m

theorem ground_angle (l : List ℝ) : Ground l ↔ budget l < π := by
  match l with
  | [] => exact iff_of_true (small_ground _ (by simp)) Real.pi_pos
  | [t] => exact iff_of_true (small_ground _ (by simp)) (by simpa [budget] using turn_lt t)
  | s::t::l =>
    have ih := ground_angle (merge s t :: l)
    constructor
    · intro g
      rw [← merge_budget l g.left]
      exact ih.mp g.merge
    intro b
    have h : 0 < s+t := by
      rw [← pair_turn]
      simp only [budget_cons] at b
      linarith [budget_nonneg l]
    exact extend_ground h (ih.mpr (by rw [merge_budget l h]; exact b))
termination_by l.length

end ClockFlow.Scale
