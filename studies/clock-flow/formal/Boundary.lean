import ClockFlow.Ground

/-! On the boundary, construct a zero direction with prescribed radius.
This gives the tangent inequality for every other positive calibration. -/
noncomputable section
namespace ClockFlow.Scale
open Complex
open scoped ComplexConjugate Real
variable {s t r : ℝ} {l : List ℝ}

def lengths (r : ℝ) (l : List ℝ) := l.map fun t => r/(1+t^2)

def Touches (r : ℝ) (l : List ℝ) :=
  ∃ u : List ℂ, u.length = l.length ∧ u.sum = 0 ∧ squares u = lengths r l ∧
    form l u = 0 ∧ Live u

theorem zero_pair (t : ℝ) (z : ℂ) : form [t,-t] [z,-z] = 0 := by
  simp [form,squares,dot,area4,normSq_apply]
  ring

theorem pair_stable (t : ℝ) : Stable [t,-t] := by
  rintro (_|⟨z,_|⟨w,u⟩⟩) a b <;> simp at a
  subst u
  have e : w = -z := by simpa using (eq_neg_of_add_eq_zero_right (by simpa using b : z+w=0))
  rw [e,zero_pair]

theorem pair_touches (hr : 0 < r) (t : ℝ) : Touches r [t,-t] := by
  let z : ℂ := ↑(Real.sqrt (r/(1+t^2)))
  have p : 0 < r/(1+t^2) := by positivity
  have q : normSq z = r/(1+t^2) := by
    simp [z,normSq_apply,← pow_two,Real.sq_sqrt p.le]
  refine ⟨[z,-z],rfl,by simp,?_,zero_pair _ _,⟨z,by simp,normSq_pos.mp (q.symm ▸ p)⟩⟩
  simp [squares,lengths,q]

theorem extend_touches (h : 0 < s+t) (k : Touches r (merge s t :: l)) :
    Touches r (s::t::l) := by
  obtain ⟨_|⟨v,u⟩,a,b,c,d,m⟩ := k
  · simp at a
  obtain ⟨z,w,rfl,e⟩ := optimal_split h v
  refine ⟨z::w::u,by simp_all only [List.length_cons],by
    simpa only [List.sum_cons,add_assoc] using b,?_,by
    rw [combine h,e,normSq_zero,zero_div,add_zero,d],join_live m⟩
  obtain ⟨f,g⟩ := radii h e
  simp only [squares,lengths,List.map_cons,List.cons.injEq] at c ⊢
  rw [c.1,mul_div_cancel₀ _ (by positivity)] at f g
  exact ⟨(eq_div_iff (by positivity)).mpr (by rw [mul_comm,f]),
    (eq_div_iff (by positivity)).mpr (by rw [mul_comm,g]),c.2⟩

theorem boundary (hr : 0 < r) (l : List ℝ) (a : budget l = π) :
    Stable l ∧ Touches r l := by
  match l with
  | [] => exact False.elim (Real.pi_pos.ne a)
  | [s] => exact False.elim ((turn_lt s).ne (by simpa [budget] using a))
  | s::t::l =>
    by_cases ne : l = []
    · subst l
      have e := pair_boundary.mp (show turn s + turn t = π by simpa [budget] using a)
      rw [show t = -s by linarith]
      exact ⟨pair_stable s,pair_touches hr s⟩
    have p := budget_pos ne
    have h : 0 < s+t := by
      rw [← pair_turn]
      simp only [budget_cons] at a
      linarith
    obtain ⟨b,c⟩ := boundary hr (merge s t :: l) ((merge_budget l h).trans a)
    exact ⟨b.extend h,extend_touches h c⟩
termination_by l.length

theorem support (hr : 0 < r) (a : budget l = π) {m : List ℝ} (g : Ground m)
    (len : m.length = l.length) :
    dot l (lengths r l) < dot m (lengths r l) := by
  obtain ⟨u,b,c,d,e,f⟩ := (boundary hr l a).2
  have pos := g u (b.trans len.symm) c f
  unfold form at e pos
  rw [← d]
  linarith

end ClockFlow.Scale
