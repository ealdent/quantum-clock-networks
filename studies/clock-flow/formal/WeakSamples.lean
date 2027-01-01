import ClockFlow.SignedProbe

/-! The odd signal and the difference of any two even signals obey
the same scalar smoothing equation. -/
noncomputable section
namespace ClockFlow.Support
open Real
variable {s : ℝ} {f g : ℝ → ℝ} {r t : ℕ → ℝ}

structure Smoothed (s : ℝ) (f : ℝ → ℝ) (r : ℕ → ℝ) : Prop where
  cont : Continuous f
  small : ∃ A, 0 < A ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ A*exp (s*x)
  solve : ∀ n, ∃ (g : ℝ → ℝ) (B : ℝ), 0 < B ∧ g 0 = r n ∧
      (∀ t, HasDerivAt g (sample s n*g t-f t) t) ∧
      ∀ x, 0 ≤ x → |g x| ≤ B*exp (s*x)

theorem Smoothed.vanish (p : Smoothed s f r) (h : Fast r) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, f x = 0 := by
  obtain ⟨_,a,b⟩ := p.small
  exact static_separation _ p.cont a b p.solve h

theorem Smoothed.agree (p : Smoothed s f r) (q : Smoothed s g t) (h : Fast (r-t)) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, f x = g x := by
  suffices Smoothed s (f-g) (r-t) from fun x hx => sub_eq_zero.mp (this.vanish h x hx)
  refine ⟨p.cont.sub q.cont,?_,?_⟩
  · obtain ⟨A,a,b⟩ := p.small
    obtain ⟨B,c,d⟩ := q.small
    refine ⟨A+B,by positivity,fun x hx => ?_⟩
    rw [add_mul]
    exact (abs_sub _ _).trans (add_le_add (b x hx) (d x hx))
  intro n
  obtain ⟨u,A,a,e,b,c⟩ := p.solve n
  obtain ⟨v,B,d,w,l,m⟩ := q.solve n
  refine ⟨u-v,A+B,by positivity,by rw [Pi.sub_apply,Pi.sub_apply,e,w],?_,?_⟩
  · intro x
    refine ((b x).sub (l x)).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  intro x hx
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (c x hx) (m x hx))

theorem even_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Waves.Family E} {u v : E} (R : Waves.Resolvent C s u v) :
    Smoothed s (fun x => inner ℝ (C.op x u) v) (fun n => sample s n * inner ℝ (R.y n) v) := by
  refine ⟨R.continuous,R.growth,?_⟩
  intro n
  obtain ⟨B,q,b⟩ := R.bound n
  refine ⟨fun t => sample s n*inner ℝ (C.op t (R.y n)) v + R.deriv n t,
    B,q,by simp [R.initial,C.zero],?_,b⟩
  apply smoothed _ (R.first n)
  intro t
  refine (R.second n t).congr_deriv ?_
  have eq := congrArg (fun x => inner ℝ (C.op t x) v) (R.solve n)
  simp only [map_add,map_smul,inner_add_left,real_inner_smul_left] at eq
  linarith

theorem odd_trace (c : Continuous f) (p : ∃ A, 0 < A ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ A*exp (s*x))
    (q : ∀ n, ∃ u v : ℝ → ℝ, u 0 = 0 ∧ v 0 = r n ∧
      (∀ x, HasDerivAt u (v x) x) ∧ (∀ x, HasDerivAt v (sample s n^2*u x-f x) x) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ x, 0 ≤ x → |sample s n*u x+v x| ≤ B*exp (s*x)) :
    Smoothed s f r := by
  refine ⟨c,p,?_⟩
  intro n
  obtain ⟨u,v,a,b,h,k,B,l,m⟩ := q n
  exact ⟨_,B,l,by simp [a,b],smoothed _ h k,m⟩

end ClockFlow.Support
