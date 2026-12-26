import ClockFlow.ImageFactor
import ClockFlow.Strip

/-! A graph-core argument. The motion on the graph has a heat
semigroup on the first component and a unitary group on the second.
Analyticity in the quadrant gives density for the graph norm, not
merely density of the range of the heat kernel in the Hilbert norm. -/
noncomputable section
namespace ClockFlow.Ratio
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A B T R : E →L[ℂ] E} {U V : E ≃ₗᵢ[ℂ] E}
  {Γ : E → E → Prop} {x y h k z : E} {c : ℝ}

open Real

def Quadrant (f : ℝ → ℂ) := ∃ (a : ℝ) (F : ℂ → ℂ),
    0 < a ∧ Continuous F ∧ DifferentiableOn ℂ F (Edge.band a) ∧
    ∀ s : ℂ, s.im ≤ 0 → F s = f (exp s.re)

theorem recover {f : ℝ → ℂ} (q : Quadrant f) (g : Continuous f)
    (zero : ∀ t, 1 < t → f t = 0) : f 0 = 0 := by
  obtain ⟨a,F,k,b,d,r⟩ := q
  have e : Edge.Boundary 0 a F :=
    ⟨b,d,fun s h p => (r s p).trans (zero _ (one_lt_exp_iff.mpr h))⟩
  have m : Set.EqOn f 0 (Set.Ioi 0) := by
    intro t ht
    have z := e.bottom k (log t)
    rw [r _ (by simp),Complex.ofReal_re,exp_log ht] at z
    exact z
  have n := m.closure g continuous_const
  rw [closure_Ioi] at n
  exact n Set.left_mem_Ici

theorem either {f : ℝ → ℂ} (q : Quadrant f ∨ Quadrant (fun t => star (f t)))
    (g : Continuous f) (zero : ∀ t, 1 < t → f t = 0) : f 0=0 := by
  rcases q with q | q
  · exact recover q g zero
  have t := recover q g.star (fun t h => by rw [zero t h,star_zero])
  simpa using t

/-- Γ is the graph of the modular quarter power. U is the real
translation (its inverse appears on the second component). -/
structure Side (Γ : E → E → Prop) (A : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) where
  heat : ℝ → E → E
  back : ℝ → E → E
  start : ∀ x, heat 0 x=x
  first : ∀ t x, 0 ≤ t → heat (t+1) x=A (heat t x)
  init : ∀ x, back 0 x=x
  next : ∀ t x, 0 ≤ t → back (t+1) x=U.symm (back t x)
  keep : ∀ h k, Γ h k → ∀ t, 0 ≤ t → Γ (heat t h) (back t k)
  cont : ∀ h k, Continuous (fun t => heat t h) ∧ Continuous (fun t => back t k)
  analytic : ∀ h k z w,
    let f (t : ℝ) := inner ℂ z (heat t h) - inner ℂ w (back t k)
    Quadrant f ∨ Quadrant (fun t => star (f t))

namespace Side

theorem step (p : Side Γ A U) (g : Γ h k) : Γ (A h) (U.symm k) := by
  have q := p.keep h k g (0+1) (by norm_num)
  rw [p.first 0 _ le_rfl,p.next 0 _ le_rfl,p.start,p.init] at q
  exact q

theorem core (p : Side Γ A U) (g : Γ h k)
    (d : ∀ a b, Γ a b → inner ℂ z (A a) = inner ℂ x (U.symm b)) :
    inner ℂ z h = inner ℂ x k := by
  let f (t : ℝ) := inner ℂ z (p.heat t h) - inner ℂ x (p.back t k)
  obtain ⟨u,v⟩ := p.cont h k
  have n : f 0 = 0 := by
    apply either (p.analytic h k z x)
      ((continuous_const.inner u).sub (continuous_const.inner v))
    intro t ht
    obtain ⟨s,hs,rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ t=s+1 := ⟨t-1,by linarith,by ring⟩
    rw [p.first _ _ hs,p.next _ _ hs,d _ _ (p.keep _ _ g s hs),sub_self]
  unfold f at n
  rwa [p.start,p.init,sub_eq_zero] at n

end Side
end ClockFlow.Ratio
