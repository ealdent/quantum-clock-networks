import ModularTime.Cluster

/-! For a clock with three rationally independent frequencies, a
one-sided accumulation of sampling times suffices. This strengthens
the uncountable-intersection statement under spectral hypotheses. -/
namespace ModularTime.Dates
open Set Finset Real Filter Topology Unwrap
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ} {J : Type*}
variable {E H : Sites d → ℝ} {R S : Sites d → Sites d → ℂ}
variable {T V : J → ℝ} {U : Sites d → Sites d → ℂ}

theorem oscillation (w s : ℝ) : AnalyticOnNhd ℝ (fun t => turn (w*(t-s))) univ := by
  intro x _
  have a : AnalyticAt ℝ (fun t => 2*π*(w*(t-s))) x :=
    (analyticAt_const (v := 2*π)).mul ((analyticAt_const (v := w)).mul
      (analyticAt_id.sub (analyticAt_const (v := s))))
  exact analyticAt_cexp.restrictScalars.comp (((Complex.ofRealCLM.analyticAt _).comp a).mul
    (analyticAt_const (v := Complex.I)))

theorem harmonics (h : clustered T) {f g s : ℝ}
    (e : ∀ i, turn (f*(T i-s)) = turn (g*(T i-s))) : f = g := by
  have a := whole h (oscillation _ _) (oscillation _ _) e
  by_contra q
  obtain ⟨k,b⟩ := phase_iff.mp (a (s+1/(2*(f-g))))
  have r : 2*(k:ℝ) = 1 := by
    have nz := sub_ne_zero.mpr q
    rw [add_sub_cancel_left] at b
    field_simp at b
    apply mul_right_cancel₀ nz
    linarith
  have : 2*k = 1 := by exact_mod_cast r
  omega

theorem clustered.diff (h : clustered T) (o : J) : ∃ a, T a-T o ≠ 0 := by
  by_contra! eq
  have e : ∀ t : ℝ, t = T o := whole h (f := id) (g := fun _ => T o)
    (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_const) (fun x => sub_eq_zero.mp (eq x))
  exact zero_ne_one ((e 0).trans (e 1).symm)

theorem recurring {I : Type*} (h : clustered T) (o : J) (F G : I → ℝ)
    {i j k : I} (r : triple (F i) (F j) (F k))
    (same : ∀ l t, turn (G l*(V t-V o)) = turn (F l*(T t-T o))) :
    ∃ c : ℝ, c ≠ 0 ∧ (∀ l, G l = c*F l) ∧ (∀ t, V t-V o = (T t-T o)/c) := by
  obtain ⟨a,n⟩ := h.diff o
  let u := (V a-V o)/(T a-T o)
  have times (v : J) : V v-V o = u*(T v-T o) := by
    have e := collinear (T := fun t => T t-T o) (S := fun t => V t-V o) r same a v
    unfold u
    field_simp
    linarith
  have rows (l : I) : u*G l = F l := by
    apply harmonics h (s := T o)
    intro v
    rw [mul_comm u,mul_assoc,← times]
    exact same l v
  have pos : u ≠ 0 := (mul_ne_zero_iff.mp (show u*G i ≠ 0 by rw [rows];exact r.first.left)).1
  refine ⟨u⁻¹,inv_ne_zero pos,fun l => ?_,fun v => ?_⟩
  · rw [← rows l,inv_mul_cancel_left₀ pos]
  rw [div_inv_eq_mul,mul_comm,times]

/-- The dates in the competing model can go to infinity. -/
theorem accumulation (h : clustered T) (simple : Function.Injective E)
    (v : visible R) (r : hermitian R) (b i j k : Sites d)
    (rank : triple (gap E i b) (gap E j b) (gap E k b))
    (A : Alternative E R T H S V U) : calibrated E T H V U := by
  obtain ⟨e,lines⟩ := A.basis (h.lines simple v r)
  obtain ⟨_,near⟩ := h
  obtain ⟨_,o,_⟩ := near.exists
  obtain ⟨c,nz,eq,dur⟩ := recurring (V := V) ⟨_,near⟩ o (fun l => gap E l b)
    (fun l => gap H (e l) (e b)) rank (fun l t => shifts v A lines l b t o)
  refine ⟨e,c,H (e b)-c*E b,V o-T o/c,lines,nz,fun l => ?_,fun t => ?_⟩
  · have a := eq l
    unfold gap at a
    field_simp at a
    linarith
  have a := dur t
  rw [sub_div] at a
  linarith

end
end ModularTime.Dates
