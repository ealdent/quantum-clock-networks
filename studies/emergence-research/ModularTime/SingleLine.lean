import ModularTime.ComparisonGroup

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

def upper (f : ℝ → ℂ) := ∫ x in Ioi (1:ℝ), ‖f x‖^2

def tick (f : ℝ → ℂ) : Prop := ready f ∧ upper f = Real.exp (-1)

theorem tail (p : Coordinate) : upper (wave p) = Real.exp (-p.a^2) := by
  have h := sq_pos_of_pos p.pos
  unfold upper
  simp_rw [intensity,← neg_mul]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos h),mul_one]
  field_simp
  exact div_self p.pos.ne'

theorem selected {f : ℝ → ℂ} (u : tick f) :
    ∃ s, f =ᵐ[line] wave (mark s) := by
  obtain ⟨p,m,_⟩ := coords u.1
  have k : upper f = upper (wave p) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi
      (show (0:ℝ) ≤ 1 from zero_le_one)) m] with x l
    rw [l]
  rw [tail,u.2,Real.exp_eq_exp] at k
  have l : p.a = 1 := by nlinarith [p.pos]
  have e : p = mark p.t := by
    cases p
    dsimp only [mark] at *
    congr 1
  exact ⟨p.t,by rwa [← e]⟩

theorem occurs (s : ℝ) : tick (wave (mark s)) :=
  ⟨realized _,by simp [tail,mark]⟩

/-- One comparison with two graph weights. No generator or
reference date in the data. Each reading provides a global chart. -/
theorem time (f : ℝ → ℂ) (h : tick f) :
    ∃ g : ℝ → ℝ → ℂ, (∀ s, tick (g s)) ∧ f =ᵐ[line] g 0 ∧
      (∀ k, tick k → ∃! s, k =ᵐ[line] g s) ∧
      ∀ s t, (dot (g s) (g t))⁻¹ = 1 + ((t-s:ℝ):ℂ) * Complex.I := by
  obtain ⟨u,m⟩ := selected h
  refine ⟨fun t => wave (mark (u+t)),fun _ => occurs _,by simpa using m,?_,?_⟩
  · intro k v
    obtain ⟨r,w⟩ := selected v
    refine ⟨r-u,by simpa using w,?_⟩
    intro s e
    have b : mark (u+s) = mark r := unique (e.symm.trans w)
    have a := congrArg Coordinate.t b
    dsimp [mark] at a
    linarith
  intro s t
  apply (timed (Filter.EventuallyEq.rfl (f := wave (mark (u+s))))
    (Filter.EventuallyEq.rfl (f := wave (mark (u+t))))).mpr
  simp [mark]

theorem translations {F : Coordinate → Coordinate}
    (h : ∀ p q, inverse (F p) (F q) = inverse p q)
    (k : ∀ p, upper (wave (F p)) = upper (wave p)) :
    ∃ t, ∀ p, (F p).a = p.a ∧ (F p).t = p.t + t := by
  obtain ⟨b,t,v,u⟩ := affine h
  have e := k (mark 0)
  rw [tail,tail,(u _).1,Real.exp_eq_exp] at e
  dsimp [mark] at e
  have m : b = 1 := by nlinarith
  refine ⟨t,?_⟩
  simpa [m] using u

end ModularTime.RayModel
end
