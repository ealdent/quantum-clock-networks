import ModularTime.LineFourth

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {K X S : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]

variable [Nonempty X] {D : Table X K} {H' S' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H] [CompleteSpace H']
  {R : Realization D H} {R' : Realization D H'}

/-- The second moment gives the real part. The only freedom in the
imaginary part at fourth order is a simultaneous change of sign. -/
theorem signs [TopologicalSpace X] (B : Action S R) (B' : Action S' R')
    (a : R.fourth = R'.fourth) (dense : ∀ s, Dense {t | D.active s t})
    (f : Continuous R.h) (g : Continuous R'.h) :
    ∃ ε : ℝ, ε^2 = 1 ∧ ∀ s t,
    ⟪R'.J (R'.W (D.v s)),R'.W (D.v t)⟫_ℝ =
      ε * ⟪R.J (R.W (D.v s)),R.W (D.v t)⟫_ℝ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨c,_,y,r⟩ := B.sign x
  obtain ⟨d,_,z,w⟩ := B'.sign x
  rw [R.agree R' a dense f g] at y
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (z.unique y) with e|e
  · refine ⟨1,by norm_num,fun s t => ?_⟩
    rw [w,r,e,one_mul]
  refine ⟨-1,by norm_num,fun s t => ?_⟩
  rw [w,r,e]
  ring

omit [Nonempty X] [CompleteSpace H] in
theorem saturated (B : Action S R) (x : X) (u : ℝ) (q : u^2 = 1)
    (y : ⟪R.e,R.h x⟫_ℝ = u) : ∀ s, R.h s = u • R.e := by
  intro s
  have e : ‖R.e‖ = 1 := by rw [Realization.e,R.J.norm_map,R.W.norm_map,D.unit]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,R.normalized,norm_smul,Real.norm_eq_abs,e,mul_one,sq_abs,q,
      real_inner_smul_right,real_inner_comm,B.const s x,y]
  nlinarith

/-- The saturated case leaves no rotating hidden direction, even in a
larger realization. -/
theorem fixed_line (B : Action S R) (one : IsGLB (averages (kernel R.h)) 1) :
    ∃ ε : ℝ, ε^2 = 1 ∧ ∀ t, R.h t = ε • R.e := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have m := (B.calibration x).unique one
  exact ⟨_,m,saturated B x _ m rfl⟩

end ModularTime.HiddenLine

