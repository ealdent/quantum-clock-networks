import ModularTime.CliffPair

noncomputable section
namespace ModularTime.Clifford.Cosine
open Real Set Submodule
open scoped InnerProductSpace
variable {K : Type*} [Fintype K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ω a : K → ℝ} {R U : ℝ → Op H} {g : H}
variable [DecidableEq K] {i j : K} {A B P Q : Op H}

attribute [local instance] realSpace

theorem singleton (b : ∀ t, Bit (R t)) (d : Orbit R U g) (h : Basic R ω a g)
    (only : ∀ k, k=i)
    (p : AxisOp R ω a i true A) (q : AxisOp R ω a i false B) :
    ∃ z : ℂ, B g=z • A g := by
  obtain ⟨z,w⟩ := occupied (d.covariant _ _) (reflection b) h (plane ω i) p q
  have u : vec ω a (0,true)=a i • axis true i := by
    apply PiLp.ext
    rintro ⟨k,x⟩
    rw [only k]
    cases x <;> simp [axis,EuclideanSpace.single_apply,vec,sign]
  have k := Lift.scale (a i) p
  rw [← u] at k
  have r : (a i:ℂ) • A (B g)=choose R (0,true) (B g) :=
    k.plus (.label (0,true)) (reflection b) h (Lift.moves q (root_mem _ _ 0))
  have l : (a i:ℂ) • A g=choose R (0,true) g :=
    k.plus (.label (0,true)) (reflection b) h (root_mem _ _ 1)
  have e := (reflection b (0,true)).inv (B g)
  rw [← r,← w,map_smul,map_smul,← l] at e
  exact ⟨(a i:ℂ)*(z*a i),by rw [← e,mul_smul,mul_smul]⟩

theorem pair (b : ∀ t, Bit (R t)) (unit : ‖g‖=1) (d : Orbit R U g) (h : Basic R ω a g)
    (iso : ∀ t x y, ⟪U t x,U t y⟫_ℂ=⟪x,y⟫_ℂ)
    (pos : ∀ k, 0<ω k) (non : ∀ k, a k≠0) (ne : ω i≠ω j) (only : ∀ k, k=i ∨ k=j)
    (p : AxisOp R ω a i true A) (q : AxisOp R ω a i false B)
    (u : AxisOp R ω a j true P) (v : AxisOp R ω a j false Q) :
    ∃ z : ℂ, B g=z • A g := by
  obtain ⟨z,w⟩ := occupied (d.covariant _ _) (reflection b) h (plane ω i) p q
  have f : ⟪g,P (A g)⟫_ℝ=0 := by
    rw [real_inner_eq_re_inner ℂ,← Lift.sym u (reflection b),across b d h iso pos ne.symm u p]
    exact map_zero _
  have t : B (A g) = -(z • g) := by
    rw [Lift.skew p q (plane ω i).cross h (root_mem _ _ 0),w]
  have z' : ⟪B (A g),Q (A g)⟫_ℝ=0 := by
    rw [t,real_inner_eq_re_inner ℂ,inner_neg_left,inner_smul_left,← Lift.sym v (reflection b),
      across b d h iso pos ne.symm v p,mul_zero,neg_zero]
    exact map_zero _
  have e := same_norm (pos i) (pos j) ne (non i) unit f z'
    (formula b unit h (fun w => ne (congrArg ω w)) only p q u v)
  rw [t,norm_neg,norm_smul,unit,mul_one] at e
  exact ⟨z,dependent (reflection b) h (plane ω i) p q w e⟩

end ModularTime.Clifford.Cosine

