import ModularTime.CliffRates

noncomputable section
namespace ModularTime.Clifford.Cosine
open Real Set Submodule
open scoped InnerProductSpace
variable {K : Type*} [Fintype K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ω a : K → ℝ} {R U : ℝ → Op H} {g : H}
variable [DecidableEq K] {i j : K} {A B P Q : Op H}

theorem pair_vec (sep : i≠j) (only : ∀ k, k=i ∨ k=j) (t : ℝ) :
    vec ω a (t,true) =
      ((a i*cos (ω i*t)) • axis true i+(a i*sin (ω i*t)) • axis false i)+
      ((a j*cos (ω j*t)) • axis true j+(a j*sin (ω j*t)) • axis false j) := by
  apply PiLp.ext
  rintro ⟨k,b⟩
  rcases only k with rfl|rfl <;> cases b <;>
    simp [vec,sign,axis,EuclideanSpace.single_apply,sep,sep.symm]

theorem bit_norm {F : Op H} (b : Bit F) (y : H) : ‖F y‖=‖y‖ := by
  have u := b.sym y (F y)
  rw [b.inv,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,← Complex.ofReal_pow] at u
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective u)

theorem unit_axis {s : Bool} (b : ∀ t, Bit (R t)) (w : ‖g‖=1) (h : Basic R ω a g)
    (p : AxisOp R ω a i s A) : ‖A g‖=1 := by
  have r := Lift.sym p (reflection b) g (A g)
  rw [Lift.unit p (by simp [axis]) h (root_mem _ _ 0),inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,w,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,← Complex.ofReal_pow] at r
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (Complex.ofReal_injective r)

attribute [local instance] realSpace
theorem formula (b : ∀ t, Bit (R t)) (w : ‖g‖=1) (h : Basic R ω a g)
    (sep : i≠j) (only : ∀ k, k=i ∨ k=j)
    (p : AxisOp R ω a i true A) (q : AxisOp R ω a i false B)
    (u : AxisOp R ω a j true P) (v : AxisOp R ω a j false Q)
    (t : ℝ) :
    ‖(a i*cos (ω i*t)) • g+(a i*sin (ω i*t)) • B (A g)+
      ((a j*cos (ω j*t)) • P (A g)+(a j*sin (ω j*t)) • Q (A g))‖=1 := by
  have k := Lift.add ((Lift.scale (a i*cos (ω i*t)) p).add
    (Lift.scale (a i*sin (ω i*t)) q)) ((Lift.scale (a j*cos (ω j*t)) u).add
    (Lift.scale (a j*sin (ω j*t)) v))
  rw [← pair_vec sep only] at k
  have z := k.plus (.label (t,true)) (reflection b) h (Lift.moves p (root_mem _ _ 0))
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Complex.coe_smul,
    Lift.unit p (by simp [axis]) h (root_mem _ _ 0)] at z
  rw [z,bit_norm (reflection b _),unit_axis b w h p]

end ModularTime.Clifford.Cosine

