import ClockFlow.ArcBound

/-! Inside the ball a path may lose norm to a hidden channel. Test
its motion against a unit vector that is itself moving. -/
noncomputable section
namespace ClockFlow.Transport
open Real Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem combine {a b m n x y : ℝ} (px : 0 ≤ x) (py : 0 ≤ y)
    (h : a^2 ≤ m^2*x) (k : b^2 ≤ n^2*y) :
    (a+b)^2 ≤ (m^2+n^2)*(x+y) := by
  have r : 2*a*b ≤ m^2*y+n^2*x := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq_nonneg (m^2*y-n^2*x),
      mul_le_mul h k (sq_nonneg _) (by positivity)]
  linarith

theorem moving {y z u v : E} {m n : ℝ} (hy : ‖y‖ = 1) (hz : ‖z‖ ≤ 1)
    (t : inner ℝ u y = 0) (hu : ‖u‖^2 = n^2) (hv : ‖v‖^2 ≤ m^2*(1-‖z‖^2)) :
    (inner ℝ y v + inner ℝ u z)^2 ≤ (m^2+n^2)*(1-(inner ℝ y z)^2) := by
  let r := z - inner ℝ y z • y
  have p : ‖r‖^2 = ‖z‖^2-(inner ℝ y z)^2 := by
    dsimp [r]
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      hy,real_inner_smul_right,real_inner_comm z]
    ring
  have h : (inner ℝ y v)^2 ≤ m^2*(1-‖z‖^2) := by
    apply le_trans _ hv
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [hy] using abs_real_inner_le_norm y v) 2
  have k : (inner ℝ u z)^2 ≤ n^2*‖r‖^2 := by
    rw [← hu,← mul_pow,← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simpa [r,inner_sub_right,real_inner_smul_right,t] using abs_real_inner_le_norm u r
  have e := combine (show 0 ≤ 1-‖z‖^2 by nlinarith [norm_nonneg z]) (sq_nonneg _) h k
  rw [p,show 1-‖z‖^2+(‖z‖^2-(inner ℝ y z)^2) = 1-(inner ℝ y z)^2 by ring] at e
  exact e

structure BallPath (z v : ℝ → E) (m : ℝ) : Prop where
  cont : ContinuousOn z (Icc 0 1)
  der : ∀ x ∈ Ioo 0 1, HasDerivAt z (v x) x
  small : ∀ x ∈ Icc 0 1, ‖z x‖ ≤ 1
  speed : ∀ x ∈ Ioo 0 1, ‖v x‖^2 ≤ m^2*(1-‖z x‖^2)

structure Circle (y u : ℝ → E) (n : ℝ) : Prop where
  der : ∀ x, HasDerivAt y (u x) x
  unit : ∀ x, ‖y x‖ = 1
  speed : ∀ x, ‖u x‖^2 = n^2

variable {y z u v : ℝ → E} {m n : ℝ}

theorem Circle.tangent (t : Circle y u n) (x : ℝ) : inner ℝ (u x) (y x) = 0 := by
  have h := HasDerivAt.inner ℝ (t.der x) (t.der x)
  have e : (fun s => inner ℝ (y s) (y s)) = fun _ => (1:ℝ) := by
    funext s
    rw [real_inner_self_eq_norm_sq,t.unit,one_pow]
  rw [e] at h
  have k := h.unique (hasDerivAt_const x 1)
  rw [real_inner_comm] at k
  linarith

theorem BallPath.angle (p : BallPath z v m) (t : Circle y u n)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h : a < b) :
    |arccos (inner ℝ (y b) (z b))-arccos (inner ℝ (y a) (z a))| ≤
      √(m^2+n^2)*(b-a) := by
  have c : Continuous y := continuous_iff_continuousAt.mpr fun x => (t.der x).continuousAt
  apply angular_limit (g := fun x => inner ℝ (y x) (v x)+inner ℝ (u x) (z x))
    (sqrt_nonneg _) h (c.continuousOn.inner (p.cont.mono (Icc_subset_Icc ha hb)))
  · intro x hx
    apply (abs_real_inner_le_norm _ _).trans
    rw [t.unit,one_mul]
    exact p.small x (Icc_subset_Icc ha hb hx)
  · intro x hx
    exact HasDerivAt.inner ℝ (t.der x) (p.der x (Ioo_subset_Ioo ha hb hx))
  · intro x hx
    have l := Ioo_subset_Ioo ha hb hx
    rw [sq_sqrt (by positivity : 0 ≤ m^2+n^2)]
    exact moving (t.unit x) (p.small x (Ioo_subset_Icc_self l)) (t.tangent x)
      (t.speed x) (p.speed x l)

end ClockFlow.Transport
