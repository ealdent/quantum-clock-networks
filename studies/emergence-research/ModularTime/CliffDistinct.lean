import ModularTime.CliffDouble
import ModularTime.CliffSpin

noncomputable section
namespace ModularTime.Clifford.Cosine
open Real Set Submodule
open scoped InnerProductSpace
variable {K : Type*} [Fintype K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ω a : K → ℝ} {R U : ℝ → Op H} {g : H}

variable [DecidableEq K]
def AxisOp (R : ℝ → Op H) (ω a : K → ℝ) (k : K) (b : Bool) (A : Op H) :=
  Lift (choose R) (vec ω a) (axis b k) A

abbrev Basic (R : ℝ → Op H) (ω a : K → ℝ) (g : H) :=
  GramOn (choose R) g (vec ω a) 0

variable {i j : K} {A B P Q : Op H}

theorem axis_shift (b : ∀ t, Bit (R t)) (d : Orbit R U g) (h : Basic R ω a g)
    {s : Bool} (p : AxisOp R ω a i s A) (t : ℝ) :
    U t (A g)+U (-t) (A g)=((2:ℂ)*cos (ω i*t)) • A g := by
  have y := d.covariant ω a
  obtain ⟨P,c,e⟩ := y.shift p t
  obtain ⟨Q,f,l⟩ := y.shift p (-t)
  have z : flow ω t (axis s i)+flow ω (-t) (axis s i) =
      (2*cos (ω i*t)) • axis s i := by
    cases s
    · rw [(plane ω i).turn,(plane ω i).turn]
      simp only [mul_neg,sin_neg,cos_neg]
      module
    · rw [(plane ω i).rotate,(plane ω i).rotate]
      simp only [mul_neg,sin_neg,cos_neg]
      module
  have w := c.add f
  rw [z] at w
  have k : Lift (choose R) (vec ω a) ((2*cos (ω i*t)) • axis s i) _ :=
    Lift.scale (2*cos (ω i*t)) p
  have m := w.eq k (reflection b) h (root_mem _ _ 0)
  rw [LinearMap.add_apply,LinearMap.smul_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] at m
  rw [e,l,d.fixed,d.fixed,m]

theorem across (b : ∀ t, Bit (R t)) (d : Orbit R U g) (h : Basic R ω a g)
    (iso : ∀ t x y, ⟪U t x,U t y⟫_ℂ=⟪x,y⟫_ℂ)
    (pos : ∀ k, 0<ω k) (ne : ω i≠ω j)
    {s r : Bool} (p : AxisOp R ω a i s A) (q : AxisOp R ω a j r B) :
    ⟪A g,B g⟫_ℂ=0 := by
  obtain ⟨t,w⟩ := distinct (pos i) (pos j) ne
  have e (u : ℝ) : ⟪U u (A g),B g⟫_ℂ=⟪A g,U (-u) (B g)⟫_ℂ := by
    have x := d.covariant ω a
    obtain ⟨P,c,v⟩ := x.shift q (-u)
    obtain ⟨Q,f,l⟩ := x.shift c u
    have k : flow ω u (flow ω (-u) (axis r j))=axis r j := by
      cases r
      · rw [(plane ω j).turn,map_add,map_smul,map_smul,(plane ω j).rotate,(plane ω j).turn]
        simp only [mul_neg,sin_neg,cos_neg]
        calc
          _ = (cos (ω j*u)^2+sin (ω j*u)^2) • axis false j := by module
          _ = _ := by rw [cos_sq_add_sin_sq,one_smul]
      · rw [(plane ω j).rotate,map_add,map_smul,map_smul,(plane ω j).rotate,(plane ω j).turn]
        simp only [mul_neg,sin_neg,cos_neg]
        calc
          _ = (cos (ω j*u)^2+sin (ω j*u)^2) • axis true j := by module
          _ = _ := by rw [cos_sq_add_sin_sq,one_smul]
    rw [k] at f
    rw [← iso u (A g) (U (-u) (B g)),v,d.fixed,l,d.fixed,f.eq q (reflection b) h (root_mem _ _ 0)]
  have k : ⟪U t (A g)+U (-t) (A g),B g⟫_ℂ=⟪A g,U t (B g)+U (-t) (B g)⟫_ℂ := by
    rw [inner_add_left,e,e,neg_neg,inner_add_right,add_comm]
  rw [axis_shift b d h p,axis_shift b d h q,inner_smul_left,inner_smul_right,
    map_mul,map_ofNat,Complex.conj_ofReal] at k
  by_contra v
  exact w (Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (2:ℂ)≠0)
    (mul_right_cancel₀ v k)))

end ModularTime.Clifford.Cosine

