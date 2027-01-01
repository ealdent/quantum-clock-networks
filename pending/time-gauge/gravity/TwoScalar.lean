import HalfSection

/-! # Exact range of the massive interacting scalar channel

For a positive quartic coupling and any real mass, every smooth
strictly positive energy profile is obtained from a positive smooth
scalar profile. The positive branch suffices for the independence
argument. No field equation is imposed here.
-/
noncomputable section
namespace ADM.Quantum.Two
open TorusSpace Wheeler HJ Weight
open Half (Positive)
set_option synthInstance.maxHeartbeats 236000
set_option maxHeartbeats 1030000

def root (x : R) := x * Density.rootInv x

theorem root_at {x : R} (hx : Positive x) (p : Point) :
    eval p (root x) = Real.sqrt (eval p x) := by
  rw [root,map_mul,Density.root_eval hx]
  have e := Real.sqrt_pos.mpr (hx p)
  exact (mul_inv_eq_iff_eq_mul₀ e.ne').mpr (by rw [← pow_two,Real.sq_sqrt (hx p).le])

def ratio (a b : R) := a * Density.rootInv b ^ 2

theorem ratio_at (a : R) {b : R} (hb : Positive b) (p : Point) :
    eval p (ratio a b) = eval p a / eval p b := by
  rw [ratio,map_mul,map_pow,Density.root_eval hb,inv_pow,Real.sq_sqrt (hb p).le,
    div_eq_mul_inv]

theorem ratio_pos {a b : R} (ha : Positive a) (hb : Positive b) : Positive (ratio a b) :=
  fun p => by rw [ratio_at a hb]; exact div_pos (ha p) (hb p)

def discr (a b : ℝ) (y : R) := constR R (a^2) + (4*b) • y
def square (a b : ℝ) (y : R) := (2*b)⁻¹ • (root (discr a b y) - constR R a)
def scalarFor (a b : ℝ) (y : R) := root (square a b y)

theorem discr_at (a b : ℝ) (y : R) (p : Point) :
    eval p (discr a b y) = a^2 + 4*b * eval p y := by
  rw [discr,map_add,map_smul]
  rfl

theorem quadratic {x y a b : ℝ} (hb : 0 < b) (hy : 0 < y)
    (he : x = (2*b)⁻¹ * (Real.sqrt (a^2+4*b*y)-a)) :
    0 < x ∧ a*x+b*x^2 = y := by
  have hp : 0 < 4*b*y := by positivity
  have hs := Real.sq_sqrt (show 0 ≤ a^2+4*b*y by positivity)
  have he' : 2*b*x = Real.sqrt (a^2+4*b*y)-a := by
    rw [he,mul_inv_cancel_left₀ (by positivity)]
  constructor
  · have e : a < Real.sqrt (a^2+4*b*y) := by
      nlinarith [Real.sqrt_nonneg (a^2+4*b*y)]
    exact pos_of_mul_pos_right (by rw [he']; linarith) (by positivity)
  · rw [show Real.sqrt (a^2+4*b*y) = 2*b*x+a by linarith] at hs
    apply mul_left_cancel₀ (show 4*b ≠ 0 by positivity)
    linear_combination hs

theorem square_eval (a : ℝ) {b : ℝ} (hb : 0 < b) {y : R} (hy : Positive y) (p : Point) :
    0 < eval p (square a b y) ∧
      a * eval p (square a b y) + b * eval p (square a b y) ^ 2 = eval p y := by
  have hd : Positive (discr a b y) := by
    intro x
    rw [discr_at]
    have := hy x
    positivity
  apply quadratic hb (hy p)
  rw [square,map_smul,map_sub,root_at hd,discr_at]
  rfl

theorem scalar_eval (a : ℝ) {b : ℝ} (hb : 0 < b) {y : R} (hy : Positive y) :
    constR R a * scalarFor a b y ^ 2 + constR R b * scalarFor a b y ^ 4 = y := by
  apply eval_ext
  intro x
  have hp : Positive (square a b y) := fun p => (square_eval a hb hy p).1
  rw [map_add,map_mul,map_mul,map_pow,map_pow,scalarFor,root_at hp,
    show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (hp x).le]
  exact (square_eval a hb hy x).2

#print axioms root_at
#print axioms ratio_at
#print axioms quadratic
#print axioms scalar_eval
end ADM.Quantum.Two
