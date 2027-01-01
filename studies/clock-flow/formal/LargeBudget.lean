import ClockFlow.SecondOrder

/-! A common small parameter for explicit finite error estimates. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}
variable {f : ℝ}

def target (E : ℝ) := (exp (E-1)+E+1)/4
def size (E : ℝ) := (E+2)/√(exp (E-1))
def margin (E : ℝ) := 1000*(E+2)*size E

structure Range (E Z v : ℝ) : Prop where
  large : 64 ≤ E
  base : Z=exp (E-1)
  tiny : v ≤ 1/1000
  pos : 0 < v
  scale : v^2*Z=(E+2)^2

theorem range (e : 64 ≤ E) : Range E (exp (E-1)) (size E) := by
  have p : 0 < E+2 := by linarith
  unfold size
  refine ⟨e,rfl,?_,by positivity,by rw [div_pow,sq_sqrt (exp_pos _).le,div_mul_cancel₀ _ (exp_pos _).ne']⟩
  rw [div_le_iff₀ (by positivity)]
  have t : 4 ≤ exp ((E-1)/16) := by linarith [add_one_le_exp ((E-1)/16)]
  have h : (E+2)/16 ≤ exp ((E-1)/16) := by linarith [add_one_le_exp ((E-1)/16)]
  have z := mul_le_mul h (pow_le_pow_left₀ (by norm_num) t 7) (by norm_num) (exp_pos _).le
  rw [← pow_succ',← exp_nat_mul] at z
  norm_num at z
  rw [show (8:ℝ)*((E-1)/16)=(E-1)/2 by ring] at z
  rw [show √(exp (E-1))=exp ((E-1)/2) by
    rw [sqrt_eq_iff_mul_self_eq (exp_pos _).le (exp_pos _).le,← exp_add]; congr 1; ring]
  linarith

namespace Range
variable (a : Range E Z v)
include a

theorem positive : 0 < Z := a.base.symm ▸ exp_pos _
theorem reserve : 1000000*(E+2)^2 ≤ Z := by
  rw [← a.scale,← mul_assoc]
  exact mul_le_of_le_one_left a.positive.le (by nlinarith [a.pos,a.tiny])
theorem small : E+2 ≤ v^2*Z := by rw [a.scale]; nlinarith [a.large]
theorem decay : eps E*Z ≤ 1 := by
  rw [a.base,eps,← exp_add,exp_le_one_iff]
  linarith

theorem high (s : Z/4 ≤ H+E) : 128 ≤ H ∧ 4*E ≤ H := by
  constructor <;> nlinarith [a.reserve,a.large]

theorem scale_tail (s : Z/4 ≤ H+E) : eps H*exp E ≤ v^2 := by
  have h := (a.high s).2
  apply le_of_mul_le_mul_right _ a.positive
  have w : eps H * exp E * Z ≤ 1 := by
    rw [a.base,eps,← exp_add,← exp_add,exp_le_one_iff]
    linarith [a.large]
  nlinarith [a.small,a.large]

end Range

theorem balance (u : 0 ≤ p) (s : p+q=E) (g : Z=exp (E-1)) :
    p*exp q ≤ Z ∧ (p-1)^2*Z ≤ (p+1)^2*(Z-p*exp q) := by
  have m : Z=exp (p-1)*exp q := by rw [g,← exp_add]; congr 1; linarith
  have x : p ≤ exp (p-1) := by linarith [add_one_le_exp (p-1)]
  constructor
  · rw [m]
    exact mul_le_mul_of_nonneg_right x (exp_pos _).le
  have k := pow_le_pow_left₀ (by linarith : 0 ≤ (p-1)/2+1) (add_one_le_exp ((p-1)/2)) 2
  rw [sq (exp _),← exp_add,show (p-1)/2+(p-1)/2=p-1 by ring] at k
  rw [m]
  linarith only [mul_le_mul_of_nonneg_right k (mul_nonneg u (exp_pos q).le)]

end ClockFlow.Rare
