import ClockFlow.Features

/-! A fixed positive probability measure that improves all the
selected distances. Keep the polynomial arbitrary at each test. -/
noncomputable section
namespace ClockFlow.Quadrature
open Real Distance Finset Sustained
variable {q : ℝ} {m i j : ℕ}

variable {s : Finset ℕ}

def level (q : ℝ) (s : Finset ℕ) := (1-q^2)^2/(16*s.card)
def weight (q : ℝ) (s : Finset ℕ) := (1 : ℝ → ℝ)+level q s • mix q s
def bonus (q : ℝ) (s : Finset ℕ) := (1-q^2)^3/(128*s.card)
def poly (n : ℕ) := Submodule.span ℝ {p | ∃ j ≤ n, wave j = p}

theorem payment {u c z : ℝ} (h : |c| ≤ 1) (p : -(1/2) ≤ z) :
    c^2+2*c*u+z*c^2-2*z^2 ≤ (1+z)*(c+u)^2 := by
  have w := abs_le.mp h
  linarith only [sq_nonneg (u+2*z*c),mul_nonneg (show 0 ≤ z+1/2 by linarith) (sq_nonneg u),
    mul_nonneg (sq_nonneg z) (show 0 ≤ 1-c^2 by nlinarith [w.1,w.2])]

theorem evaluation (p : 0 < q) (h : 2*i ≤ m) {P : ℝ → ℝ} (u : P ∈ poly i) :
    expect q m (wave i * P) = q^i * P (pole q) := by
  rw [poly] at u
  induction u using Submodule.span_induction with
  | mem x hx => obtain ⟨j,t,rfl⟩ := hx; exact reproduce p t (by omega)
  | zero => simp
  | add x y _ _ a b => rw [mul_add,map_add,a,b,Pi.add_apply,mul_add]
  | smul c x _ a => rw [mul_smul_comm,map_smul,a,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem monotone (p : 0 < q) (h : q < 1) (a : 2*q^(m+1) < 1-q)
    {f g : ℝ → ℝ} (b : ∀ x, |x| ≤ 1 → f x ≤ g x) : expect q m f ≤ expect q m g := by
  change mean (m+1) (fun x => density q m x*f x) ≤ mean (m+1) (fun x => density q m x*g x)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (b _ (inside _ _)) (positive p h a (inside _ _)).le

namespace Sample
variable (D : Sample q m s)
include D

theorem low (a : s.Nonempty) {x : ℝ} (b : |x| ≤ 1) :
    -(1/2) ≤ level q s*mix q s x := by
  have g := D.gap
  have u : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr a
  have w := mul_le_mul_of_nonneg_left (D.cap b) (show 0 ≤ level q s by unfold level; positivity)
  have l : level q s * (2*(s.card:ℝ)) ≤ 1/2 := by
    unfold level
    field_simp
    nlinarith [sq_nonneg q]
  have e := w.trans l
  rw [← abs_of_nonneg (show 0 ≤ level q s by unfold level; positivity),← abs_mul] at e
  exact (abs_le.mp e).1

theorem regular (a : s.Nonempty) {x : ℝ} (b : |x| ≤ 1) : 1/2 ≤ weight q s x := by
  rw [weight,Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
  linarith [D.low a b]

theorem normalized : expect q m (weight q s) = 1 := by
  rw [weight,map_add,mass,map_smul,D.zero,smul_zero,add_zero]

theorem improve (a : i ∈ s) :
    bonus q s ≤ level q s * expect q m (mix q s * wave i ^2) -
      2*level q s^2 * expect q m (mix q s^2) := by
  have g := D.gap
  have u : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr (show s.Nonempty from ⟨i,a⟩)
  have r := mul_le_mul_of_nonneg_left (D.gain a) (show 0 ≤ level q s by unfold level; positivity)
  have e := mul_le_mul_of_nonneg_left D.variance (show 0 ≤ 2*level q s^2 by positivity)
  apply le_trans _ (sub_le_sub r e)
  unfold level bonus
  exact le_of_eq (by field_simp; ring)

end Sample
end ClockFlow.Quadrature
