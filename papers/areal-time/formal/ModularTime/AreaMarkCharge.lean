import ModularTime.AreaMarkPair
import ModularTime.AreaReadMixture

/-! Phase addition and its price, including the zero-radius convention. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Marks
open Real Finset Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 1100000

def price (a t : ℝ) : ℝ := a+4*t^2/a

def allowed (a t : ℝ) : Prop := 0 < a ∨ (a = 0 ∧ t = 0)

variable {a b t u : ℝ}

theorem price_pos (h : allowed a t) : 0 ≤ price a t := by
  rcases h with ha | ⟨rfl,rfl⟩
  · unfold price; positivity
  simp [price]

theorem price_abs (h : allowed a t) : 4*|t| ≤ price a t := by
  rcases h with ha | ⟨rfl,rfl⟩
  · unfold price
    field_simp
    nlinarith [sq_nonneg (a-2*|t|),sq_abs t]
  simp [price]

theorem price_square (ha : 0 < a) (ht : t^2 ≤ u^2) :
    price a t ≤ price a u :=
  add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) ha.le)

theorem price_add (ha : allowed a t) (hb : allowed b u) :
    price (a+b) (t+u) ≤ price a t + price b u := by
  rcases ha with ha | ⟨rfl,rfl⟩
  · rcases hb with hb | ⟨rfl,rfl⟩
    · unfold price
      field_simp
      nlinarith [sq_nonneg (b*t-a*u)]
    simp [price]
  simp [price]

theorem price_locator (ha : allowed a t) (hb : 0 < b) (h : |u| ≤ b) {v : ℝ}
    (hv : |v| ≤ |t+u|) :
    price (a+2*b) v ≤ price a t + 4*b := by
  have hp : 0 < a+2*b := by rcases ha with ha|⟨rfl,_⟩ <;> linarith
  have hx := pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at hx
  rw [sq_abs] at hy
  refine (price_square hp hx).trans ((price_add ha (.inl (by positivity : 0 < 2*b))).trans ?_)
  apply add_le_add le_rfl
  unfold price
  field_simp
  nlinarith

theorem price_cap (ha : 0 < a) (hab : a ≤ b) (ht : 2*|t| ≤ a) :
    price a t ≤ price b t := by
  have hb := ha.trans_le hab
  have hx : 4*t^2 ≤ a*b := by
    nlinarith [sq_abs t,pow_le_pow_left₀ (by positivity) ht 2]
  unfold price
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hx)]

theorem price_round (ha : allowed a t) (hb : 0 < b) (hab : a ≤ b) :
    0 < b ∧ price b t ≤ price a t + (b-a) := by
  refine ⟨hb,?_⟩
  rcases ha with ha | ⟨rfl,rfl⟩
  · have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*t^2) ha hab
    unfold price
    linarith
  simp [price]

theorem rotate_difference (t : ℝ) : ‖1-rotate t‖ ≤ |t| := by
  have h := rotate_gap 1 1 t
  rw [Complex.ofReal_one,one_mul] at h
  nlinarith [one_sub_sq_div_two_le_cos (x:=t),sq_abs t,abs_nonneg t,norm_nonneg (1-rotate t)]

end ModularTime.Gowdy.HistoryReader.Marks
