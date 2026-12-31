import ModularTime.AreaOrbit
import ModularTime.AreaEnergy

/-! Energy injected into a real doublet by the two opposite dilations.
The baseline frequency r need not equal the preparation precision a.
All statements are about unconditioned second moments. -/
noncomputable section
namespace ModularTime.Gowdy.Cov
open Real
set_option maxHeartbeats 900000

variable {r a b j u s : ℝ} {V : Cov}

def shiftedQ (b : ℝ) (V : Cov) := V.Q - 2*b*V.R + b^2*V.P
def load (r b : ℝ) (V : Cov) := shiftedQ b V + (r^2+b^2)*V.P
def field (j r : ℝ) (V : Cov) := j/2*(V.Q+r^2*V.P)
def after (s b : ℝ) (V : Cov) := move 1 (-b) (scale (s^2) (move 1 b V))

theorem balanced (hs : 0 < s) (j r b : ℝ) (V : Cov) :
    (field j r (after s b V) + field j r (after s⁻¹ b V))/2 - field j r V =
    j * ((s-s⁻¹)/2)^2 * load r b V := by
  unfold after field load shiftedQ move scale
  dsimp only
  field_simp
  ring

theorem heat (s j r b : ℝ) (V : Cov) :
    (field j r (after (exp s) b V) + field j r (after (exp (-s)) b V))/2 -
      field j r V = j * sinh s ^ 2 * load r b V := by
  rw [Real.exp_neg,balanced (exp_pos _),Real.sinh_eq,Real.exp_neg]

theorem shifted_bound (hv : V.phys) (b : ℝ) :
    1 + (V.R-b*V.P)^2 ≤ V.P * shiftedQ b V := by
  unfold shiftedQ
  have h := hv.2
  unfold det at h
  linarith only [h]

theorem shifted_pos (hv : V.phys) (b : ℝ) : 0 < shiftedQ b V :=
  pos_of_mul_pos_right ((by positivity : 0 < 1+(V.R-b*V.P)^2).trans_le
    (shifted_bound hv b)) hv.1.le

theorem load_lower (hv : V.phys) (hr : 1 ≤ r) (b : ℝ) : 2 ≤ load r b V := by
  have h1 : 1 ≤ r^2 + b^2 := by nlinarith [sq_nonneg b]
  have h2 : 2 ≤ V.P + shiftedQ b V := by
    have hp := hv.1
    have hq := shifted_pos hv b
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [shifted_bound hv b,sq_nonneg (V.R-b*V.P),
      sq_nonneg (V.P-shiftedQ b V)]
  unfold load
  linarith only [h2,mul_le_mul_of_nonneg_right h1 hv.1.le]

theorem load_upper (hv : V.phys) (ha : 0 < a) (r b u : ℝ) :
    load r b V ≤ (2*a + (2*(b-u)^2 + r^2 + b^2)/a)*((ref a u).loss V + 2) := by
  have h : shiftedQ b V ≤ 2*shiftedQ u V + 2*(b-u)^2*V.P := by
    have hp := shifted_pos hv (2*u-b)
    unfold shiftedQ at hp ⊢
    linarith only [hp]
  let c := 2*(b-u)^2 + r^2 + b^2
  have hc : 0 ≤ c := by unfold c; positivity
  have h' : load r b V ≤ 2*shiftedQ u V + c*V.P := by
    unfold load c
    linarith only [h]
  apply le_trans h'
  rw [ref_loss ha,sub_add_cancel]
  change _ ≤ (2*a+c/a)*(a*V.P+shiftedQ u V/a)
  have hp := hv.1
  have hq := shifted_pos hv u
  rw [add_mul (2*a) (c/a),mul_add (2*a),mul_add (c/a),show 2*a*(shiftedQ u V/a) = 2*shiftedQ u V by field_simp,
    show c/a*(a*V.P) = c*V.P by field_simp]
  linarith only [show 0 ≤ 2*a*(a*V.P) by positivity,
    show 0 ≤ c/a*(shiftedQ u V/a) by positivity]

theorem charge (hv : V.phys) (hr : 1 ≤ r) (hj : 0 ≤ j) (s b : ℝ) :
    2*j*min 1 (s^2) ≤
      (field j r (after (exp s) b V) + field j r (after (exp (-s)) b V))/2 -
        field j r V := by
  rw [heat,mul_assoc]
  have hs : s^2 ≤ sinh s ^ 2 := by
    have hx : |s|^2 ≤ sinh |s| ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (self_le_sinh_iff.mpr (abs_nonneg _)) _
    rcases le_total 0 s with h | h
    · simpa [abs_of_nonneg h] using hx
    · simpa [abs_of_nonpos h,sinh_neg] using hx
  calc
    _ ≤ 2 * (j * sinh s ^ 2) := by gcongr; exact (min_le_right _ _).trans hs
    _ = j * sinh s ^ 2 * 2 := mul_comm _ _
    _ ≤ _ := by gcongr; exact load_lower hv hr b

end ModularTime.Gowdy.Cov
