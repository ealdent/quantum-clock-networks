import ModularTime.DetuneSplit

noncomputable section
namespace ModularTime.Detune
open scoped ComplexConjugate

def plus (Z W : ℂ) := (Z+W)/2
def minus (Z W : ℂ) := (Z-W)/2

theorem phase_forward (s t : ℝ) : φ (-(s+t))*φ (2*t)=φ t*φ (-s) := by
  rw [← add,← add,show -(s+t)+2*t=t + -s by ring]

theorem phase_back (s t : ℝ) : φ (-(s+t))=conj (φ t)*φ (-s) := by
  rw [← inverse,← add,show -(s+t)= -t + -s by ring]

theorem same_plus (Z W B : ℂ) (s t : ℝ) :
    φ (-(s+t))*(plus (φ (2*t)*Z) W * B) =
      plus (φ t*Z) (conj (φ t)*W)*(φ (-s)*B) := by
  unfold plus
  calc
    _ = (φ (-(s+t))*φ (2*t)*Z + φ (-(s+t))*W)/2*B := by ring
    _ = _ := by rw [phase_forward,phase_back s t];ring

theorem same_minus (Z W B : ℂ) (s t : ℝ) :
    φ (-(s+t))*(minus (φ (2*t)*Z) W * B) =
      minus (φ t*Z) (conj (φ t)*W)*(φ (-s)*B) := by
  unfold minus
  calc
    _ = (φ (-(s+t))*φ (2*t)*Z - φ (-(s+t))*W)/2*B := by ring
    _ = _ := by rw [phase_forward,phase_back s t];ring

/-- Cost of a binary node after compensating half the hidden phase.
The error available to both children is charged only quadratically. -/
theorem node (Z W A B : ℂ) (a : ‖Z‖=1) (b : ‖W‖=1) (s t : ℝ) :
    ‖plus Z W*A - φ (-(s+t))*(plus (φ (2*t)*Z) W*B)‖^2 +
    ‖minus Z W*A - φ (-(s+t))*(minus (φ (2*t)*Z) W*B)‖^2 ≤
    ‖A-φ (-s)*B‖^2+t^2/2*(‖A‖^2+‖B‖^2) := by
  rw [same_plus,same_minus]
  unfold plus minus
  rw [mixed _ _ _ _ _ a b,average _ _ _ (magnitude _),norm_mul (φ (-s)),
     magnitude,one_mul,show (φ t).re=Real.cos t from Complex.exp_ofReal_mul_I_re _]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _))
    (sub_nonneg.mpr (Real.cos_le_one t))).trans ?_
  exact mul_le_mul_of_nonneg_right
    (by linarith [Real.one_sub_sq_div_two_le_cos (x:=t)]) (by positivity)

end ModularTime.Detune

