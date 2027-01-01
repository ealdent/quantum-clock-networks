import SliceWeylProjectorCurl

/-! # Cancellation of the nonlocal denominators in the two tidal symbols -/
noncomputable section
namespace ADM.Slice.Tidal.Projector
open Quantum
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {k : Vec ℝ} {A B : Tensor ℝ}


def D (k : Vec ℝ) : Tensor ℝ :=
  fun i j => sq k * delta i j - k i * k j

def quartic (k : Vec ℝ) (i j : I) : Tensor ℝ :=
  fun m n => (D k i m * D k j n + D k i n * D k j m - D k i j * D k m n) / 2

def cubic (k : Vec ℝ) (i j : I) : Tensor ℝ :=
  fun m n => (J k i m * D k j n + J k i n * D k j m - J k i j * D k m n) / 2

theorem D_eq (k : Vec ℝ) (i j : I) : D k i j = sq k * P k i j := by
  by_cases hk : k = 0
  · simp [D,sq,hk]
  rw [D,P,mul_sub,mul_div_cancel₀ _ (sq_pos hk).ne']

theorem J_P (k : Vec ℝ) (i m : I) : ∑ a, J k i a * P k a m = J k i m := by
  have e := J_radial k i
  simp only [mul_comm (J k i _) (k _)] at e
  simp only [P_sym k _ m,mul_comm (J k i _) (P k m _)]
  rw [P_apply,e,mul_zero,sub_zero]

theorem curlPi_formula (k : Vec ℝ) (i j m n : I) :
    curlPi k i j m n =
      (J k i m * P k j n + J k i n * P k j m - J k i j * P k m n) / 2 := by
  simp only [curlPi,piTT,mul_div_assoc',mul_sub,mul_add,← mul_assoc,← Finset.sum_div,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,J_P]

theorem quartic_eq (k : Vec ℝ) (i j m n : I) :
    sq k ^ 2 * piTT k i j m n = quartic k i j m n := by
  simp only [piTT,quartic,D_eq]
  ring

theorem cubic_eq (k : Vec ℝ) (i j m n : I) :
    sq k * curlPi k i j m n = cubic k i j m n := by
  simp only [curlPi_formula,cubic,D_eq]
  ring

theorem sq_scale (c : ℝ) (k : Vec ℝ) : sq (c • k) = c ^ 2 * sq k := by
  simp only [sq,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

theorem D_scale (c : ℝ) (k : Vec ℝ) (i j : I) : D (c • k) i j = c ^ 2 * D k i j := by
  simp only [D,sq_scale,Pi.smul_apply,smul_eq_mul]
  ring

theorem J_scale (c : ℝ) (k : Vec ℝ) (i j : I) : J (c • k) i j = c * J k i j := by
  fin_cases i <;> fin_cases j <;> simp [J]

theorem quartic_scale (c : ℝ) (k : Vec ℝ) (i j m n : I) :
    quartic (c • k) i j m n = c ^ 4 * quartic k i j m n := by
  simp only [quartic,D_scale]
  ring

theorem cubic_scale (c : ℝ) (k : Vec ℝ) (i j m n : I) :
    cubic (c • k) i j m n = c ^ 3 * cubic k i j m n := by
  simp only [cubic,J_scale,D_scale]
  ring

@[simp] theorem quartic_zero (i j m n : I) : quartic 0 i j m n = 0 := by
  simp [← quartic_eq,sq]

@[simp] theorem cubic_zero (i j m n : I) : cubic 0 i j m n = 0 := by
  simp [← cubic_eq,sq]

theorem quartic_sym (k : Vec ℝ) (i j m n : I) :
    quartic k i j m n = quartic k m n i j := by
  rw [← quartic_eq,← quartic_eq,piTT_sym]

theorem cubic_skew (k : Vec ℝ) (i j m n : I) :
    cubic k i j m n = -cubic k m n i j := by
  rw [← cubic_eq,← cubic_eq,curlPi_skew,mul_neg]

#print axioms quartic_eq
#print axioms cubic_eq
#print axioms quartic_scale
#print axioms cubic_scale
#print axioms quartic_zero
#print axioms cubic_zero
end ADM.Slice.Tidal.Projector
