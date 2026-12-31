import SliceWeylProjectorPolynomial

/-! # Explicit coefficient arrays for the spatial derivative monomials -/
noncomputable section
namespace ADM.Slice.Tidal.Projector
open Quantum
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1500000
variable {k : Vec ℝ} {A B : Tensor ℝ}


def Dcoeff (i j a b : I) : ℝ :=
  delta i j * delta a b - delta i a * delta j b

def Jcoeff (i j a : I) : ℝ := J (delta a) i j

def quarticCoeff (i j m n a b c d : I) : ℝ :=
  (Dcoeff i m a b * Dcoeff j n c d + Dcoeff i n a b * Dcoeff j m c d -
    Dcoeff i j a b * Dcoeff m n c d) / 2

def cubicCoeff (i j m n a b c : I) : ℝ :=
  (Jcoeff i m a * Dcoeff j n b c + Jcoeff i n a * Dcoeff j m b c -
    Jcoeff i j a * Dcoeff m n b c) / 2

theorem D_expand (k : Vec ℝ) (i j : I) :
    D k i j = ∑ a, ∑ b, Dcoeff i j a b * k a * k b := by
  have h (a b : I) :
      Dcoeff i j a b * k a * k b = delta i j * (delta a b * (k a * k b)) -
        (delta i a * k a) * (delta j b * k b) := by unfold Dcoeff; ring
  simp only [h,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,D]
  simp [delta,sq,pow_two,mul_comm]

theorem J_expand (k : Vec ℝ) (i j : I) :
    J k i j = ∑ a, Jcoeff i j a * k a := by
  fin_cases i <;> fin_cases j <;> simp [Jcoeff,J,delta]

private theorem DD_expand (k : Vec ℝ) (i j m n : I) :
    D k i j * D k m n =
      ∑ a, ∑ b, ∑ c, ∑ d, Dcoeff i j a b * Dcoeff m n c d * k a * k b * k c * k d := by
  rw [D_expand,D_expand]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

private theorem JD_expand (k : Vec ℝ) (i j m n : I) :
    J k i j * D k m n =
      ∑ a, ∑ b, ∑ c, Jcoeff i j a * Dcoeff m n b c * k a * k b * k c := by
  rw [J_expand,D_expand]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  ring

theorem quartic_expand (k : Vec ℝ) (i j m n : I) :
    quartic k i j m n =
      ∑ a, ∑ b, ∑ c, ∑ d, quarticCoeff i j m n a b c d * k a * k b * k c * k d := by
  simp only [quartic,DD_expand,quarticCoeff,div_mul_eq_mul_div,← Finset.sum_div,
    add_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem cubic_expand (k : Vec ℝ) (i j m n : I) :
    cubic k i j m n =
      ∑ a, ∑ b, ∑ c, cubicCoeff i j m n a b c * k a * k b * k c := by
  simp only [cubic,JD_expand,cubicCoeff,div_mul_eq_mul_div,← Finset.sum_div,
    add_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]

#print axioms D_expand
#print axioms J_expand
#print axioms quartic_expand
#print axioms cubic_expand
end ADM.Slice.Tidal.Projector
