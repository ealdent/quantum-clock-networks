import Frontiers.path_capacity.extensions.QubitSphere

/-! Averaging two independent labels with replacement. The mean here
uses squared root fidelities F, including the diagonal i=j. -/
namespace PathQubit
open Real Matrix SignalInfo SignalRead Finset
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section

variable {n : ℕ} (R : Ensemble n (Fin 2)) {p : Fin n → ℝ}

def pairs (p : Fin n → ℝ) (f : Fin n → Fin n → ℝ) :=
  ∑ i, p i * ∑ j, p j * f i j

def meanFidelity (p : Fin n → ℝ) :=
  pairs p fun i j => root (R.state i) (R.state j) ^ 2

def averageHeight (p : Fin n → ℝ) := ∑ i, p i * height (R.state i)

theorem compare {f g : Fin n → Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (h : ∀ i j, f i j ≤ g i j) : pairs p f ≤ pairs p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (hp j).le) (hp i).le

theorem tensor (p u v : Fin n → ℝ) :
    pairs p (fun i j => u i * v j) = (∑ i, p i * u i) * ∑ j, p j * v j := by
  rw [pairs,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem affine (sp : ∑ i, p i = 1) (f : Fin n → Fin n → ℝ) :
    pairs p (fun i j => 2 * f i j - 1) = 2 * pairs p f - 1 := by
  have u (w : Fin n → ℝ) : (∑ i, p i * (2 * w i - 1)) = 2 * (∑ i, p i * w i) - 1 := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,sp,Finset.mul_sum]
    exact congrArg (· - (1:ℝ)) (sum_congr rfl fun _ _ => by ring)
  simp only [pairs,u]

theorem trace_mix (sp : ∑ i, p i = 1) : (R.mix p).trace = 1 := by
  simp only [Ensemble.mix,trace_sum,trace_smul,R.tr,smul_eq_mul,mul_one,
    ← Complex.ofReal_sum,sp,Complex.ofReal_one]

theorem linear (p : Fin n → ℝ) :
    (R.mix p * R.mix p).trace.re = pairs p (fun i j => (R.state i * R.state j).trace.re) := by
  unfold Ensemble.mix
  rw [Matrix.sum_mul]
  simp only [Matrix.smul_mul,Matrix.mul_smul,
    trace_sum,trace_smul,smul_eq_mul,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,pairs,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun _ _ => by ring

theorem mean_cosine (sp : ∑ i, p i = 1) :
    pairs p (fun i j => cos (2 * PathCode.angle R i j)) = 2 * meanFidelity R p - 1 := by
  simp only [meanFidelity,Real.cos_two_mul,PathCode.cosine_angle,affine sp]

theorem spread (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) :
    height (R.mix p)^2 = 2 * (1 - meanFidelity R p) + averageHeight R p ^ 2 := by
  have t := purity (R.mix_pos hp) (trace_mix R sp)
  rw [linear] at t
  have e := mean_cosine R sp
  have u : pairs p (fun i j => cos (2 * PathCode.angle R i j)) =
      pairs p (fun i j => 2 * (R.state i * R.state j).trace.re - 1) +
      pairs p (fun i j => height (R.state i) * height (R.state j)) := by
    simp only [pairs,doubled,lift_inner (R.ps _) (R.ps _) (R.tr _) (R.tr _),
      mul_add,Finset.sum_add_distrib]
  rw [e,affine sp,tensor] at u
  unfold averageHeight
  linarith

end
end PathQubit
