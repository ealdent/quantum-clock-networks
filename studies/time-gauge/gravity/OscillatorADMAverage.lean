import OscillatorADMWeights

/-! # Positive finite linear averaging maps preserve bands and lapse caps -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Smoothing
open Set
open Classical


structure Average where
  map : R →ₗ[ℝ] R
  finite : Cyl map
  keeps : ∀ (f : R) {a b : ℝ}, (∀ x, eval x f ∈ Icc a b) → ∀ x, eval x (map f) ∈ Icc a b

namespace Cover
variable {s : Finset R} {δ : ℝ} (C : Cover s δ)

private def mean : R →ₗ[ℝ] R where
  toFun f := ∑ x ∈ C.centers, avg (C.kernel x * f) • C.partition x
  map_add' f g := by simp only [mul_add,map_add,add_smul,Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [mul_smul_comm,map_smul,smul_eq_mul,Finset.smul_sum,smul_smul]
    rfl

private theorem mean_apply (f : R) : C.mean f =
    ∑ x ∈ C.centers, avg (C.kernel x * f) • C.partition x := rfl

private theorem mean_finite : Cyl C.mean := by
  have a (t : Finset Point) :
      Cyl (fun f => ∑ x ∈ t, avg (C.kernel x * f) • C.partition x) := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .const 0
    | @insert x t hx ih =>
      simp only [Finset.sum_insert hx]
      exact .add (.step _ (.const _)) ih
  exact a C.centers

private theorem mean_bounds (f : R) {a b : ℝ} (h : ∀ x, eval x f ∈ Icc a b) (y : Point) :
    eval y (C.mean f) ∈ Icc a b := by
  have e (x : Point) := C.integral_bounds x f (fun z _ => h z)
  simp only [mean_apply,map_sum,map_smul,smul_eq_mul]
  constructor
  · conv_lhs => rw [←mul_one a,←C.part_unit y,Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (e x).1 (C.part_pos x y))
  · conv_rhs => rw [←mul_one b,←C.part_unit y,Finset.mul_sum]
    exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (e x).2 (C.part_pos x y))

def average : Average := ⟨C.mean,C.mean_finite,C.mean_bounds⟩

theorem close (f : R) (hf : f ∈ s) (y : Point) :
    |eval y (C.average.map f) - eval y f| ≤ 2*δ := by
  let e (x : Point) := avg (C.kernel x * f) - eval y f
  have identity : eval y (C.average.map f) - eval y f =
      ∑ x ∈ C.centers, e x * eval y (C.partition x) := by
    simp only [e,average,mean_apply,map_sum,map_smul,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,C.part_unit,mul_one]
  rw [identity]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  conv_rhs => rw [←mul_one (2*δ),←C.part_unit y,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul,abs_of_nonneg (C.part_pos x y)]
  by_cases hx : eval y (C.partition x) = 0
  · rw [hx,mul_zero,mul_zero]
  apply mul_le_mul_of_nonneg_right _ (C.part_pos x y)
  have a := C.integral_local x f hf
  have b := C.part_loc x y hx f hf
  unfold e
  rw [two_mul]
  apply (abs_sub_le _ (eval x f) _).trans
  rw [abs_sub_comm (eval x f)]
  exact add_le_add a b

#print axioms average
#print axioms close
end Cover

theorem finite_approx (s : Finset R) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Average, ∀ f ∈ s, ∀ x, |eval x (A.map f) - eval x f| ≤ ε := by
  obtain ⟨C⟩ := cover_exists s (show 0 < ε/2 by positivity)
  exact ⟨C.average,fun f hf x => (C.close f hf x).trans_eq (by ring)⟩

#print axioms finite_approx
end Smoothing
end ADM.Quantum.HalfFock.Oscillator.Approx
