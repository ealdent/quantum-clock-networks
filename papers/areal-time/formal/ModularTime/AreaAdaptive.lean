import ModularTime.AreaJoint
import ModularTime.AreaFluctuation

/-! Adaptive access to previously unused independent doublets.
Use the underlying real Hilbert space of a purified protocol. Orthogonal
flags record the classical choice of the next address. The distance update
is the tensor product identity for appending a pair of vectors with positive
real inner product √F. This interface assumes the dilation and the update.
The count cap only has to hold in expectation under the two preparations. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset
open scoped InnerProductSpace

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def visits (k : ℕ) (a : ℕ → ι → H) (j : ι) := ∑ i ∈ range k, ‖a i j‖^2

structure Protocol (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : ι → ℝ) (m T : ℝ) where
  steps : ℕ
  left : ℕ → ι → H
  right : ℕ → ι → H
  cap₀ : visits steps left ∈ feasible m T
  cap₁ : visits steps right ∈ feasible m T
  distSq : ℕ → ℝ
  initial : distSq 0 = 0
  update : ∀ i < steps, distSq (i+1) - distSq i =
    ∑ j, 2*(1-√(F j))*⟪left i j,right i j⟫_ℝ
  out₀ : H
  out₁ : H
  unit₀ : ‖out₀‖ = 1
  unit₁ : ‖out₁‖ = 1
  final : distSq steps = ‖out₀-out₁‖^2

namespace Protocol
variable {F : ι → ℝ} {m T x y : ℝ} (P : Protocol H F m T)

theorem query (a b : H) {f : ℝ} (hf : f ∈ Set.Icc (0:ℝ) 1) :
    2*(1-√f)*⟪a,b⟫_ℝ ≤ ‖a‖^2*(1-f)+‖b‖^2*(1-f) := by
  have hs : √f ≤ 1 := by simpa using Real.sqrt_le_sqrt hf.2
  have ht := Real.le_sqrt_of_sq_le (show f^2 ≤ f by nlinarith only [hf.1,hf.2])
  have hi : 2*⟪a,b⟫_ℝ ≤ ‖a‖^2+‖b‖^2 := by
    have h := sq_nonneg ‖a-b‖
    rw [norm_sub_sq_real] at h
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hs),
    mul_le_mul_of_nonneg_right ht (add_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖))]

theorem close (hf : ∀ j, F j ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ t ∈ feasible m T, (∑ j, t j*(1-F j)) ≤ 1/256) :
    ‖P.out₀-P.out₁‖ ≤ 1/8 := by
  have hcost : P.distSq P.steps ≤ 1/128 := by
    calc
      _ = ∑ i ∈ range P.steps, (P.distSq (i+1) - P.distSq i) := by
        rw [sum_range_sub,P.initial,sub_zero]
      _ ≤ ∑ i ∈ range P.steps, ∑ j,
          (‖P.left i j‖^2*(1-F j)+‖P.right i j‖^2*(1-F j)) := by
        apply sum_le_sum
        intro i hi
        rw [P.update i (mem_range.mp hi)]
        exact sum_le_sum (fun j _ => query _ _ (hf j))
      _ = (∑ j, visits P.steps P.left j*(1-F j)) +
          (∑ j, visits P.steps P.right j*(1-F j)) := by
        rw [sum_comm]
        simp_rw [sum_add_distrib,visits,sum_mul]
      _ ≤ _ := by linarith only [hc _ P.cap₀,hc _ P.cap₁]
  rw [P.final] at hcost
  nlinarith only [hcost]

/-- A binary decision, represented by the expectation of a contraction
with readout values ±1. This also covers randomization of a clipped estimate. -/
def test (A : H →ₗ[ℝ] H) (v : H) := (1 + ⟪v,A v⟫_ℝ)/2

theorem test_gap (A : H →ₗ[ℝ] H) (ha : ∀ v, ‖A v‖ ≤ ‖v‖) :
    |test A P.out₀ - test A P.out₁| ≤ ‖P.out₀-P.out₁‖ := by
  have hu := (abs_real_inner_le_norm (P.out₀-P.out₁) (A P.out₀)).trans
    (mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _))
  have hv := (abs_real_inner_le_norm P.out₁ (A (P.out₀-P.out₁))).trans
    (mul_le_mul_of_nonneg_left (ha _) (norm_nonneg _))
  rw [P.unit₀,mul_one,inner_sub_left] at hu
  rw [P.unit₁,one_mul,map_sub,inner_sub_right] at hv
  unfold test
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hu).1,(abs_le.mp hv).1],
    by linarith only [(abs_le.mp hu).2,(abs_le.mp hv).2]⟩

/-- The event "report the larger label" can be obtained by randomizing
linearly between the two labels. The two risk inputs are bounds on mean
absolute errors, hence may also be RMS errors. -/
theorem risk (hf : ∀ j, F j ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ t ∈ feasible m T, (∑ j, t j*(1-F j)) ≤ 1/256)
    (A : H →ₗ[ℝ] H) (ha : ∀ v, ‖A v‖ ≤ ‖v‖)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hx : δ*test A P.out₀ ≤ x) (hy : δ*(1-test A P.out₁) ≤ y) :
    7*δ/16 ≤ max x y := by
  have g := (abs_le.mp ((P.test_gap A ha).trans (P.close hf hc))).1
  linarith only [hx,hy,mul_le_mul_of_nonneg_left g hd,le_max_left x y,le_max_right x y]

end Protocol
end ModularTime.Gowdy.Design
