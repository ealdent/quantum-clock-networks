import ShearWeakProbe
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Weak commutator obstruction on a single vector -/
noncomputable section
namespace ADM.Quantum.Shear.Weak
open MeasureTheory Filter
open scoped Topology InnerProductSpace
attribute [local instance] VolumeLaw.cylinders
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 225000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For a symmetric generator D and a real probe F, take d = Dψ and b = Fψ.
The inner product is linear in its second argument. -/
def comm (d b : E) : ℂ := Complex.I * (⟪d,b⟫_ℂ - ⟪b,d⟫_ℂ)

theorem comm_bound (d b : E) : ‖comm d b‖ ≤ 2 * ‖d‖ * ‖b‖ := by
  rw [comm,norm_mul,Complex.norm_I,one_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm d b)
    (norm_inner_le_norm b d)).trans ?_)
  exact le_of_eq (by ring)

theorem comm_sq (d b : E) {P : ℝ} (hp : ‖b‖^2 ≤ P) :
    ‖comm d b‖^2 ≤ 4*‖d‖^2 * P := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (comm_bound d b) 2
  rw [mul_pow,mul_pow,show (2:ℝ)^2 = 4 by norm_num] at h
  exact h.trans (mul_le_mul_of_nonneg_left hp (by positivity))

variable {μ : Measure Q} {K : Frequencies} {j : ℕ} {a : ℝ}

theorem weak_estimate (d b : E) (hp : ‖b‖^2 ≤ power μ K j a)
    (he : comm d b = (signal μ K j a : ℂ)) :
    (signal μ K j a)^2 ≤ 4*‖d‖^2 * power μ K j a := by
  have h := comm_sq d b hp
  rwa [he,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h

/-- The quantitative bound uses only a norm bound for a probe acting on
one state. Neither products of unbounded operators nor differentiable
unitary actions are required. -/
theorem weak_error (d b : E) (hp : ‖b‖^2 ≤ power μ K j a) {B : ℝ} (hd : ‖d‖ ≤ B) :
    |signal μ K j a| ≤ ‖(signal μ K j a : ℂ) - comm d b‖ +
      2*B*Real.sqrt (power μ K j a) := by
  have hb := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_sq (norm_nonneg _)] at hb
  have hc := (comm_bound d b).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2)) hb (norm_nonneg _)
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans hd)))
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add le_rfl hc)

variable [IsProbabilityMeasure μ]

theorem Typical.uniform_gap (h : Typical μ K) (B : ℝ) {ε : ℝ} (he : ε < |a|) :
    ∀ᶠ j in atTop, ∀ d b : E, ‖d‖ ≤ B → ‖b‖^2 ≤ power μ K j a →
      ε < ‖(signal μ K j a : ℂ) - comm d b‖ := by
  filter_upwards [h.margin B he] with j hj
  intro d b hd hp
  exact lt_of_add_lt_add_right (hj.trans_le (weak_error d b hp hd))

theorem Typical.no_weak (h : Typical μ K) (ha : a ≠ 0) (d : E) (b : ℕ → E)
    (hp : ∀ j, ‖b j‖^2 ≤ power μ K j a) :
    ¬ ∀ j, comm d (b j) = (signal μ K j a : ℂ) := by
  intro he
  obtain ⟨i,hi⟩ := (h.exceeds (4*‖d‖^2) ha).exists
  exact hi.not_ge (weak_estimate d (b i) (hp i) (he i))

/-- One fixed shear defeats every candidate for Dψ. The probe family may
even vary with that candidate. -/
theorem no_generator (μ : Measure Q) [IsProbabilityMeasure μ] :
    ∃ K : Frequencies, ∀ a : ℝ, a ≠ 0 → ¬ ∃ (d : E) (b : ℕ → E),
      (∀ j, ‖b j‖^2 ≤ power μ K j a) ∧
      (∀ j, comm d (b j) = (signal μ K j a : ℂ)) := by
  obtain ⟨K,h⟩ := exists_typical μ
  exact ⟨K,fun _ ha ⟨d,b,hp,he⟩ => h.no_weak ha d b hp he⟩

#print axioms comm_sq
#print axioms weak_estimate
#print axioms weak_error
#print axioms Typical.uniform_gap
#print axioms no_generator
end ADM.Quantum.Shear.Weak
