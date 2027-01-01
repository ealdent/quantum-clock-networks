import SliceWeakIntegralBase

/-! # Weak integrals against dual tests and bounded operators -/
noncomputable section
namespace ADM.Slice
open Filter Set MeasureTheory Pair
open scoped Topology Pointwise
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000
open scoped InnerProductSpace
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : α → Op E} {a : α → ℝ} {H : β → Op E} {b : β → ℝ}

namespace WeakDensity
variable [CompleteSpace E]

theorem mean_eq (h : WeakDensity μ F a) (hi : Integrable F μ) :
    h.mean = ∫ x, F x ∂μ := by
  ext v
  exact (ContinuousLinearMap.apply ℂ E v).integral_comp_comm hi

theorem left (h : WeakDensity μ F a) (B : Op E) (v : E) :
    (B * h.mean) v = ∫ x, B (F x v) ∂μ :=
  (B.integral_comp_comm (h.vector v)).symm

theorem right (h : WeakDensity μ F a) (B : Op E) (v : E) :
    (h.mean * B) v = ∫ x, F x (B v) ∂μ := rfl

theorem commutator (h : WeakDensity μ F a) (B : Op E) (v : E) :
    (h.mean * B - B * h.mean) v = ∫ x, (F x * B - B * F x) v ∂μ := by
  simp only [ContinuousLinearMap.sub_apply,h.right,h.left,ContinuousLinearMap.mul_apply]
  exact (integral_sub (h.vector _) (B.integrable_comp (h.vector v))).symm

theorem dual (h : WeakDensity μ F a) (ℓ : E →L[ℂ] ℂ) (v : E) :
    ℓ (h.mean v) = ∫ x, ℓ (F x v) ∂μ :=
  (ℓ.integral_comp_comm (h.vector v)).symm

theorem commute (h : WeakDensity μ F a) {B : Op E}
    (hc : ∀ᵐ x ∂μ, Commute (F x) B) : Commute h.mean B := by
  change h.mean * B = _
  ext v
  rw [h.right,h.left]
  exact integral_congr_ae (hc.mono fun x hx => DFunLike.congr_fun hx.eq v)

theorem eq_of_ae (h : WeakDensity μ F a) {T : α → Op E} {d : α → ℝ}
    (k : WeakDensity μ T d) (e : ∀ v, ∀ᵐ x ∂μ, F x v = T x v) : h.mean = k.mean := by
  ext v
  exact integral_congr_ae (e v)

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {F T : α → Op E}

theorem inner_mean (h : WeakDensity μ F a) (u v : E) :
    ⟪u,h.mean v⟫_ℂ = ∫ x, ⟪u,F x v⟫_ℂ ∂μ :=
  h.dual (innerSL ℂ u) v

theorem mean_adjoint (h : WeakDensity μ F a) {d : α → ℝ} (k : WeakDensity μ T d)
    (ht : ∀ᵐ x ∂μ, T x = ContinuousLinearMap.adjoint (F x)) :
    k.mean = ContinuousLinearMap.adjoint h.mean := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [k.inner_mean,ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,h.inner_mean,
    ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [ht] with x hx
  rw [hx,ContinuousLinearMap.adjoint_inner_right,inner_conj_symm]

theorem mean_selfAdjoint (h : WeakDensity μ F a)
    (hs : ∀ᵐ x ∂μ, IsSelfAdjoint (F x)) : IsSelfAdjoint h.mean :=
  (h.mean_adjoint h (hs.mono fun _ hx => Eq.symm hx)).symm
end Hilbert

#print axioms mean_eq
#print axioms commutator
#print axioms inner_mean
#print axioms mean_adjoint
#print axioms mean_selfAdjoint
end WeakDensity
end ADM.Slice
