import SliceFrozen

/-! # A geometric POVM has the same outcome law throughout the interval -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open MeasureTheory Pair
open Quantum.TorusUnitary (Path)
attribute [local instance] Quantum.TorusUnitary.Path.realE

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {G : Pair.Field E} {g : ℝ → X → Block E} {A : Path E} {Y : Op E}
  {t h r s : ℝ}

open Finset
variable {ι : Type*} [Fintype ι] {P : ι → Op E} {x : E} {w : ℝ}

def born (x : E) : Op E →ₗ[ℝ] ℝ :=
  (Complex.reCLM.comp (((innerSL ℂ x).restrictScalars ℝ).comp
    ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ))).toLinearMap

omit [CompleteSpace E] in
theorem born_eq (x : E) (Y : Op E) : born x Y = (⟪x,Y x⟫_ℂ).re := rfl

theorem born_view (A : Path E) (h : ℝ) (x : E) (Y : Op E) (s : ℝ) :
    born (A.U h⁻¹ 0 s x) Y = born x (view A h Y s) := by
  rw [born_eq,born_eq,view,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← A.U_adjoint h⁻¹ 0 s,ContinuousLinearMap.adjoint_inner_right]

/-- Each effect may use its own geometry. The evolved state uses the same
input and the same propagator across the observation interval. -/
structure GeometricPOVM (A : Path E) (h : ℝ) (P : ι → Op E) (r t : ℝ) : Prop where
  herm : ∀ i, IsSelfAdjoint (P i)
  positive : ∀ i z, 0 ≤ born z (P i)
  total : ∑ i, P i = 1
  geometric : ∀ i, Geometric A h (P i) r t

theorem GeometricPOVM.normal (hp : GeometricPOVM A h P r t) (hx : ‖x‖ = 1) (s : ℝ) :
    ∑ i, born (A.U h⁻¹ 0 s x) (P i) = 1 := by
  rw [← map_sum,hp.total,show born (A.U h⁻¹ 0 s x) 1 = ‖A.U h⁻¹ 0 s x‖ ^ 2 from
    inner_self_eq_norm_sq (𝕜:=ℂ) _,A.U_norm,hx,one_pow]

theorem GeometricPOVM.indistinguishable (hp : GeometricPOVM A h P r t) (hh : 0 < h)
    (hs : s ∈ Set.uIcc r t) (hw : w ∈ Set.uIcc r t) (x : E) (i : ι) :
    born (A.U h⁻¹ 0 s x) (P i) = born (A.U h⁻¹ 0 w x) (P i) := by
  rw [born_view,born_view,(hp.geometric i).fixed hh (hp.herm i) hs hw]

def risk (A : Path E) (h : ℝ) (P : ι → Op E) (x : E) (d : ι → ℝ) (s p : ℝ) :=
  ∑ i, born (A.U h⁻¹ 0 s x) (P i) * (d i - p)^2

/-- Exact excess in the two-point Bayes risk above the squared half-gap. -/
theorem GeometricPOVM.excess (hp : GeometricPOVM A h P r t) (hh : 0 < h)
    (hx : ‖x‖ = 1) (d : ι → ℝ) (p q : ℝ) :
    (risk A h P x d r p + risk A h P x d t q)/2 =
      ((q-p)/2)^2 + risk A h P x d r ((p+q)/2) := by
  unfold risk
  rw [show ((q-p)/2)^2 = (∑ i, born (A.U h⁻¹ 0 r x) (P i)) * ((q-p)/2)^2 from
    by rw [hp.normal hx,one_mul],← sum_add_distrib,sum_div,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [hp.indistinguishable hh right_mem_uIcc left_mem_uIcc x i]
  ring
#print axioms born_eq
#print axioms born_view
#print axioms GeometricPOVM.normal
#print axioms GeometricPOVM.indistinguishable
#print axioms GeometricPOVM.excess

end ADM.Slice
