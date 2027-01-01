import SliceWeylExchangeConjugate
import SliceWeylExchangeSeries

/-! # Exact exchange of bounded realizations from a common invariant core -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Pulse.Exchange
open scoped InnerProductSpace ComplexConjugate Topology
open Filter Set
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 2900
set_option maxHeartbeats 1000000

variable {D : Type*} [AddCommGroup D] [Module ℂ D]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {A B : Module.End ℂ D}
  {z w d : ℂ} {T T' U : E →L[ℂ] E}


theorem matrix_element (hd : DenseRange j) (hA : Sym j A)
    (hc : A * B - B * A = d • (1 : Module.End ℂ D))
    (ht : Series j A z T) (ht' : Series j A (conj z) T') (hu : Series j B w U)
    (x y : D) :
    ⟪j x,T (U (j y))⟫_ℂ = Complex.exp (z*w*d) * ⟪j x,U (T (j y))⟫_ℂ := by
  rw [ht.transpose hd hA ht',mul_assoc z]
  refine (ht'.left x (U (j y))).unique
    ((shifted ht ((innerSL ℂ (j x)).comp U) y (w*d)).congr_fun fun n => ?_)
  rw [ContinuousLinearMap.comp_apply,innerSL_apply,conjugate_pow hA hc hu]

/-- Central exchange needs a strong exponential on the core in both
directions for A, and only the stated direction for B. -/
theorem ordered (hd : DenseRange j) (hA : Sym j A)
    (hc : A * B - B * A = d • (1 : Module.End ℂ D))
    (ht : Series j A z T) (ht' : Series j A (conj z) T') (hu : Series j B w U) :
    T * U = Complex.exp (z*w*d) • (U * T) := by
  apply ContinuousLinearMap.ext
  have he : (fun v : E => T (U v)) = (fun v : E => Complex.exp (z*w*d) • U (T v)) := by
    apply hd.equalizer (T.continuous.comp U.continuous)
      (continuous_const.smul (U.continuous.comp T.continuous))
    funext y
    apply ext_inner_left ℂ
    have hxy : (fun u => ⟪u,T (U (j y))⟫_ℂ) =
        (fun u => ⟪u,Complex.exp (z*w*d) • U (T (j y))⟫_ℂ) := by
      apply hd.equalizer (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const)
      funext x
      simpa only [Function.comp_apply,inner_smul_right] using
        matrix_element hd hA hc ht ht' hu x y
    exact congrFun hxy
  exact congrFun he

#print axioms matrix_element
#print axioms ordered
end ADM.Slice.Tidal.Fock.Pulse.Exchange
