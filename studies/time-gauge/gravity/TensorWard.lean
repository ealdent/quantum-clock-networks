import TensorWardForm
import Mathlib.Analysis.Complex.Basic

/-!
# Spatially symmetric realizations kill every symmetric two-index label

Only symmetry between pairs of the indicated labels is used. Covariance
can hold after applying the realization map. No action on a Hilbert
completion is assumed and no normal operator is required.
-/
noncomputable section
namespace ADM.Quantum.TensorWard
open TorusSpace
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000

variable {V E : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (w : ℝ) (T : Fin 3 → Fin 3 → R → V)
  (D : (Fin 3 → R) → Module.End ℂ V) (J : V →ₗ[ℂ] E)

def response (X : Fin 3 → R) (i j : Fin 3) (f : R) : V :=
  T i j (chart.dir X f + w • (chart.div X * f)) +
    ∑ k, (T k j (f * chart.d k (X i)) + T i k (f * chart.d k (X j)))

variable (ha : ∀ i j f g, T i j (f+g) = T i j f + T i j g)
  (hc : ∀ i j (r : ℝ) f, T i j (r • f) = (r : ℂ) • T i j f)

include ha hc in
private def realKernel : Kernel := fun i j m n =>
  LinearMap.mk₂ ℝ (fun f g => (⟪J (T i j f),J (T m n g)⟫_ℂ).re)
    (by intros; simp only [ha,map_add,inner_add_left,Complex.add_re])
    (by intros; simp only [hc,map_smul,inner_smul_left,Complex.conj_ofReal,
      Complex.re_ofReal_mul,smul_eq_mul])
    (by intros; simp only [ha,map_add,inner_add_right,Complex.add_re])
    (by intros; simp only [hc,map_smul,inner_smul_right,Complex.re_ofReal_mul,smul_eq_mul])

variable (hs : ∀ i j f, T i j f = T j i f)
  (hd : ∀ X i j f m n g, ⟪J (D X (T i j f)),J (T m n g)⟫_ℂ =
    ⟪J (T i j f),J (D X (T m n g))⟫_ℂ)

include ha hc hd in
private theorem realWard
    (hr : ∀ X i j f, J (D X (T i j f)) = Complex.I • J (response w T X i j f)) :
    Ward w (realKernel T J ha hc) := by
  intro X i j f m n g
  have e := hd X i j f m n g
  rw [hr,hr,inner_smul_left,inner_smul_right,Complex.conj_I,
    neg_mul,neg_eq_iff_add_eq_zero,← mul_add] at e
  have h := congrArg Complex.re ((mul_eq_zero.mp e).resolve_left Complex.I_ne_zero)
  simp only [response,map_add,map_sum,inner_add_left,inner_add_right,
    sum_inner,inner_sum,Complex.add_re,Complex.re_sum] at h
  exact h

include ha hc hs hd in
/-- Even covariance only after applying J suffices. -/
theorem vanish_mod
    (hr : ∀ X i j f, J (D X (T i j f)) = Complex.I • J
      (T i j (chart.dir X f + w • (chart.div X * f)) +
        ∑ k, (T k j (f * chart.d k (X i)) + T i k (f * chart.d k (X j)))))
    (i j : Fin 3) (f : R) : J (T i j f) = 0 := by
  have h := realWard w T D J ha hc hd hr
  have s : ∀ i j m n f g, realKernel T J ha hc i j m n f g =
      realKernel T J ha hc j i m n f g := by
    intro a b c d x y
    change (⟪J (T a b x),J (T c d y)⟫_ℂ).re = (⟪J (T b a x),J (T c d y)⟫_ℂ).re
    rw [hs a b x]
  have e := h.zero s i j i j f f
  change RCLike.re ⟪J (T i j f),J (T i j f)⟫_ℂ = 0 at e
  rw [inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at e
  exact e

include ha hc hs hd in
/-- Exact covariance in the source wave space. -/
theorem vanish
    (hr : ∀ X i j f, D X (T i j f) = Complex.I •
      (T i j (chart.dir X f + w • (chart.div X * f)) +
        ∑ k, (T k j (f * chart.d k (X i)) + T i k (f * chart.d k (X j)))))
    (i j : Fin 3) (f : R) : J (T i j f) = 0 :=
  vanish_mod w T D J ha hc hs hd (by intro X a b x; rw [hr,map_smul]) i j f

#print axioms vanish_mod
#print axioms vanish
end ADM.Quantum.TensorWard
