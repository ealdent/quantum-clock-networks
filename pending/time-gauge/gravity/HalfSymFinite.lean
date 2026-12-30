import HalfSymPair
import Mathlib.LinearAlgebra.Trace

/-!
# Finite cutoffs cannot satisfy the nested identity

The normalized trace of the residual is independent of the cutoff
dimension. This test does not assume symmetry or a preferred vector.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

namespace Pair
variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] {k : ℝ}

theorem Central.intertwine {A V : Module.End ℂ E} {T U : Module.End ℂ F}
    (h : Central A V k) {J : E →ₗ[ℂ] F} (hj : Function.Surjective J)
    (hA : ∀ p, J (A p) = T (J p)) (hV : ∀ p, J (V p) = U (J p)) : Central T U k := by
  intro x
  obtain ⟨p,rfl⟩ := hj x
  have e := congrArg J (h p)
  simpa only [comm_apply,map_sub,hA,hV,map_smul] using e

variable [FiniteDimensional ℂ E] [Nontrivial E]

theorem trace_defect (A V : Module.End ℂ E) (k : ℝ) :
    LinearMap.trace ℂ E (comm (comm A V) (comm (comm A V) V) -
      (k:ℂ) • (1 : Module.End ℂ E)) / (Module.finrank ℂ E : ℂ) = -(k:ℂ) := by
  have h : (Module.finrank ℂ E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [map_sub,map_smul,smul_eq_mul,LinearMap.trace_one,comm,map_sub,
    LinearMap.trace_mul_comm,sub_self,zero_sub,← neg_mul,mul_div_cancel_right₀ _ h]

theorem no_finite {A V : Module.End ℂ E} (hk : k ≠ 0) : ¬ Central A V k := by
  intro h
  have e : comm (comm A V) (comm (comm A V) V) = (k:ℂ) • (1 : Module.End ℂ E) :=
    LinearMap.ext h
  have t := trace_defect A V k
  rw [e,sub_self,map_zero,zero_div,eq_neg_iff_add_eq_zero,zero_add] at t
  exact Complex.ofReal_ne_zero.mpr hk t

end Pair

theorem no_finite_quotient {W : Submodule ℂ Wave} {u : Interaction} {Λ : ℝ} {N : R}
    (hN : N ≠ 0) (a : ∀ p ∈ W, halfH u Λ N p ∈ W) (v : ∀ p ∈ W, mult metric.v p ∈ W)
    {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    {J : W →ₗ[ℂ] E} {A V : Module.End ℂ E}
    (hA : ∀ p : W, J ⟨_,a p.val p.property⟩ = A (J p))
    (hV : ∀ p : W, J ⟨_,v p.val p.property⟩ = V (J p)) : ¬ Function.Surjective J := by
  intro hj
  exact Pair.no_finite (coef_pos hN).ne' ((central_on a v).intertwine hj hA hV)

#print axioms Pair.Central.intertwine
#print axioms Pair.trace_defect
#print axioms Pair.no_finite
#print axioms no_finite_quotient
end ADM.Quantum.Half
