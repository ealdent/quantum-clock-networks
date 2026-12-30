import HalfSymPair
import ShiftSymmetry

/-!
# Quantitative uncertainty on an invariant test space

The realization in a complex inner product space may have a kernel.
No boundedness or self-adjoint extension is required.
-/
noncomputable section
namespace ADM.Quantum.Half
open TorusSpace Wheeler HJ FieldTest
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 860000

namespace Pair
variable {E K : Type} [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {J : E →ₗ[ℂ] K} {A V : Module.End ℂ E} {k : ℝ}

theorem skew (hA : formSymmetric J A) (hV : formSymmetric J V) (x y : E) :
    ⟪J x,J (comm A V y)⟫_ℂ = -⟪J (comm A V x),J y⟫_ℂ := by
  rw [comm_apply,comm_apply,map_sub,map_sub,inner_sub_right,inner_sub_left,
    ← hA x (V y),← hV x (A y),hA (V x) y,hV (A x) y]
  abel

theorem contact_sym (hA : formSymmetric J A) (hV : formSymmetric J V) :
    formSymmetric J (comm (comm A V) V) := by
  intro x y
  rw [comm_apply (comm A V) V,comm_apply (comm A V) V,map_sub,map_sub,
    inner_sub_right,inner_sub_left,skew hA hV x (V y),← hV x (comm A V y),
    hV (comm A V x) y,skew hA hV (V x) y]
  abel

theorem covariance (e : Central A V k)
    (hA : formSymmetric J A) (hV : formSymmetric J V) (x : E) :
    let P := comm A V
    let Y := comm P V
    (k:ℂ) * ⟪J x,J x⟫_ℂ = -⟪J (P x),J (Y x)⟫_ℂ - ⟪J (Y x),J (P x)⟫_ℂ := by
  let P := comm A V
  let Y := comm P V
  have h := congrArg (fun z => ⟪J x,J z⟫_ℂ) (e x)
  change ⟪J x,J (P (Y x) - Y (P x))⟫_ℂ = ⟪J x,J ((k:ℂ) • x)⟫_ℂ at h
  rw [map_sub,inner_sub_right,skew hA hV x (Y x),← contact_sym hA hV x (P x),
    map_smul,inner_smul_right] at h
  exact h.symm

/-- A normalized sequence with vanishing commutator residual must have
unbounded spread of the induced half-density multiplier. -/
theorem uncertainty (e : Central A V k)
    (hA : formSymmetric J A) (hV : formSymmetric J V) (x : E) (a b : ℝ) :
    let P := comm A V
    let Y := comm P V
    |k| * ‖J x‖^2 ≤
      2 * ‖J (P x) - (Complex.I*a) • J x‖ * ‖J (Y x) - (b:ℂ) • J x‖ := by
  let P := comm A V
  let Y := comm P V
  let p := J (P x) - (Complex.I*a) • J x
  let q := J (Y x) - (b:ℂ) • J x
  have h : (k:ℂ) * ⟪J x,J x⟫_ℂ = -⟪p,q⟫_ℂ - ⟪q,p⟫_ℂ := by
    rw [covariance e hA hV x]
    unfold p q
    simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      map_mul,Complex.conj_ofReal,Complex.conj_I]
    have s : ⟪J x,J (P x)⟫_ℂ = -⟪J (P x),J x⟫_ℂ := skew hA hV x x
    have t : ⟪J (Y x),J x⟫_ℂ = ⟪J x,J (Y x)⟫_ℂ := contact_sym hA hV x x
    rw [s,t]
    ring
  have u := (congrArg norm h).le.trans (norm_sub_le _ _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),norm_neg] at u
  refine u.trans ?_
  calc
    _ ≤ ‖p‖ * ‖q‖ + ‖q‖ * ‖p‖ := add_le_add (norm_inner_le_norm p q) (norm_inner_le_norm q p)
    _ = 2 * ‖p‖ * ‖q‖ := by ring

/-- Even an eigenvector after passage to the image of J is null. -/
theorem eigen_null (e : Central A V k) (hk : k ≠ 0)
    (hA : formSymmetric J A) (hV : formSymmetric J V) {x : E} {s : ℂ}
    (he : J (comm A V x) = s • J x) : J x = 0 := by
  by_contra hx
  have nx : ⟪J x,J x⟫_ℂ ≠ 0 := mt inner_self_eq_zero.mp hx
  have hs := skew hA hV x x
  rw [he,inner_smul_left,inner_smul_right,← neg_mul] at hs
  have hs' := mul_right_cancel₀ nx hs
  have h := covariance e hA hV x
  dsimp only at h
  rw [he,inner_smul_left,inner_smul_right,contact_sym hA hV x x] at h
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) nx
  rw [h]
  linear_combination -⟪J x,J (comm (comm A V) V x)⟫_ℂ * hs'

end Pair

variable {W : Submodule ℂ Wave} {u : Interaction} {Λ : ℝ} {N : R}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {J : W →ₗ[ℂ] K}

theorem seed_image_zero (hN : N ≠ 0) (hs : seed ∈ W)
    (a : ∀ p ∈ W, halfH u Λ N p ∈ W) (v : ∀ p ∈ W, mult metric.v p ∈ W)
    (hA : formSymmetric (V := ↥W) (K := K) J ((halfH u Λ N).restrict (p := W) a))
    (hV : formSymmetric (V := ↥W) (K := K) J ((mult metric.v).restrict (p := W) v)) :
    J ⟨seed,hs⟩ = 0 := by
  apply Pair.eigen_null (central_on a v) (coef_pos hN).ne' hA hV (s := 0)
  rw [zero_smul,← map_zero J]
  exact congrArg J (Subtype.ext (C_seed u Λ N))

#print axioms Pair.skew
#print axioms Pair.contact_sym
#print axioms Pair.covariance
#print axioms Pair.uncertainty
#print axioms Pair.eigen_null
#print axioms seed_image_zero
end ADM.Quantum.Half
