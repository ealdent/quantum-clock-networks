import Mathlib.Analysis.InnerProductSpace.Symmetric

/- P is the orthogonal projection on the physical vectors and Q is the
   projection on one dial reading. All vectors of the form P x are
   physical. The statements compare three ways to say that the reading
   tells nothing about which physical vector is present. -/
namespace DialCode
open scoped InnerProductSpace
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The compressed reading is a number times P exactly when conditioning
    on the reading multiplies every inner product of physical vectors by
    that number. -/
theorem inner_form (P Q : E →ₗ[𝕜] E) (sp : P.IsSymmetric) (sq : Q.IsSymmetric)
    (pp : ∀ x, P (P x) = P x) (qq : ∀ x, Q (Q x) = Q x) (c : 𝕜) :
    (∀ x, P (Q (P x)) = c • P x) ↔
      ∀ x y, ⟪Q (P x), Q (P y)⟫_𝕜 = c * ⟪P x, P y⟫_𝕜 := by
  constructor
  · intro code x y
    calc ⟪Q (P x), Q (P y)⟫_𝕜 = ⟪P x, Q (Q (P y))⟫_𝕜 := sq _ _
      _ = ⟪P (P x), Q (P y)⟫_𝕜 := by rw [qq, pp]
      _ = ⟪P x, P (Q (P y))⟫_𝕜 := sp _ _
      _ = c * ⟪P x, P y⟫_𝕜 := by rw [code, inner_smul_right]
  · intro gram x
    apply ext_inner_left 𝕜
    intro z
    calc ⟪z, P (Q (P x))⟫_𝕜 = ⟪P z, Q (P x)⟫_𝕜 := (sp z _).symm
      _ = ⟪P z, Q (Q (P x))⟫_𝕜 := by rw [qq]
      _ = ⟪Q (P z), Q (P x)⟫_𝕜 := (sq _ _).symm
      _ = c * ⟪P z, P x⟫_𝕜 := gram z x
      _ = c * ⟪z, P (P x)⟫_𝕜 := by rw [sp]
      _ = ⟪z, c • P x⟫_𝕜 := by rw [pp, inner_smul_right]

/-- **No information.** The same condition holds exactly when the weight
    of the reading is the same fraction of every physical vector. -/
theorem weight_form (P Q : E →ₗ[𝕜] E) (sp : P.IsSymmetric) (sq : Q.IsSymmetric)
    (pp : ∀ x, P (P x) = P x) (qq : ∀ x, Q (Q x) = Q x) (c : ℝ) :
    (∀ x, P (Q (P x)) = (c : 𝕜) • P x) ↔ ∀ x, ‖Q (P x)‖ ^ 2 = c * ‖P x‖ ^ 2 := by
  constructor
  · intro code x
    have e := (inner_form P Q sp sq pp qq (c : 𝕜)).mp code x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e
    exact_mod_cast e
  · intro w
    let T : E →ₗ[𝕜] E := P ∘ₗ Q ∘ₗ P - (c : 𝕜) • P
    have sym : T.IsSymmetric := by
      intro x y
      simp only [T, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
      rw [sp (Q (P x)) y, sq (P x) (P y), ← sp x (Q (P y)), sp x y]
    have zero : ∀ x, ⟪T x, x⟫_𝕜 = 0 := by
      intro x
      simp only [T, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        inner_sub_left, inner_smul_left, RCLike.conj_ofReal]
      have a : ⟪P (Q (P x)), x⟫_𝕜 = ((‖Q (P x)‖ ^ 2 : ℝ) : 𝕜) := by
        rw [sp, ← qq (P x), sq, qq, inner_self_eq_norm_sq_to_K]; norm_cast
      have b : ⟪P x, x⟫_𝕜 = ((‖P x‖ ^ 2 : ℝ) : 𝕜) := by
        rw [← pp x, sp, pp, inner_self_eq_norm_sq_to_K]; norm_cast
      rw [a, b, w x]
      push_cast
      ring
    have T0 : T = 0 := sym.inner_map_self_eq_zero.mp zero
    intro x
    have := LinearMap.congr_fun T0 x
    simpa [T, sub_eq_zero] using this

/-- **Equal weights.** If a complete dial gives one physical vector the
    same weight at every reading, that weight is the reciprocal of the
    number of readings. -/
theorem uniform {κ : Type*} [Fintype κ] (Q : κ → E →ₗ[𝕜] E) (x : E)
    (res : ∑ k, ‖Q k x‖ ^ 2 = ‖x‖ ^ 2) (same : ∀ k l, ‖Q k x‖ = ‖Q l x‖) (k : κ) :
    (Fintype.card κ : ℝ) * ‖Q k x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← res, Finset.sum_congr rfl (fun l _ => by rw [same l k]), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- **Unitary relations need a neutral dial.** On a complete dial the
    conditional vectors of every physical vector have equal length at all
    readings exactly when every compressed reading is the physical
    projection divided by the number of readings. -/
theorem equal_length_iff {κ : Type*} [Fintype κ] [Nonempty κ] (P : E →ₗ[𝕜] E)
    (Q : κ → E →ₗ[𝕜] E) (sp : P.IsSymmetric) (sq : ∀ k, (Q k).IsSymmetric)
    (pp : ∀ x, P (P x) = P x) (qq : ∀ k x, Q k (Q k x) = Q k x)
    (res : ∀ x, ∑ k, ‖Q k x‖ ^ 2 = ‖x‖ ^ 2) :
    (∀ x k l, ‖Q k (P x)‖ = ‖Q l (P x)‖) ↔
      ∀ k x, P (Q k (P x)) = (((Fintype.card κ : ℝ)⁻¹ : ℝ) : 𝕜) • P x := by
  have card : (Fintype.card κ : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro same k
    apply (weight_form P (Q k) sp (sq k) pp (qq k) _).mpr
    intro x
    have u := uniform Q (P x) (res (P x)) (same x) k
    rw [← u, ← mul_assoc, inv_mul_cancel₀ card, one_mul]
  · intro code x k l
    have a := (weight_form P (Q k) sp (sq k) pp (qq k) _).mp (code k) x
    have b := (weight_form P (Q l) sp (sq l) pp (qq l) _).mp (code l) x
    have e : ‖Q k (P x)‖ ^ 2 = ‖Q l (P x)‖ ^ 2 := by rw [a, b]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

#print axioms inner_form
#print axioms weight_form
#print axioms uniform
#print axioms equal_length_iff
end DialCode
