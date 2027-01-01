import GowdySpectrumDomain

/-!
# Resolvent of a diagonal unbounded operator

The inverse here acts boundedly on the *whole* Hilbert space. The graph
identity verifies both directions of inversion including domain membership.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*}


namespace Coordinates
variable (b : HilbertBasis ι ℂ E)

theorem bound {M : ℝ} (hM : 0 ≤ M) {x y : E}
    (h : ∀ i, ‖⟪b i,y⟫_ℂ‖ ≤ M * ‖⟪b i,x⟫_ℂ‖) : ‖y‖ ≤ M * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have he := (norm_sq b x).mul_left (M^2)
  rw [←(norm_sq b y).tsum_eq,←he.tsum_eq]
  exact (norm_sq b y).summable.tsum_le_tsum
    (fun i => by rw [←mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    he.summable

theorem bounded [CompleteSpace E] (m : ι → ℂ) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ i, ‖m i‖ ≤ M) :
    ∃ R : E →L[ℂ] E, (∀ x i, ⟪b i,R x⟫_ℂ = m i * ⟪b i,x⟫_ℂ) ∧ ‖R‖ ≤ M := by
  have he (x : E) : ∃ y : E, ∀ i, ⟪b i,y⟫_ℂ = m i * ⟪b i,x⟫_ℂ := by
    apply realize b
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_
      ((norm_sq b x).mul_left (M^2)).summable
    intro i
    rw [norm_mul,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2) (sq_nonneg _)
  choose f hf using he
  let L : E →ₗ[ℂ] E :=
    { toFun := f
      map_add' := fun x y => ext b fun i => by
        simp only [hf,inner_add_right,mul_add]
      map_smul' := fun c x => ext b fun i => by
        simp only [hf,inner_smul_right,RingHom.id_apply]
        ring }
  have hL (x : E) : ‖L x‖ ≤ M * ‖x‖ := by
    apply bound b hM
    intro i
    change ‖⟪b i,f x⟫_ℂ‖ ≤ _
    rw [hf,norm_mul]
    exact mul_le_mul_of_nonneg_right (hm i) (norm_nonneg _)
  exact ⟨L.mkContinuous M hL,hf,ContinuousLinearMap.opNorm_le_bound _ hM hL⟩

end Coordinates

theorem InResolvent.not_eigen {T : LinearPMap ℂ E E} {z : ℂ} (h : InResolvent T z) :
    ¬IsEigenvalue T z := by
  obtain ⟨R,hR⟩ := h
  rintro ⟨x,hx,e⟩
  have hf := (hR _ _).mp e
  rw [sub_self,map_zero] at hf
  exact hx hf.symm

namespace Diagonal
variable {T : LinearPMap ℂ E E} {b : HilbertBasis ι ℂ E} {eig : ι → ℝ}
  (h : Diagonal T b eig)
include h

theorem inverse_graph (z : ℂ) (hne : ∀ i, (eig i:ℂ) ≠ z) (R : E →L[ℂ] E)
    (hr : ∀ x i, ⟪b i,R x⟫_ℂ = ((eig i:ℂ)-z)⁻¹ * ⟪b i,x⟫_ℂ)
    (x y : E) : (x,y) ∈ T.graph ↔ R (y-z • x) = x := by
  rw [h.graph]
  constructor
  · intro e
    refine Coordinates.ext b fun i => ?_
    rw [hr,inner_sub_right,inner_smul_right,e,←sub_mul,inv_mul_cancel_left₀ (sub_ne_zero.mpr (hne i))]
  · intro e i
    have hi := hr (y-z • x) i
    rw [e,inner_sub_right,inner_smul_right] at hi
    have hh := congrArg (fun u => ((eig i:ℂ)-z) * u) hi
    dsimp at hh
    rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr (hne i))] at hh
    linear_combination -hh

theorem resolvent [CompleteSpace E] (hf : ∀ R : ℝ, {i | |eig i| ≤ R}.Finite)
    (z : ℂ) (hne : ∀ i, (eig i:ℂ) ≠ z) : InResolvent T z := by
  let m := fun i => ‖((eig i:ℂ)-z)⁻¹‖
  obtain ⟨B,hB⟩ := ((hf (‖z‖+1)).image m).bddAbove
  have hM : (0:ℝ) ≤ max 1 B := zero_le_one.trans (le_max_left _ _)
  have hm (i) : ‖((eig i:ℂ)-z)⁻¹‖ ≤ max 1 B := by
    by_cases hi : |eig i| ≤ ‖z‖ + 1
    · exact (hB (Set.mem_image_of_mem m hi)).trans (le_max_right _ _)
    apply le_trans _ (le_max_left _ _)
    rw [norm_inv]
    apply inv_le_one_of_one_le₀
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith
  obtain ⟨R,hR,_⟩ := Coordinates.bounded b _ hM hm
  exact ⟨R,h.inverse_graph z hne R hR⟩

theorem spectrum [CompleteSpace E] (hf : ∀ R : ℝ, {i | |eig i| ≤ R}.Finite)
    (z : ℂ) : ¬ InResolvent T z ↔ IsEigenvalue T z := by
  constructor
  · intro e
    rw [h.eigenvalue_iff]
    by_contra! hn
    exact e (h.resolvent hf z hn)
  · exact fun e r => r.not_eigen e

#print axioms inverse_graph
#print axioms resolvent
#print axioms spectrum
end Diagonal
end ADM.Gowdy.Operator.Spectrum
